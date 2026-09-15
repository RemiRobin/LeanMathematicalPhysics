/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Laplace

/-!
# Passing the Lumer–Phillips hypotheses to a limit of operators

This file formalises the mechanism behind Lemma E.5 (the "Approximation Lemma") of
Gondolf–Möbus–Rouzé, *Energy preserving evolutions over Bosonic systems*
(Quantum **8**, 1551 (2024), arXiv:2307.13801).  It is the device by which the paper passes
to the limit `ε → 0` in Lemma 3.4 and `δ → 1` in Theorem 3.1.

## The situation

Two normed spaces `X₁ ⊆ X₂` — in the application `X₁ = W^{k+4d,1}` and `X₂ = W^{k,1}`, with the
inclusion realised by a bounded linear `ι : X₁ →L[𝕜] X₂` — a common domain `D ⊆ X₁` (in the
application `D = Tf`), and a sequence of operators `Aₙ : D →ₗ[𝕜] X₁` converging to `A : D →ₗ[𝕜] X₁`.
Each `Aₙ` generates a semigroup on the *small* space `X₁`, so by Lumer–Phillips `lam - Aₙ` has
dense range there and each `Aₙ` is quasi-dissipative there.  The conclusion wanted is that
`lam - A` has dense range in the *big* space `X₂`, which — together with quasi-dissipativity of
`A` in `X₂` — is exactly the hypothesis of `LinearPMap.lumer_phillips` for the closure of `A`.

## Why there is no compactness here

The proof printed in the paper extracts a subsequence `yₙ` that converges in `W^{k,1}`, using the
compact embedding `W^{k+4d,1} ⋐ W^{k,1}` (`Weighted.IsCompactEmbedding`) to do so.  **That step is
not needed for the conclusion.**  What is being proved is that the closure of the range of
`lam - A` contains the dense set `Tf`; for that one only needs `(lam - A) xₙ → ξ`, and the
`xₙ` themselves need not converge.  The compactness therefore does not appear anywhere below.

What *is* needed, and is all that is needed, is:

* a **uniform bound** `‖x‖ ≤ M ‖(lam - Aₙ) x‖` in the small space (quasi-dissipativity of `Aₙ`
  at this `lam`, with a constant independent of `n`) — this is what keeps the approximants
  `xₙ` bounded in `X₁`; and
* a **relative convergence** `‖ι (A x - Aₙ x)‖ ≤ ηₙ ‖x‖` with `ηₙ → 0` — the error of
  `A - Aₙ` measured in the big space, controlled by the small-space norm.

Both are immediate in the application: the second is the paper's own estimate
`‖(A - Aₙ) x‖_{W^{k,1}} ≤ (∑ᵢ cᵢ |aᵢ - aᵢ,ₙ|) ‖x‖_{W^{k+4d,1}}`.

## Main definitions

* `Approximation.pmapOfInclusion` — a linear map `A : D →ₗ[𝕜] X₁` on a subspace of the small
  space, pushed to an unbounded operator on the big space `X₂` with domain `ι '' D`.  This needs
  `ι` injective: without it `ι ∘ A` is not a function of `ι x`.

## Main results

* `Approximation.dense_range_sub_of_approx` — **the approximation lemma**: dense range of
  `lam - Aₙ` in `X₁`, plus the two bounds above, plus density of `ι '' D` in `X₂`, give dense
  range of `ι ∘ (lam - A)` in `X₂`.
* `Approximation.isQuasiDissipative_limit` — quasi-dissipativity in the big space passes to the
  pointwise limit.
* `Approximation.exists_c0Semigroup_closure_of_approx` — the deliverable: under exactly those
  hypotheses, the closure of `ι ∘ A` generates an `ω`-quasi-contraction `C₀`-semigroup on `X₂`.

## Implementation notes

`lam` is a *real* number acting through `NormedSpace ℝ Xᵢ`, to match
`LinearPMap.IsQuasiDissipative` and `LinearPMap.quasiRange` in
`MathematicalPhysics.OperatorSemigroup.Dissipative`.  The constants `M` and `ηₙ` are taken as
explicit data rather than existentially quantified, which is what a caller has anyway; no sign
condition is imposed on them, since `|M|` and `|ηₙ|` do just as well inside the proof.
-/

open Filter Topology Set

namespace Approximation

variable {𝕜 : Type*} [RCLike 𝕜]
  {X₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁]
    [IsScalarTower ℝ 𝕜 X₁]
  {X₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [NormedSpace ℝ X₂]
    [IsScalarTower ℝ 𝕜 X₂]

/-! ### Two bookkeeping lemmas about the real scalar action

A `𝕜`-linear map is in particular `ℝ`-linear, through `IsScalarTower ℝ 𝕜 _`.  Mathlib has no
direct rewrite for this on a bundled `𝕜`-map applied to `r • v` with `r : ℝ`, so we make one. -/

/-- A continuous `𝕜`-linear map commutes with the real scalar action. -/
theorem map_real_smul (ι : X₁ →L[𝕜] X₂) (r : ℝ) (v : X₁) : ι (r • v) = r • ι v := by
  have e : ι ((r : 𝕜) • v) = (r : 𝕜) • ι v := by simp
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r v, e,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜) r (ι v)]

/-- The combination actually needed: `ι` applied to `r • u - v`. -/
theorem map_real_smul_sub (ι : X₁ →L[𝕜] X₂) (r : ℝ) (u v : X₁) :
    ι (r • u - v) = r • ι u - ι v := by
  have e : ι (r • u - v) = ι (r • u) - ι v := by simp
  rw [e, map_real_smul]

/-! ### The approximation lemma -/

/-- **Lemma E.5, the approximation lemma** (the range half, and without the compactness).

If, in the small space `X₁`,

* each `lam - Aₙ` has dense range,
* each `Aₙ` obeys the *uniform* resolvent bound `‖x‖ ≤ M ‖(lam - Aₙ) x‖`,
* `A - Aₙ` is small relative to the `X₁`-norm when measured in `X₂`, `‖ι (A x - Aₙ x)‖ ≤ ηₙ ‖x‖`
  with `ηₙ → 0`,

and `ι '' D` is dense in the big space `X₂`, then `ι ∘ (lam - A)` has dense range in `X₂`.

The proof is the paper's.  Fix `ξ ∈ D`; since `ι '' D` is dense it is enough to reach `ι ξ`.
Dense range of `lam - Aₙ` gives `xₙ ∈ D` with `‖(lam - Aₙ) xₙ - ξ‖_{X₁} < 1/(n+1)`; the uniform
bound then pins `‖xₙ‖_{X₁} ≤ |M| (‖ξ‖ + 1)`, and

`‖ι ((lam - A) xₙ) - ι ξ‖_{X₂} ≤ ‖ι‖ / (n+1) + |ηₙ| · |M| (‖ξ‖ + 1) → 0`.

Note where the compactness of the embedding would have been used, and is not: nothing here
asserts that `xₙ` converges, in either space. -/
theorem dense_range_sub_of_approx (ι : X₁ →L[𝕜] X₂) {D : Submodule 𝕜 X₁} {A : D →ₗ[𝕜] X₁}
    {Aseq : ℕ → (D →ₗ[𝕜] X₁)} {lam M : ℝ} {η : ℕ → ℝ}
    (hrange : ∀ n, Dense (Set.range fun x : D => lam • (x : X₁) - Aseq n x))
    (hM : ∀ (n : ℕ) (x : D), ‖(x : X₁)‖ ≤ M * ‖lam • (x : X₁) - Aseq n x‖)
    (hη : Tendsto η atTop (𝓝 0))
    (hconv : ∀ (n : ℕ) (x : D), ‖ι (A x - Aseq n x)‖ ≤ η n * ‖(x : X₁)‖)
    (hD : Dense (ι '' (D : Set X₁))) :
    Dense (Set.range fun x : D => ι (lam • (x : X₁) - A x)) := by
  set R : Set X₂ := Set.range (fun x : D => ι (lam • (x : X₁) - A x)) with hRdef
  -- The image of the common domain lies in the closure of the range.
  have key : ∀ ξ : D, ι (ξ : X₁) ∈ _root_.closure R := by
    intro ξ
    -- Approximants, from dense range of `lam - Aₙ` in the small space.
    have hchoice : ∀ n : ℕ, ∃ x : D,
        ‖(lam • (x : X₁) - Aseq n x) - (ξ : X₁)‖ < ((n : ℝ) + 1)⁻¹ := by
      intro n
      obtain ⟨y, ⟨z, rfl⟩, hy⟩ :=
        (hrange n).exists_dist_lt (ξ : X₁) (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
      rw [dist_eq_norm, norm_sub_rev] at hy
      exact ⟨z, hy⟩
    choose x hx using hchoice
    -- `1/(n+1) ≤ 1`, so the images `(lam - Aₙ) xₙ` stay in a ball around `ξ`.
    have hinv : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      intro n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact inv_le_one_of_one_le₀ (by linarith)
    have hnormy : ∀ n, ‖lam • (x n : X₁) - Aseq n (x n)‖ ≤ ‖(ξ : X₁)‖ + 1 := by
      intro n
      have h1 : ‖lam • (x n : X₁) - Aseq n (x n)‖
          ≤ ‖(lam • (x n : X₁) - Aseq n (x n)) - (ξ : X₁)‖ + ‖(ξ : X₁)‖ := by
        calc ‖lam • (x n : X₁) - Aseq n (x n)‖
            = ‖((lam • (x n : X₁) - Aseq n (x n)) - (ξ : X₁)) + (ξ : X₁)‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h2 := (hx n).le.trans (hinv n)
      linarith
    -- Hence a bound on the approximants themselves, uniform in `n`.
    have hbx : ∀ n, ‖(x n : X₁)‖ ≤ |M| * (‖(ξ : X₁)‖ + 1) := by
      intro n
      refine (hM n (x n)).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_left (hnormy n) (abs_nonneg M)
    -- The error in the big space.
    have hbound : ∀ n, ‖ι (lam • (x n : X₁) - A (x n)) - ι (ξ : X₁)‖
        ≤ ‖ι‖ * ((n : ℝ) + 1)⁻¹ + |η n| * (|M| * (‖(ξ : X₁)‖ + 1)) := by
      intro n
      have harg : (lam • (x n : X₁) - A (x n)) - (ξ : X₁)
          = ((lam • (x n : X₁) - Aseq n (x n)) - (ξ : X₁)) + (Aseq n (x n) - A (x n)) := by
        abel
      have he : ι (lam • (x n : X₁) - A (x n)) - ι (ξ : X₁)
          = ι ((lam • (x n : X₁) - Aseq n (x n)) - (ξ : X₁)) + ι (Aseq n (x n) - A (x n)) := by
        have e1 : ι (lam • (x n : X₁) - A (x n)) - ι (ξ : X₁)
            = ι ((lam • (x n : X₁) - A (x n)) - (ξ : X₁)) := by simp
        rw [e1, harg]
        simp
      have hv : ‖ι (Aseq n (x n) - A (x n))‖ ≤ |η n| * ‖(x n : X₁)‖ := by
        have e : ι (Aseq n (x n) - A (x n)) = -ι (A (x n) - Aseq n (x n)) := by
          have e0 : Aseq n (x n) - A (x n) = -(A (x n) - Aseq n (x n)) := by abel
          rw [e0]
          simp
        rw [e, norm_neg]
        exact (hconv n (x n)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      have hu : ‖ι ((lam • (x n : X₁) - Aseq n (x n)) - (ξ : X₁))‖ ≤ ‖ι‖ * ((n : ℝ) + 1)⁻¹ := by
        refine (ι.le_opNorm _).trans ?_
        exact mul_le_mul_of_nonneg_left (hx n).le (norm_nonneg _)
      have hv' : |η n| * ‖(x n : X₁)‖ ≤ |η n| * (|M| * (‖(ξ : X₁)‖ + 1)) :=
        mul_le_mul_of_nonneg_left (hbx n) (abs_nonneg _)
      rw [he]
      exact (norm_add_le _ _).trans (by linarith)
    -- The error tends to zero.
    have hlim : Tendsto (fun n => ‖ι (lam • (x n : X₁) - A (x n)) - ι (ξ : X₁)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
      have h1 : Tendsto (fun n : ℕ => ‖ι‖ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖ι‖
      have h2 : Tendsto (fun n : ℕ => |η n| * (|M| * (‖(ξ : X₁)‖ + 1))) atTop (𝓝 0) := by
        simpa using hη.abs.mul_const (|M| * (‖(ξ : X₁)‖ + 1))
      simpa using h1.add h2
    have htend : Tendsto (fun n => ι (lam • (x n : X₁) - A (x n))) atTop (𝓝 (ι (ξ : X₁))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hlim
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun n => ⟨x n, rfl⟩)
  -- A dense set inside the closure of `R` makes `R` dense.
  have hsub : ι '' (D : Set X₁) ⊆ _root_.closure R := by
    rintro _ ⟨v, hv, rfl⟩
    exact key ⟨v, hv⟩
  have hall := closure_minimal hsub isClosed_closure
  rw [hD.closure_eq] at hall
  exact fun z => hall (Set.mem_univ z)

/-! ### Quasi-dissipativity passes to the limit -/

omit [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [IsScalarTower ℝ 𝕜 X₂] in
/-- **Quasi-dissipativity in the big space survives the limit.**

If each `Aₙ` satisfies `μ ‖ι x‖ ≤ ‖(μ + ω) ι x - ι (Aₙ x)‖` on `D` and `ι (Aₙ x) → ι (A x)` — which
is exactly what the relative bound `‖ι (A x - Aₙ x)‖ ≤ ηₙ ‖x‖` with `ηₙ → 0` provides — then `A`
satisfies it too.  No uniformity in `x` is needed: the inequality is closed under pointwise
limits. -/
theorem isQuasiDissipative_limit (ι : X₁ →L[𝕜] X₂) {D : Submodule 𝕜 X₁} {A : D →ₗ[𝕜] X₁}
    {Aseq : ℕ → (D →ₗ[𝕜] X₁)} {ω : ℝ} {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hconv : ∀ (n : ℕ) (x : D), ‖ι (A x - Aseq n x)‖ ≤ η n * ‖(x : X₁)‖)
    (hdiss : ∀ (n : ℕ) (μ : ℝ), 0 < μ → ∀ x : D,
      μ * ‖ι (x : X₁)‖ ≤ ‖(μ + ω) • ι (x : X₁) - ι (Aseq n x)‖) :
    ∀ μ : ℝ, 0 < μ → ∀ x : D, μ * ‖ι (x : X₁)‖ ≤ ‖(μ + ω) • ι (x : X₁) - ι (A x)‖ := by
  intro μ hμ x
  have hAt : Tendsto (fun n => ι (Aseq n x)) atTop (𝓝 (ι (A x))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (g := fun n => |η n| * ‖(x : X₁)‖) (fun n => norm_nonneg _) ?_ ?_)
    · intro n
      have e : ι (Aseq n x) - ι (A x) = -ι (A x - Aseq n x) := by
        have e0 : ι (A x - Aseq n x) = ι (A x) - ι (Aseq n x) := by simp
        rw [e0]
        abel
      rw [e, norm_neg]
      exact (hconv n x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    · simpa using hη.abs.mul_const ‖(x : X₁)‖
  refine ge_of_tendsto ((tendsto_const_nhds.sub hAt).norm) (Eventually.of_forall fun n => ?_)
  exact hdiss n μ hμ x

/-! ### Packaging as an unbounded operator on the big space -/

/-- An operator `A : D →ₗ[𝕜] X₁` given on a subspace `D` of the small space, viewed as an
unbounded operator on the big space `X₂`, with domain `ι '' D` and action `ι ∘ A ∘ ι⁻¹`.

Injectivity of `ι` is what makes this well defined: it is needed to recover `x` from `ι x`.  In
the application `ι` is the inclusion `W^{k+4d,1} ↪ W^{k,1}`, which is injective (it is the first
clause of `Weighted.IsCompactEmbedding`). -/
noncomputable def pmapOfInclusion (ι : X₁ →L[𝕜] X₂) (hι : Function.Injective ι)
    (D : Submodule 𝕜 X₁) (A : D →ₗ[𝕜] X₁) : X₂ →ₗ.[𝕜] X₂ :=
  ⟨D.map (ι : X₁ →ₗ[𝕜] X₂),
    (ι : X₁ →ₗ[𝕜] X₂) ∘ₗ A ∘ₗ
      (Submodule.equivMapOfInjective (ι : X₁ →ₗ[𝕜] X₂) hι D).symm.toLinearMap⟩

omit [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [NormedSpace ℝ X₂] [IsScalarTower ℝ 𝕜 X₂] in
@[simp] theorem pmapOfInclusion_domain (ι : X₁ →L[𝕜] X₂) (hι : Function.Injective ι)
    (D : Submodule 𝕜 X₁) (A : D →ₗ[𝕜] X₁) :
    (pmapOfInclusion ι hι D A).domain = D.map (ι : X₁ →ₗ[𝕜] X₂) := rfl

omit [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [NormedSpace ℝ X₂] [IsScalarTower ℝ 𝕜 X₂] in
/-- `ι x` lies in the image submodule, for `x` in the domain. -/
theorem mem_map_coe (ι : X₁ →L[𝕜] X₂) {D : Submodule 𝕜 X₁} (x : D) :
    ι (x : X₁) ∈ D.map (ι : X₁ →ₗ[𝕜] X₂) :=
  ⟨(x : X₁), x.2, rfl⟩

omit [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [NormedSpace ℝ X₂] [IsScalarTower ℝ 𝕜 X₂] in
/-- The action of `pmapOfInclusion` at a point of the form `ι x`. -/
theorem pmapOfInclusion_apply (ι : X₁ →L[𝕜] X₂) (hι : Function.Injective ι)
    {D : Submodule 𝕜 X₁} (A : D →ₗ[𝕜] X₁) (x : D) :
    pmapOfInclusion ι hι D A ⟨ι (x : X₁), mem_map_coe ι x⟩ = ι (A x) := by
  have h : (Submodule.equivMapOfInjective (ι : X₁ →ₗ[𝕜] X₂) hι D).symm
      ⟨ι (x : X₁), mem_map_coe ι x⟩ = x := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (Submodule.coe_equivMapOfInjective_apply _ _ _ _).symm
  change (ι : X₁ →ₗ[𝕜] X₂)
    (A ((Submodule.equivMapOfInjective (ι : X₁ →ₗ[𝕜] X₂) hι D).symm
      ⟨ι (x : X₁), mem_map_coe ι x⟩)) = ι (A x)
  rw [h]
  rfl

omit [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [NormedSpace ℝ X₂] [IsScalarTower ℝ 𝕜 X₂] in
/-- The domain of `pmapOfInclusion` is dense exactly when `ι '' D` is. -/
theorem dense_pmapOfInclusion_domain (ι : X₁ →L[𝕜] X₂) (hι : Function.Injective ι)
    {D : Submodule 𝕜 X₁} (A : D →ₗ[𝕜] X₁) (hD : Dense (ι '' (D : Set X₁))) :
    Dense ((pmapOfInclusion ι hι D A).domain : Set X₂) := by
  simpa [pmapOfInclusion_domain, Submodule.map_coe] using hD

omit [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [IsScalarTower ℝ 𝕜 X₂] in
/-- The pointwise quasi-dissipativity estimate on `D`, packaged as
`LinearPMap.IsQuasiDissipative` for the operator on `X₂`. -/
theorem isQuasiDissipative_pmapOfInclusion (ι : X₁ →L[𝕜] X₂) (hι : Function.Injective ι)
    {D : Submodule 𝕜 X₁} (A : D →ₗ[𝕜] X₁) {ω : ℝ}
    (h : ∀ μ : ℝ, 0 < μ → ∀ x : D, μ * ‖ι (x : X₁)‖ ≤ ‖(μ + ω) • ι (x : X₁) - ι (A x)‖) :
    (pmapOfInclusion ι hι D A).IsQuasiDissipative ω := by
  intro μ hμ y
  obtain ⟨v, hv, hvy⟩ := y.2
  have hy : y = ⟨ι ((⟨v, hv⟩ : D) : X₁), mem_map_coe ι (⟨v, hv⟩ : D)⟩ := Subtype.ext hvy.symm
  rw [hy, pmapOfInclusion_apply]
  exact h μ hμ ⟨v, hv⟩

/-- The dense-range conclusion of the approximation lemma, packaged as density of
`LinearPMap.quasiRange`. -/
theorem dense_quasiRange_pmapOfInclusion (ι : X₁ →L[𝕜] X₂) (hι : Function.Injective ι)
    {D : Submodule 𝕜 X₁} (A : D →ₗ[𝕜] X₁) {ω lam : ℝ}
    (h : Dense (Set.range fun x : D => ι ((lam + ω) • (x : X₁) - A x))) :
    Dense ((pmapOfInclusion ι hι D A).quasiRange ω lam) := by
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨ι (x : X₁), mem_map_coe ι x⟩, ?_⟩
  change (lam + ω) • ι (x : X₁) - pmapOfInclusion ι hι D A ⟨ι (x : X₁), mem_map_coe ι x⟩
    = ι ((lam + ω) • (x : X₁) - A x)
  rw [pmapOfInclusion_apply, map_real_smul_sub]

/-! ### The generation theorem -/

/-- **The deliverable.**  Under the four hypotheses of the approximation lemma, together with
`ω`-quasi-dissipativity of each `Aₙ` in the big space, the closure of `ι ∘ A` generates an
`ω`-quasi-contraction `C₀`-semigroup on `X₂`.

The hypotheses are exactly:

1. `hrange` — `lam - Aₙ` has dense range in the small space `X₁`;
2. `hM` — a uniform resolvent bound for `Aₙ` at `lam` in the small space;
3. `hη`, `hconv` — `Aₙ → A` relatively to the small-space norm;
4. `hD` — the common domain is dense in the big space;
5. `hdiss` — each `Aₙ` is `ω`-quasi-dissipative in the big space,

plus `ω < lam` so that `lam` is admissible for `LinearPMap.quasiRange ω`.  Closability is not a
hypothesis: `LinearPMap.IsQuasiDissipative.isClosable` supplies it. -/
theorem exists_c0Semigroup_closure_of_approx [CompleteSpace X₂] (ι : X₁ →L[𝕜] X₂)
    (hι : Function.Injective ι) {D : Submodule 𝕜 X₁} (A : D →ₗ[𝕜] X₁)
    {Aseq : ℕ → (D →ₗ[𝕜] X₁)} {ω lam M : ℝ} {η : ℕ → ℝ} (hlam : ω < lam)
    (hrange : ∀ n, Dense (Set.range fun x : D => lam • (x : X₁) - Aseq n x))
    (hM : ∀ (n : ℕ) (x : D), ‖(x : X₁)‖ ≤ M * ‖lam • (x : X₁) - Aseq n x‖)
    (hη : Tendsto η atTop (𝓝 0))
    (hconv : ∀ (n : ℕ) (x : D), ‖ι (A x - Aseq n x)‖ ≤ η n * ‖(x : X₁)‖)
    (hD : Dense (ι '' (D : Set X₁)))
    (hdiss : ∀ (n : ℕ) (μ : ℝ), 0 < μ → ∀ x : D,
      μ * ‖ι (x : X₁)‖ ≤ ‖(μ + ω) • ι (x : X₁) - ι (Aseq n x)‖) :
    ∃ T : C0Semigroup 𝕜 X₂, T.IsQuasiContraction ω ∧
      T.generator = (pmapOfInclusion ι hι D A).closure := by
  have hqd : (pmapOfInclusion ι hι D A).IsQuasiDissipative ω :=
    isQuasiDissipative_pmapOfInclusion ι hι A (isQuasiDissipative_limit ι hη hconv hdiss)
  refine (LinearPMap.lumer_phillips (dense_pmapOfInclusion_domain ι hι A hD) hqd).mpr
    ⟨lam - ω, by linarith, dense_quasiRange_pmapOfInclusion ι hι A ?_⟩
  simpa only [sub_add_cancel] using dense_range_sub_of_approx ι hrange hM hη hconv hD

end Approximation
