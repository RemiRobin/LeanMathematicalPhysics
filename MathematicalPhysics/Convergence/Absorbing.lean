/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Markov
import MathematicalPhysics.QuantumSemigroup.Contraction
import MathematicalPhysics.TraceClass.Duality
import MathematicalPhysics.TraceClass.Approx
import MathematicalPhysics.TraceClass.Jordan

/-!
# Convergence of a quantum Markov semigroup to an absorbing subspace

This file is the abstract half of the convergence analysis of
R. Robin, P. Rouchon, L.-A. Sellem, *Convergence of bipartite open quantum systems stabilized
by reservoir engineering* (arXiv:2311.10037, referred to as **[RRS]**), upgraded from a
qualitative to a quantitative (exponential) statement by a Harris / Foster–Lyapunov argument.

Nothing here is specific to a model: the input is a `QuantumMarkovSemigroup H`, an orthogonal
projection `Π` onto a closed subspace `H_L`, and three hypotheses.

## The setting

* `mass Π ρ = Re tr (ρ (1 - Π))` is the mass living outside `H_L`.
* **Absorbing** (`IsAbsorbing`): `Re tr ((S t ρ) Π) ≥ Re tr (ρ Π)` for positive `ρ`, `t ≥ 0`.
  Equivalently `T_t Π ≥ Π` for the Heisenberg dual `T_t`.
* **Reachability** at a time `t₀ > 0`: the *defect operator* `Y = T_{t₀} Π - Π` is injective
  on `ker Π`.
* **Energy**: a compact operator `C` and a functional `eV` on a set `D` of positive states,
  satisfying a *tightness* estimate and a *Foster–Lyapunov* drift condition.

## Main results

* `QuantumMarkovSemigroup.defect_nonneg`, `defect_mul_proj`, `defect_le_one_sub`,
  `compress_defect`: the elementary structure of the defect `Y = T_{t₀} P - P` of
  [RRS] Lemma 7.
* `QuantumMarkovSemigroup.tendsto_cutoffNorm`: `η(δ) = ‖C⋆ (1-P) f_δ(Y) (1-P) C‖ → 0`.
* `QuantumMarkovSemigroup.mass_apply_le_minorisation`: the minorisation `(Min)` of §4.2.
* `QuantumMarkovSemigroup.harris_contraction`: the exponential decay
  `mass ((S t₀)^n ρ) ≤ θ^n (mass ρ + lam · eV ρ)` with `0 ≤ θ < 1`.
* `QuantumMarkovSemigroup.harris_exponential`: the same in continuous time, with the exponent
  `⌊t / t₀⌋`.
* `QuantumMarkovSemigroup.exists_limit_of_tendsto_mass`: the quantitative form of [RRS]
  Lemma 5 — if the mass tends to `0` then the state converges in trace norm to a state
  supported on `ran P`, with the rate `‖ρ_t - ρ_∞‖₁ ≤ 3 √(mass ρ_t)`.
* `QuantumMarkovSemigroup.tendsto_of_harris`: the qualitative theorem of [RRS] as a corollary.

## Implementation notes

Two statements of [RRS]/the plan turned out to be **wrong** and are corrected here.

* [RRS] (32) drops two square roots: the Cauchy–Schwarz estimate really is
  `‖Π ρ (1-Π)‖₁ ≤ √(‖Π ρ Π‖₁ ‖(1-Π) ρ (1-Π)‖₁) ≤ √(mass ρ)`, *not* `≤ mass ρ`.  Hence
  `‖ρ - Π ρ Π‖₁ ≤ 2 √(mass ρ)` (`TraceClassOp.norm_sub_compress_le`) and the final bound of
  Lemma 5 is `3 √(mass ρ_t)`, not `3 mass ρ_t`.  The exponential rate survives, halved.
* The monotonicity `Π ρ_{t+s} Π ≥ Π ρ_t Π` of [RRS] (23) does **not** follow from the
  absorbing property alone (take `Π = 1`: absorbing is vacuous and the claim would force
  every quantum Markov semigroup to be trivial).  What is needed, and what [RRS] (25)–(26)
  really use, is that the states supported on `H_L` are *stationary*; this is isolated as
  `IsFixingProj` below, and it implies `IsAbsorbing` (`IsFixingProj.isAbsorbing`).
-/

open scoped InnerProductSpace NNReal ENNReal ComplexOrder
open Filter Topology

namespace Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-!
### A compact operator turns strong convergence into norm convergence

If `‖A i‖ ≤ 1`, `A i u → 0` for every `u` in a closed set `E` containing the range of a
compact operator `C`, then `‖A i ∘L C‖ → 0`.  The proof is the usual finite `ε`-net of
`C '' closedBall 0 1`, whose centres may be chosen inside the (closed) set `E`.
-/

omit [CompleteSpace H] in
/-- **Strong convergence to `0`, composed with a compact operator, is norm convergence.**

This is a general fact about compact operators on a Banach space; its natural home is a
Mathlib file about `IsCompactOperator`. -/
theorem tendsto_opNorm_comp_of_isCompactOperator {ι : Type*} {l : Filter ι}
    {A : ι → H →L[ℂ] H} {C : H →L[ℂ] H} {E : Set H} (hEclosed : IsClosed E)
    (hCE : ∀ u : H, C u ∈ E) (hC : IsCompactOperator C) (hbd : ∀ᶠ i in l, ‖A i‖ ≤ 1)
    (hstrong : ∀ u ∈ E, Tendsto (fun i => A i u) l (𝓝 0)) :
    Tendsto (fun i => ‖A i ∘L C‖) l (𝓝 0) := by
  have hKcpt : IsCompact (closure (⇑C '' Metric.closedBall 0 1)) :=
    hC.isCompact_closure_image_closedBall 1
  set K := closure (⇑C '' Metric.closedBall 0 1) with hK
  have hKE : K ⊆ E := by
    refine hEclosed.closure_subset_iff.mpr ?_
    rintro _ ⟨u, -, rfl⟩
    exact hCE u
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  -- a finite `η`-net of `K` with centres in `K`
  obtain ⟨t, htK, htfin, htcover⟩ :
      ∃ t ⊆ K, t.Finite ∧ K ⊆ ⋃ y ∈ t, Metric.ball y η :=
    hKcpt.elim_finite_subcover_image (b := K) (c := fun y => Metric.ball y η)
      (fun _ _ => Metric.isOpen_ball) (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hη0))
  have hev : ∀ᶠ i in l, ∀ y ∈ t, ‖A i y‖ < η := by
    refine (htfin.eventually_all).2 fun y hy => ?_
    have h := hstrong y (hKE (htK hy))
    rw [NormedAddGroup.tendsto_nhds_zero] at h
    exact h η hη0
  filter_upwards [hev, hbd] with i hi hbdi
  have key : ∀ x : H, ‖A i (C x)‖ ≤ (2 * η) * ‖x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨x', hnx', hxx⟩ : ∃ x' : H, ‖x'‖ = 1 ∧ x = (‖x‖ : ℂ) • x' := by
      refine ⟨(‖x‖⁻¹ : ℂ) • x, ?_, ?_⟩
      · rw [norm_smul]
        simp [inv_mul_cancel₀ hx0.ne']
      · rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hx0.ne', Complex.ofReal_one, one_smul]
    have hmem : C x' ∈ K := subset_closure ⟨x', by simp [hnx'], rfl⟩
    obtain ⟨y, hy, hylt⟩ : ∃ y ∈ t, C x' ∈ Metric.ball y η := by simpa using htcover hmem
    have hdist : ‖C x' - y‖ < η := by simpa [dist_eq_norm] using hylt
    have h1 : ‖A i (C x' - y)‖ ≤ η := by
      refine ((A i).le_opNorm _).trans ?_
      nlinarith [hbdi, norm_nonneg (C x' - y), norm_nonneg (A i)]
    have h2 : ‖A i (C x')‖ ≤ 2 * η := by
      have heq : A i (C x') = A i (C x' - y) + A i y := by rw [← map_add]; congr 1; abel
      rw [heq]
      have := hi y hy
      linarith [norm_add_le (A i (C x' - y)) (A i y)]
    calc ‖A i (C x)‖ = ‖x‖ * ‖A i (C x')‖ := by
          conv_lhs => rw [hxx]
          simp [norm_smul]
      _ ≤ ‖x‖ * (2 * η) := by gcongr
      _ = 2 * η * ‖x‖ := by ring
  have hle : ‖A i ∘L C‖ ≤ 2 * η :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) key
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc ‖A i ∘L C‖ ≤ 2 * η := hle
    _ < ε := by rw [hη]; linarith

/-!
### The cut-off function `f_δ`
-/

/-- The continuous cut-off `f_δ(y) = max (0, 1 - y/δ)`, which is `1` at `0`, vanishes for
`y ≥ δ`, and satisfies `y ≥ δ (1 - f_δ y)` and `|y f_δ y| ≤ δ` on `[0, ∞)`. -/
noncomputable def cutoff (δ y : ℝ) : ℝ := max 0 (1 - y / δ)

theorem continuous_cutoff (δ : ℝ) : Continuous (cutoff δ) := by
  unfold cutoff; fun_prop

theorem cutoff_nonneg (δ y : ℝ) : 0 ≤ cutoff δ y := le_max_left _ _

theorem cutoff_le_one {δ y : ℝ} (hδ : 0 < δ) (_hy : 0 ≤ y) : cutoff δ y ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ y / δ := by positivity
  linarith

theorem mul_cutoff_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) : y * cutoff δ y ≤ δ := by
  unfold cutoff
  rcases le_or_gt (1 - y / δ) 0 with h | h
  · rw [max_eq_left h]; simpa using hδ.le
  · rw [max_eq_right h.le]
    have hyδ : y ≤ δ := by
      by_contra hc
      rw [not_le] at hc
      have : 1 < y / δ := (one_lt_div hδ).mpr hc
      linarith
    nlinarith [mul_nonneg hy hy, div_nonneg hy hδ.le]

theorem delta_mul_one_sub_cutoff_le {δ y : ℝ} (hδ : 0 < δ) (_hy : 0 ≤ y) :
    δ * (1 - cutoff δ y) ≤ y := by
  unfold cutoff
  rcases le_or_gt (1 - y / δ) 0 with h | h
  · rw [max_eq_left h]
    have h1 : (1 : ℝ) ≤ y / δ := by linarith
    rw [le_div_iff₀ hδ, one_mul] at h1
    simpa using h1
  · rw [max_eq_right h.le]
    have heq : δ * (1 - (1 - y / δ)) = y := by field_simp; ring
    exact le_of_eq heq

/-! ### The cut-off applied to a positive operator -/

section CutoffOp

variable {Y : H →L[ℂ] H}

theorem cfc_cutoff_nonneg (Y : H →L[ℂ] H) (δ : ℝ) : 0 ≤ cfc (cutoff δ) Y :=
  cfc_nonneg fun x _ => cutoff_nonneg δ x

theorem cfc_cutoff_le_one {Y : H →L[ℂ] H} (hY : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) :
    cfc (cutoff δ) Y ≤ 1 :=
  cfc_le_one _ _ fun _ hx => cutoff_le_one hδ (spectrum_nonneg_of_nonneg hY hx)

theorem norm_cfc_cutoff_le_one (hY : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) :
    ‖cfc (cutoff δ) Y‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg δ x)]
    exact cutoff_le_one hδ (spectrum_nonneg_of_nonneg hY hx)

/-- **The minorisation `Y ≥ δ (1 - f_δ(Y))`.** -/
theorem smul_one_sub_cfc_cutoff_le (hY : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) :
    δ • (1 - cfc (cutoff δ) Y) ≤ Y := by
  have hsa : IsSelfAdjoint Y := hY.isSelfAdjoint
  have e1 : cfc (fun y : ℝ => (1 : ℝ) - cutoff δ y) Y = 1 - cfc (cutoff δ) Y := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (cutoff δ) Y continuousOn_const
      (continuous_cutoff δ).continuousOn, cfc_const_one ℝ Y]
  have h2 : cfc (fun y : ℝ => δ * (1 - cutoff δ y)) Y = δ • (1 - cfc (cutoff δ) Y) := by
    rw [cfc_const_mul δ (fun y : ℝ => (1 : ℝ) - cutoff δ y) Y
      (continuous_const.sub (continuous_cutoff δ)).continuousOn, e1]
  rw [← h2]
  conv_rhs => rw [← cfc_id ℝ Y]
  exact cfc_mono (fun x hx => delta_mul_one_sub_cutoff_le hδ (spectrum_nonneg_of_nonneg hY hx))
    (continuous_const.mul (continuous_const.sub (continuous_cutoff δ))).continuousOn

/-- `‖f_δ(Y) Y‖ ≤ δ`: the cut-off kills the part of the spectrum where `Y` is large, and on
the part where it survives `Y` itself is at most `δ`. -/
theorem norm_cfc_cutoff_mul_le (hY : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) :
    ‖cfc (cutoff δ) Y * Y‖ ≤ δ := by
  have hsa : IsSelfAdjoint Y := hY.isSelfAdjoint
  have h : cfc (fun y : ℝ => cutoff δ y * y) Y = cfc (cutoff δ) Y * Y := by
    rw [cfc_mul (cutoff δ) (fun y : ℝ => y) Y (continuous_cutoff δ).continuousOn
      continuousOn_id, cfc_id' ℝ Y]
  rw [← h]
  refine norm_cfc_le hδ.le fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hY hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cutoff_nonneg δ x) hx0), mul_comm]
  exact mul_cutoff_le hδ hx0

/-- **`f_δ(Y) u → 0` as `δ → 0⁺`, for every `u` orthogonal to `ker Y`.**

On the range of `Y` this is `norm_cfc_cutoff_mul_le`; the general case follows by density
(`ContinuousLinearMap.orthogonal_ker`) and `‖f_δ(Y)‖ ≤ 1`. -/
theorem tendsto_cfc_cutoff_apply (hY : 0 ≤ Y) {u : H}
    (hu : u ∈ (LinearMap.ker (Y : H →ₗ[ℂ] H))ᗮ) :
    Tendsto (fun δ : ℝ => cfc (cutoff δ) Y u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsa : IsSelfAdjoint Y := hY.isSelfAdjoint
  have hadj : ContinuousLinearMap.adjoint Y = Y := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hsa
  have hcl : u ∈ closure ((LinearMap.range (Y : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
    have := ContinuousLinearMap.orthogonal_ker Y
    rw [hadj] at this
    rw [this] at hu
    have : ((LinearMap.range (Y : H →ₗ[ℂ] H)).topologicalClosure : Set H)
        = closure ((LinearMap.range (Y : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := rfl
    rw [← this]
    exact hu
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (by positivity)
  obtain ⟨v, rfl⟩ : ∃ v, Y v = w := hw
  have hvd : ‖u - Y v‖ < ε / 2 := by rw [← dist_eq_norm]; exact hwd
  have hv : Tendsto (fun δ : ℝ => δ * ‖v‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => δ * ‖v‖) (𝓝 (0 : ℝ)) (𝓝 (0 * ‖v‖)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hv (ε / 2) (by positivity), self_mem_nhdsWithin]
    with δ hδsmall hδpos
  have hδ : 0 < δ := hδpos
  have hsplit : cfc (cutoff δ) Y u
      = cfc (cutoff δ) Y (u - Y v) + (cfc (cutoff δ) Y * Y) v := by
    simp
  have h1 : ‖cfc (cutoff δ) Y (u - Y v)‖ ≤ ‖u - Y v‖ := by
    refine ((cfc (cutoff δ) Y).le_opNorm _).trans ?_
    nlinarith [norm_cfc_cutoff_le_one hY hδ, norm_nonneg (u - Y v),
      norm_nonneg (cfc (cutoff δ) Y)]
  have h2 : ‖(cfc (cutoff δ) Y * Y) v‖ ≤ δ * ‖v‖ := by
    refine ((cfc (cutoff δ) Y * Y).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_cfc_cutoff_mul_le hY hδ) (norm_nonneg _)
  have hd : δ * ‖v‖ < ε / 2 := by
    have := hδsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [hsplit]
  calc ‖cfc (cutoff δ) Y (u - Y v) + (cfc (cutoff δ) Y * Y) v‖
      ≤ ‖cfc (cutoff δ) Y (u - Y v)‖ + ‖(cfc (cutoff δ) Y * Y) v‖ := norm_add_le _ _
    _ < ε := by linarith

end CutoffOp

/-!
### Positive operators, projections, and compressions
-/

/-- If `T ≥ 0` and the quadratic form of `T` vanishes at `w`, then `T w = 0`. -/
theorem eq_zero_of_re_inner_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {w : H}
    (h : RCLike.re (inner ℂ w (T w)) = 0) : T w = 0 := by
  have hnorm : ‖CFC.sqrt T w‖ ^ 2 = 0 := by
    rw [← re_inner_eq_norm_sq_sqrt hT w, h]
  have hs : CFC.sqrt T w = 0 := by
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hnorm
  have hTsq : T = CFC.sqrt T * CFC.sqrt T := (CFC.sqrt_mul_sqrt_self T hT).symm
  rw [hTsq]
  simp [hs]

/-- **A positive contraction whose compression to `ran Π` is a sub-projection `P`
maps `ran Π` onto `ran P`.**

This is the elementary block-matrix step behind both [RRS] (18) (`Y ≥ 0`, `Y Π = 0`) and
[RRS] (26) (the monotonicity of `Π ρ_t Π`). -/
theorem mul_proj_eq_of_compress_eq {A P Q : H →L[ℂ] H} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hQ : IsStarProjection Q) (hP : IsStarProjection P) (hPQ : P * Q = P) (hQP : Q * P = P)
    (hcomp : ∀ v : H, Q v = v → RCLike.re (inner ℂ v (A v)) = RCLike.re (inner ℂ v (P v))) :
    A * Q = P := by
  have hone : (0 : H →L[ℂ] H) ≤ 1 - A := sub_nonneg.mpr hA1
  -- on `ran P` the operator `A` is the identity
  have step1 : ∀ w : H, P w = w → A w = w := by
    intro w hw
    have hQw : Q w = w := by
      calc Q w = Q (P w) := by rw [hw]
        _ = (Q * P) w := rfl
        _ = P w := by rw [hQP]
        _ = w := hw
    have h1 : RCLike.re (inner ℂ w (A w)) = RCLike.re (inner ℂ w w) := by
      rw [hcomp w hQw, hw]
    have h2 : RCLike.re (inner ℂ w ((1 - A) w)) = 0 := by
      simp only [sub_apply, one_apply_eq_self, inner_sub_right,
        map_sub]
      rw [h1]; ring
    have h3 := eq_zero_of_re_inner_eq_zero hone h2
    simp only [sub_apply, one_apply_eq_self,
      sub_eq_zero] at h3
    exact h3.symm
  -- on the part of `ran Q` orthogonal to `ran P` it vanishes
  have step2 : ∀ w : H, Q w = w → P w = 0 → A w = 0 := by
    intro w hQw hPw
    refine eq_zero_of_re_inner_eq_zero hA0 ?_
    rw [hcomp w hQw, hPw]
    simp
  ext z
  have hQz : Q (Q z) = Q z := by
    have := hQ.isIdempotentElem
    calc Q (Q z) = (Q * Q) z := rfl
      _ = Q z := by rw [this]
  have hP1 : P (P (Q z)) = P (Q z) := by
    have := hP.isIdempotentElem
    calc P (P (Q z)) = (P * P) (Q z) := rfl
      _ = P (Q z) := by rw [this]
  have hsplit : A (Q z) = P (Q z) := by
    have hdecomp : Q z = P (Q z) + (Q z - P (Q z)) := by abel
    have hA2 : A (Q z - P (Q z)) = 0 := by
      refine step2 _ ?_ ?_
      · rw [map_sub, hQz]
        congr 1
        calc Q (P (Q z)) = (Q * P) (Q z) := rfl
          _ = P (Q z) := by rw [hQP]
      · rw [map_sub, hP1, sub_self]
    calc A (Q z) = A (P (Q z)) + A (Q z - P (Q z)) := by rw [← map_add, ← hdecomp]
      _ = P (Q z) + 0 := by rw [hA2, step1 _ hP1]
      _ = P (Q z) := by rw [add_zero]
  calc (A * Q) z = A (Q z) := rfl
    _ = P (Q z) := hsplit
    _ = (P * Q) z := rfl
    _ = P z := by rw [hPQ]

/-- The complementary compression: `A - P = (1 - Q) A (1 - Q)`. -/
theorem sub_eq_compl_compress {A P Q : H →L[ℂ] H} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hQ : IsStarProjection Q) (hP : IsStarProjection P) (hPQ : P * Q = P) (hQP : Q * P = P)
    (hcomp : ∀ v : H, Q v = v → RCLike.re (inner ℂ v (A v)) = RCLike.re (inner ℂ v (P v))) :
    A - P = (1 - Q) * A * (1 - Q) := by
  have hAQ : A * Q = P := mul_proj_eq_of_compress_eq hA0 hA1 hQ hP hPQ hQP hcomp
  have hQA : Q * A = P := by
    have := congrArg star hAQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hA0.isSelfAdjoint.star_eq,
      hP.isSelfAdjoint.star_eq] at this
  have hQAQ : Q * A * Q = P := by rw [hQA, hPQ]
  have expand : (1 - Q) * A * (1 - Q) = A - Q * A - A * Q + Q * A * Q := by noncomm_ring
  rw [expand, hQA, hAQ, hPQ]
  abel

/-- `P ≤ A` under the same hypotheses. -/
theorem le_of_compress_eq {A P Q : H →L[ℂ] H} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hQ : IsStarProjection Q) (hP : IsStarProjection P) (hPQ : P * Q = P) (hQP : Q * P = P)
    (hcomp : ∀ v : H, Q v = v → RCLike.re (inner ℂ v (A v)) = RCLike.re (inner ℂ v (P v))) :
    P ≤ A := by
  rw [← sub_nonneg, sub_eq_compl_compress hA0 hA1 hQ hP hPQ hQP hcomp]
  have hstar : star (1 - Q) = 1 - Q := by
    rw [star_sub, star_one, hQ.isSelfAdjoint.star_eq]
  calc (0 : H →L[ℂ] H) ≤ star (1 - Q) * A * (1 - Q) := star_left_conjugate_nonneg hA0 _
    _ = (1 - Q) * A * (1 - Q) := by rw [hstar]

/-! ### Order facts -/

/-- **Monotonicity of the quadratic form** of a bounded operator. -/
theorem re_inner_mono {A B : H →L[ℂ] H} (h : A ≤ B) (x : H) :
    RCLike.re (inner ℂ x (A x) : ℂ) ≤ RCLike.re (inner ℂ x (B x) : ℂ) := by
  have h0 := re_inner_nonneg_of_nonneg (sub_nonneg.mpr h) x
  rw [sub_apply, inner_sub_right, map_sub] at h0
  linarith

end Absorbing

/-!
### The mass outside a projection, and the Heisenberg picture
-/

namespace TraceClassOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- `B ↦ Re tr (ρ B)` is monotone for the Loewner order, for positive `ρ`. -/
theorem re_trace_mul_mono {ρ : TraceClassOp H} (hρ : 0 ≤ ρ.toCLM) {B₁ B₂ : H →L[ℂ] H}
    (h : B₁ ≤ B₂) : (trace (ρ.toCLM * B₁)).re ≤ (trace (ρ.toCLM * B₂)).re := by
  have h0 : (0 : ℂ) ≤ trace (ρ.toCLM * (B₂ - B₁)) := trace_mul_nonneg hρ (sub_nonneg.mpr h)
  rw [mul_sub, trace_sub' (ρ.isTraceClass.mul_right _) (ρ.isTraceClass.mul_right _)] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.sub_re] at h1
  linarith

theorem re_trace_mul_nonneg {ρ : TraceClassOp H} (hρ : 0 ≤ ρ.toCLM) {B : H →L[ℂ] H}
    (hB : 0 ≤ B) : 0 ≤ (trace (ρ.toCLM * B)).re := by
  simpa using (Complex.le_def.mp (trace_mul_nonneg hρ hB)).1

/-- **The mass of `ρ` outside the range of `P`**, `m(ρ) = Re tr (ρ (1 - P))`. -/
noncomputable def mass (P : H →L[ℂ] H) (ρ : TraceClassOp H) : ℝ :=
  (trace (ρ.toCLM * (1 - P))).re

theorem mass_eq_sub (P : H →L[ℂ] H) (ρ : TraceClassOp H) :
    mass P ρ = (trace ρ.toCLM).re - (trace (ρ.toCLM * P)).re := by
  rw [mass, mul_sub, mul_one, trace_sub' ρ.isTraceClass (ρ.isTraceClass.mul_right _)]
  simp

theorem mass_nonneg {P : H →L[ℂ] H} (hP : IsStarProjection P) {ρ : TraceClassOp H}
    (hρ : 0 ≤ ρ.toCLM) : 0 ≤ mass P ρ :=
  re_trace_mul_nonneg hρ hP.one_sub.nonneg

/-- For a density operator the mass is `1 - Re tr (ρ P)`. -/
theorem mass_of_isDensityOperator {P : H →L[ℂ] H} {ρ : TraceClassOp H}
    (hρ : IsDensityOperator ρ.toCLM) :
    mass P ρ = 1 - (trace (ρ.toCLM * P)).re := by
  rw [mass_eq_sub, trace_of_isDensityOperator hρ]
  simp

/-- **Moving a two-sided compression across the trace pairing**: `tr (Q ρ Q B) = tr (ρ Q B Q)`.

A general fact about the trace; its natural home is `MathematicalPhysics/TraceClass/Trace.lean`. -/
theorem trace_sandwich_mul (Q : H →L[ℂ] H) (ρ : TraceClassOp H) (B : H →L[ℂ] H) :
    trace ((Q * ρ.toCLM * Q) * B) = trace (ρ.toCLM * (Q * B * Q)) := by
  have hQρ : IsTraceClass (Q * ρ.toCLM) := ρ.isTraceClass.mul_left Q
  calc trace ((Q * ρ.toCLM * Q) * B) = trace ((Q * ρ.toCLM) * (Q * B)) := by
        rw [mul_assoc, mul_assoc]
    _ = trace ((Q * B) * (Q * ρ.toCLM)) := trace_mul_comm hQρ _
    _ = trace ((Q * B * Q) * ρ.toCLM) := by rw [mul_assoc (Q * B) Q, mul_assoc]
    _ = trace (ρ.toCLM * (Q * B * Q)) := (trace_mul_comm ρ.isTraceClass _).symm

/-- `Re tr (ρ (r • B)) = r Re tr (ρ B)` for a real scalar. -/
theorem re_trace_mul_real_smul (ρ : TraceClassOp H) (r : ℝ) (B : H →L[ℂ] H) :
    (trace (ρ.toCLM * (r • B))).re = r * (trace (ρ.toCLM * B)).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r B, mul_smul_comm, trace_smul]
  simp

/-! #### The dual (Heisenberg) map of a positive, trace-preserving map -/

theorem dualMap_one_of_isTracePreserving (b : HilbertBasis κ ℂ H)
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H} (htr : IsTracePreserving Ψ) :
    dualMap Ψ 1 = 1 := by
  refine pairing_injective ?_
  rw [pairing_dualMap b]
  ext ρ
  simp [htr ρ]

theorem dualMap_mono (b : HilbertBasis κ ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hpos : IsPositivityPreserving Ψ) {V W : H →L[ℂ] H} (h : V ≤ W) :
    dualMap Ψ V ≤ dualMap Ψ W := by
  have hsplit : dualMap Ψ W = dualMap Ψ (W - V) + dualMap Ψ V := by
    rw [← dualMap_add b, sub_add_cancel]
  rw [← sub_nonneg, hsplit, add_sub_cancel_right]
  exact dualMap_nonneg b hpos (sub_nonneg.mpr h)

end TraceClassOp

/-!
### Absorbing subspaces of a quantum Markov semigroup
-/

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- **`ran P` is absorbing**: the mass inside `ran P` never decreases along the flow.
Equivalently `T_t P ≥ P` for the Heisenberg dual (`proj_le_dual_proj`). -/
def IsAbsorbing (S : QuantumMarkovSemigroup H) (P : H →L[ℂ] H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ρ : TraceClassOp H, 0 ≤ ρ.toCLM →
    (trace (ρ.toCLM * P)).re ≤ (trace ((S t ρ).toCLM * P)).re

/-- **The pure states supported on `ran P` are stationary.**  This is what [RRS] (25)–(26)
really use, and it is strictly stronger than `IsAbsorbing` (see `IsFixingProj.isAbsorbing`). -/
def IsFixingProj (S : QuantumMarkovSemigroup H) (P : H →L[ℂ] H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ u : H, P u = u → S t (mkRankOne u u) = mkRankOne u u

variable {S : QuantumMarkovSemigroup H} {P : H →L[ℂ] H}

theorem dual_one (b : HilbertBasis κ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t) :
    dualMap (S t) 1 = 1 :=
  dualMap_one_of_isTracePreserving b (S.isTracePreserving ht)

theorem dual_nonneg (b : HilbertBasis κ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t)
    {V : H →L[ℂ] H} (hV : 0 ≤ V) : 0 ≤ dualMap (S t) V :=
  dualMap_nonneg b (S.isPositivityPreserving ht) hV

theorem dual_le_one (b : HilbertBasis κ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t)
    {V : H →L[ℂ] H} (hV : V ≤ 1) : dualMap (S t) V ≤ 1 := by
  rw [← dual_one b S ht]
  exact dualMap_mono b (S.isPositivityPreserving ht) hV

theorem trace_mkRankOne_mul (V : H →L[ℂ] H) (y x : H) :
    trace ((mkRankOne y x).toCLM * V) = inner ℂ y (V x) := by
  rw [← pairing_apply]
  exact pairing_mkRankOne V y x

/-- **The absorbing property, in the Heisenberg picture, on `ran P`.**  Combined with
`T_t P ≤ T_t 1 = 1` the inequality of `IsAbsorbing` is an equality there. -/
theorem re_inner_dual_proj_eq (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) {v : H} (hv : P v = v) :
    RCLike.re (inner ℂ v (dualMap (S t) P v)) = RCLike.re (inner ℂ v (P v)) := by
  have hkey : (inner ℂ v (dualMap (S t) P v) : ℂ) = trace ((S t (mkRankOne v v)).toCLM * P) :=
    inner_dualMap_eq_trace b (S t) P v v
  have hpos : 0 ≤ (mkRankOne v v : TraceClassOp H).toCLM := by
    simpa using rankOne_self_nonneg v
  have hlow := habs t ht (mkRankOne v v) hpos
  rw [trace_mkRankOne_mul P v v] at hlow
  have hup : RCLike.re (inner ℂ v (dualMap (S t) P v)) ≤ RCLike.re (inner ℂ v v) := by
    have h1 : (0 : H →L[ℂ] H) ≤ 1 - dualMap (S t) P :=
      sub_nonneg.mpr (dual_le_one b S ht hP.le_one)
    have h2 := re_inner_nonneg_of_nonneg h1 v
    simp only [sub_apply, one_apply_eq_self, inner_sub_right,
      map_sub] at h2
    linarith
  rw [hv] at hlow
  rw [hv]
  refine le_antisymm hup ?_
  rw [hkey]
  simpa using hlow

theorem proj_le_dual_proj (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) : P ≤ dualMap (S t) P :=
  le_of_compress_eq (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one) hP hP
    hP.isIdempotentElem hP.isIdempotentElem (fun _ hv => re_inner_dual_proj_eq b hP habs ht hv)

theorem dual_proj_mul_proj (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) : dualMap (S t) P * P = P :=
  mul_proj_eq_of_compress_eq (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one) hP hP
    hP.isIdempotentElem hP.isIdempotentElem (fun _ hv => re_inner_dual_proj_eq b hP habs ht hv)

theorem dual_proj_sub_eq (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) :
    dualMap (S t) P - P = (1 - P) * dualMap (S t) P * (1 - P) :=
  sub_eq_compl_compress (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one) hP hP
    hP.isIdempotentElem hP.isIdempotentElem (fun _ hv => re_inner_dual_proj_eq b hP habs ht hv)

end QuantumMarkovSemigroup

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P C : H →L[ℂ] H}

/-! #### The defect operator `Y = T_{t₀}(P) - P` -/

/-- The **defect operator** `Y = T_{t₀}(P) - P` of [RRS] Lemma 7. -/
noncomputable def defect (S : QuantumMarkovSemigroup H) (P : H →L[ℂ] H) (t₀ : ℝ) :
    H →L[ℂ] H := dualMap (S t₀) P - P

theorem defect_eq (S : QuantumMarkovSemigroup H) (P : H →L[ℂ] H) (t₀ : ℝ) :
    S.defect P t₀ = dualMap (S t₀) P - P := rfl

theorem defect_nonneg (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : 0 ≤ S.defect P t₀ :=
  sub_nonneg.mpr (proj_le_dual_proj b hP habs ht₀)

/-- `Y ≤ 1 - P`.  This needs no absorbing hypothesis: it is just `T_{t₀} P ≤ T_{t₀} 1 = 1`,
i.e. positivity and trace preservation of `S t₀`. -/
theorem defect_le_one_sub (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : S.defect P t₀ ≤ 1 - P :=
  sub_le_sub_right (dual_le_one b S ht₀ hP.le_one) P

theorem defect_mul_proj (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : S.defect P t₀ * P = 0 := by
  rw [defect_eq, sub_mul, dual_proj_mul_proj b hP habs ht₀, hP.isIdempotentElem, sub_self]

theorem proj_mul_defect (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : P * S.defect P t₀ = 0 := by
  have h := congrArg star (defect_mul_proj b hP habs ht₀)
  rwa [star_mul, hP.isSelfAdjoint.star_eq,
    (defect_nonneg b hP habs ht₀).isSelfAdjoint.star_eq, star_zero] at h

/-- `Y = (1-P) Y (1-P)`: the defect lives entirely outside `ran P`. -/
theorem compress_defect (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    (1 - P) * S.defect P t₀ * (1 - P) = S.defect P t₀ := by
  have hidem : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  have h : S.defect P t₀ = (1 - P) * dualMap (S t₀) P * (1 - P) :=
    dual_proj_sub_eq b hP habs ht₀
  rw [h]
  calc (1 - P) * ((1 - P) * dualMap (S t₀) P * (1 - P)) * (1 - P)
      = ((1 - P) * (1 - P)) * dualMap (S t₀) P * ((1 - P) * (1 - P)) := by
        simp only [mul_assoc]
    _ = (1 - P) * dualMap (S t₀) P * (1 - P) := by rw [hidem]

/-- `ker Y = ran P` when `Y` is injective on `ker P` — hence `ker P ⊆ (ker Y)ᗮ`. -/
theorem mem_orthogonal_ker_defect (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hreach : ∀ u : H, P u = 0 → S.defect P t₀ u = 0 → u = 0) {u : H} (hu : P u = 0) :
    u ∈ (LinearMap.ker ((S.defect P t₀ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  have hz0 : S.defect P t₀ z = 0 := hz
  have hw : S.defect P t₀ ((1 - P) z) = 0 := by
    have : S.defect P t₀ ((1 - P) z) = S.defect P t₀ z - (S.defect P t₀ * P) z := by
      simp [map_sub]
    rw [this, hz0, defect_mul_proj b hP habs ht₀]
    simp
  have hPw : P ((1 - P) z) = 0 := by
    have : P ((1 - P) z) = (P * (1 - P)) z := rfl
    rw [this, mul_one_sub, hP.isIdempotentElem, sub_self]
    simp
  have hzP : P z = z := by
    have := hreach _ hPw hw
    simp only [sub_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this.symm
  calc (inner ℂ z u : ℂ) = inner ℂ (P z) u := by rw [hzP]
    _ = inner ℂ z (P u) := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hP.isSelfAdjoint.star_eq]
    _ = 0 := by rw [hu, inner_zero_right]

/-! #### The mass along the flow -/

theorem mass_apply_eq (b : HilbertBasis κ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ}
    (ht : 0 ≤ t) (P : H →L[ℂ] H) (ρ : TraceClassOp H) :
    mass P (S t ρ) = mass P ρ - (trace (ρ.toCLM * (dualMap (S t) P - P))).re := by
  rw [mass_eq_sub, mass_eq_sub, ← trace_dualMap b (S t) P ρ, S.trace_apply ht ρ, mul_sub,
    trace_sub' (ρ.isTraceClass.mul_right _) (ρ.isTraceClass.mul_right _)]
  simp only [Complex.sub_re]
  ring

/-- **The mass outside `ran P` is nonincreasing along the flow.** -/
theorem mass_apply_le (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) {ρ : TraceClassOp H}
    (hρ : 0 ≤ ρ.toCLM) : mass P (S t ρ) ≤ mass P ρ := by
  rw [mass_eq_sub, mass_eq_sub, S.trace_apply ht ρ]
  have := habs t ht ρ hρ
  linarith

end QuantumMarkovSemigroup

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P C : H →L[ℂ] H}

/-! #### The minorisation constant `η(δ)` -/

/-- `η(δ) = ‖C⋆ (1-P) f_δ(Y) (1-P) C‖`, the constant of the minorisation step of §4.2. -/
noncomputable def cutoffNorm (S : QuantumMarkovSemigroup H) (P C : H →L[ℂ] H) (t₀ δ : ℝ) : ℝ :=
  ‖star C * ((1 - P) * cfc (cutoff δ) (S.defect P t₀) * (1 - P)) * C‖

theorem cutoffNorm_nonneg (S : QuantumMarkovSemigroup H) (P C : H →L[ℂ] H) (t₀ δ : ℝ) :
    0 ≤ S.cutoffNorm P C t₀ δ := norm_nonneg _

/-- **`η(δ) → 0` as `δ → 0⁺`.**  `f_δ(Y) → 0` strongly on `ker P = (ker Y)ᗮ`, and strong
convergence composed with the compact operator `(1-P) C` is norm convergence. -/
theorem tendsto_cutoffNorm (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hreach : ∀ u : H, P u = 0 → S.defect P t₀ u = 0 → u = 0) (hC : IsCompactOperator C) :
    Tendsto (S.cutoffNorm P C t₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hY : 0 ≤ S.defect P t₀ := defect_nonneg b hP habs ht₀
  have hQstar : star ((1 : H →L[ℂ] H) - P) = 1 - P := by
    rw [star_sub, star_one, hP.isSelfAdjoint.star_eq]
  have hQC : IsCompactOperator (((1 : H →L[ℂ] H) - P) * C) := by
    have := hC.clm_comp ((1 : H →L[ℂ] H) - P)
    simpa [ContinuousLinearMap.toLinearMap_mul] using this
  -- the composition tends to `0` in norm
  have hcomp : Tendsto (fun δ : ℝ => ‖cfc (cutoff δ) (S.defect P t₀) ∘L ((1 - P) * C)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_opNorm_comp_of_isCompactOperator (E := {u : H | P u = 0})
      (isClosed_eq (by fun_prop) continuous_const) (fun u => ?_) hQC ?_ ?_
    · change P (((1 : H →L[ℂ] H) - P) (C u)) = 0
      have : P (((1 : H →L[ℂ] H) - P) (C u)) = (P * (1 - P)) (C u) := rfl
      rw [this, mul_one_sub, hP.isIdempotentElem, sub_self]
      simp
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact norm_cfc_cutoff_le_one hY hδ
    · intro u hu
      exact tendsto_cfc_cutoff_apply hY
        (mem_orthogonal_ker_defect b hP habs ht₀ hreach (hu : P u = 0))
  refine squeeze_zero (fun δ => cutoffNorm_nonneg _ _ _ _ _) (g := fun δ =>
    ‖((1 : H →L[ℂ] H) - P) * C‖ * ‖cfc (cutoff δ) (S.defect P t₀) ∘L ((1 - P) * C)‖)
    (fun δ => ?_) ?_
  · have hfact : star C * ((1 - P) * cfc (cutoff δ) (S.defect P t₀) * (1 - P)) * C
        = star ((1 - P) * C) * (cfc (cutoff δ) (S.defect P t₀) ∘L ((1 - P) * C)) := by
      rw [star_mul, hQstar, ← ContinuousLinearMap.mul_def]
      simp only [mul_assoc]
    rw [cutoffNorm, hfact]
    calc ‖star ((1 - P) * C) * (cfc (cutoff δ) (S.defect P t₀) ∘L ((1 - P) * C))‖
        ≤ ‖star (((1 : H →L[ℂ] H) - P) * C)‖ *
            ‖cfc (cutoff δ) (S.defect P t₀) ∘L ((1 - P) * C)‖ := norm_mul_le _ _
      _ = ‖((1 : H →L[ℂ] H) - P) * C‖ *
            ‖cfc (cutoff δ) (S.defect P t₀) ∘L ((1 - P) * C)‖ := by rw [_root_.norm_star]
  · simpa using hcomp.const_mul ‖((1 : H →L[ℂ] H) - P) * C‖

end QuantumMarkovSemigroup

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P C : H →L[ℂ] H}

/-- **The minorisation step** ([RRS] §4.2, `(Min)` of the plan):
`m (S_{t₀} ρ) ≤ (1 - δ) m ρ + δ η(δ) e_V(ρ)`. -/
theorem mass_apply_le_minorisation (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {D : Set (TraceClassOp H)} {eV : TraceClassOp H → ℝ}
    (htight : ∀ ρ ∈ D, ∀ B : H →L[ℂ] H, 0 ≤ B →
      (trace (((1 - P) * ρ.toCLM * (1 - P)) * B)).re ≤ ‖star C * B * C‖ * eV ρ)
    {ρ : TraceClassOp H} (hρD : ρ ∈ D) (hρ : 0 ≤ ρ.toCLM) {δ : ℝ} (hδ : 0 < δ) :
    mass P (S t₀ ρ) ≤ (1 - δ) * mass P ρ + δ * (S.cutoffNorm P C t₀ δ * eV ρ) := by
  have hY : 0 ≤ S.defect P t₀ := defect_nonneg b hP habs ht₀
  have hQidem : ((1 : H →L[ℂ] H) - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem
  have hQstar : star ((1 : H →L[ℂ] H) - P) = 1 - P := hP.one_sub.isSelfAdjoint.star_eq
  set σ : TraceClassOp H := sandwich ((1 : H →L[ℂ] H) - P) (1 - P) ρ with hσdef
  have hσCLM : σ.toCLM = (1 - P) * ρ.toCLM * (1 - P) := rfl
  have hσpos : 0 ≤ σ.toCLM := by
    rw [hσCLM]
    have h := star_left_conjugate_nonneg hρ ((1 : H →L[ℂ] H) - P)
    rwa [hQstar] at h
  -- (a) the trace of `σ` is the mass
  have htrσ : (trace σ.toCLM).re = mass P ρ := by
    have h2 := trace_sandwich_mul ((1 : H →L[ℂ] H) - P) ρ 1
    simp only [mul_one] at h2
    rw [hQidem] at h2
    rw [hσCLM, h2]
    rfl
  -- (b) a two-sided compression of the test operator does not change the pairing with `σ`
  have hkey : ∀ B : H →L[ℂ] H,
      trace (σ.toCLM * ((1 - P) * B * (1 - P))) = trace (σ.toCLM * B) := by
    intro B
    have hid : ((1 : H →L[ℂ] H) - P) * ((1 - P) * B * (1 - P)) * (1 - P)
        = (1 - P) * B * (1 - P) :=
      calc ((1 : H →L[ℂ] H) - P) * ((1 - P) * B * (1 - P)) * (1 - P)
          = ((1 - P) * (1 - P)) * B * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
        _ = (1 - P) * B * (1 - P) := by rw [hQidem]
    rw [hσCLM, trace_sandwich_mul, trace_sandwich_mul, hid]
  -- (c) the defect only sees the compression
  have hρY : trace (σ.toCLM * S.defect P t₀) = trace (ρ.toCLM * S.defect P t₀) := by
    rw [hσCLM, trace_sandwich_mul, compress_defect b hP habs ht₀]
  -- (d) the functional-calculus minorisation, tested against `σ`
  have hmin : δ * ((trace σ.toCLM).re
        - (trace (σ.toCLM * cfc (cutoff δ) (S.defect P t₀))).re)
      ≤ (trace (σ.toCLM * S.defect P t₀)).re := by
    have hle := re_trace_mul_mono (ρ := σ) hσpos (smul_one_sub_cfc_cutoff_le hY hδ)
    rw [re_trace_mul_real_smul] at hle
    refine le_trans (le_of_eq ?_) hle
    congr 1
    rw [mul_sub, mul_one,
      trace_sub' σ.isTraceClass (σ.isTraceClass.mul_right _), Complex.sub_re]
  -- (e) tightness controls the cut-off term
  have hB : (0 : H →L[ℂ] H) ≤ (1 - P) * cfc (cutoff δ) (S.defect P t₀) * (1 - P) := by
    have h := star_left_conjugate_nonneg (cfc_cutoff_nonneg (S.defect P t₀) δ)
      ((1 : H →L[ℂ] H) - P)
    rwa [hQstar] at h
  have htail : (trace (σ.toCLM * cfc (cutoff δ) (S.defect P t₀))).re
      ≤ S.cutoffNorm P C t₀ δ * eV ρ := by
    have h := htight ρ hρD ((1 - P) * cfc (cutoff δ) (S.defect P t₀) * (1 - P)) hB
    rw [← hσCLM, hkey] at h
    exact h
  -- (f) put it together
  rw [mass_apply_eq b S ht₀ P ρ, ← defect_eq, ← hρY]
  have hmass := htrσ
  nlinarith [hmin, htail, hδ]

end QuantumMarkovSemigroup

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P C : H →L[ℂ] H}

/-- **The Harris / Foster–Lyapunov contraction** (PLAN §4.3).

Under the absorbing property, reachability at `t₀`, tightness against a compact `C` and a
Lyapunov drift for `eV`, the mass outside `ran P` decays geometrically along the sampled
chain, with a constant controlled by the energy of the initial state.

The constants are those of the plan: `lam = δ / (8 K)` and `θ = max (1 - δ/4) ((1+γ)/2)`,
with `δ ∈ (0, 1]` chosen so small that `η(δ) ≤ (1 - γ) / (16 K)`. -/
theorem harris_contraction (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hreach : ∀ u : H, P u = 0 → S.defect P t₀ u = 0 → u = 0)
    (hC : IsCompactOperator C)
    {D : Set (TraceClassOp H)} (hDpos : ∀ ρ ∈ D, 0 ≤ ρ.toCLM) (hDinv : ∀ ρ ∈ D, S t₀ ρ ∈ D)
    {eV : TraceClassOp H → ℝ} (heV : ∀ ρ ∈ D, 0 ≤ eV ρ)
    (htight : ∀ ρ ∈ D, ∀ B : H →L[ℂ] H, 0 ≤ B →
      (trace (((1 - P) * ρ.toCLM * (1 - P)) * B)).re ≤ ‖star C * B * C‖ * eV ρ)
    {γ K : ℝ} (hγ : γ < 1)
    (hlyap : ∀ ρ ∈ D, eV (S t₀ ρ) ≤ γ * eV ρ + K * mass P ρ) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∃ lam, 0 < lam ∧ ∀ ρ ∈ D, ∀ n : ℕ,
      mass P ((S t₀ ^ n) ρ) ≤ θ ^ n * (mass P ρ + lam * eV ρ) := by
  -- normalise `K` to be positive
  set K' : ℝ := max K 1 with hK'def
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKK' : K ≤ K' := le_max_left _ _
  have hlyap' : ∀ ρ ∈ D, eV (S t₀ ρ) ≤ γ * eV ρ + K' * mass P ρ := by
    intro ρ hρ
    have hm0 : 0 ≤ mass P ρ := mass_nonneg hP (hDpos ρ hρ)
    have := hlyap ρ hρ
    nlinarith
  -- choose `δ`
  have hεpos : 0 < (1 - γ) / (16 * K') := by
    have : 0 < 1 - γ := by linarith
    positivity
  obtain ⟨δ, hδη, hδ0, hδ1⟩ :
      ∃ δ : ℝ, S.cutoffNorm P C t₀ δ ≤ (1 - γ) / (16 * K') ∧ 0 < δ ∧ δ < 1 := by
    have hT := tendsto_cutoffNorm b hP habs ht₀ hreach hC
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), S.cutoffNorm P C t₀ δ ≤ (1 - γ) / (16 * K') := by
      filter_upwards [Metric.tendsto_nhds.mp hT ((1 - γ) / (16 * K')) hεpos] with δ hd
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cutoffNorm_nonneg _ _ _ _ _)] at hd
      exact hd.le
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hd1, hd2, hd3⟩ := (h1.and (h2.and h3)).exists
    exact ⟨δ, hd1, hd2, hd3⟩
  set lam : ℝ := δ / (8 * K') with hlamdef
  have hlam0 : 0 < lam := by rw [hlamdef]; positivity
  set θ : ℝ := max (1 - δ / 4) ((1 + γ) / 2) with hθdef
  have hθlt : θ < 1 := max_lt (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := le_trans (by linarith) (le_max_left _ _)
  have hθ1 : 1 - 7 * δ / 8 ≤ θ := le_trans (by linarith) (le_max_left _ _)
  have hθ2 : (1 + γ) / 2 ≤ θ := le_max_right _ _
  have hlamK : lam * K' = δ / 8 := by rw [hlamdef]; field_simp
  -- one step of the contraction
  have onestep : ∀ ρ ∈ D,
      mass P (S t₀ ρ) + lam * eV (S t₀ ρ) ≤ θ * (mass P ρ + lam * eV ρ) := by
    intro ρ hρ
    have hm0 : 0 ≤ mass P ρ := mass_nonneg hP (hDpos ρ hρ)
    have he0 : 0 ≤ eV ρ := heV ρ hρ
    have hη0 : 0 ≤ S.cutoffNorm P C t₀ δ := cutoffNorm_nonneg _ _ _ _ _
    have hmin := mass_apply_le_minorisation b hP habs ht₀ htight hρ (hDpos ρ hρ) hδ0
    have hly := mul_le_mul_of_nonneg_left (hlyap' ρ hρ) hlam0.le
    -- `δ η ≤ lam (1-γ)/2`
    have hδη' : δ * S.cutoffNorm P C t₀ δ ≤ lam * ((1 - γ) / 2) := by
      have h := mul_le_mul_of_nonneg_left hδη hδ0.le
      refine h.trans (le_of_eq ?_)
      rw [hlamdef]; field_simp; ring
    have hcoef : δ * S.cutoffNorm P C t₀ δ + lam * γ ≤ lam * θ := by nlinarith
    have hstep1 : mass P (S t₀ ρ) + lam * eV (S t₀ ρ)
        ≤ (1 - 7 * δ / 8) * mass P ρ
          + (δ * S.cutoffNorm P C t₀ δ + lam * γ) * eV ρ := by nlinarith
    have hstep2 : (1 - 7 * δ / 8) * mass P ρ ≤ θ * mass P ρ :=
      mul_le_mul_of_nonneg_right hθ1 hm0
    have hstep3 : (δ * S.cutoffNorm P C t₀ δ + lam * γ) * eV ρ ≤ (lam * θ) * eV ρ :=
      mul_le_mul_of_nonneg_right hcoef he0
    nlinarith
  -- iterate
  have hDpow : ∀ ρ ∈ D, ∀ n : ℕ, (S t₀ ^ n) ρ ∈ D := by
    intro ρ hρ n
    induction n with
    | zero => simpa using hρ
    | succ n ih =>
        have h : (S t₀ ^ (n + 1)) ρ = S t₀ ((S t₀ ^ n) ρ) := by rw [pow_succ']; rfl
        rw [h]; exact hDinv _ ih
  refine ⟨θ, hθ0, hθlt, lam, hlam0, fun ρ hρ n => ?_⟩
  have hiter : ∀ n : ℕ, mass P ((S t₀ ^ n) ρ) + lam * eV ((S t₀ ^ n) ρ)
      ≤ θ ^ n * (mass P ρ + lam * eV ρ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h : (S t₀ ^ (n + 1)) ρ = S t₀ ((S t₀ ^ n) ρ) := by rw [pow_succ']; rfl
        rw [h]
        calc mass P (S t₀ ((S t₀ ^ n) ρ)) + lam * eV (S t₀ ((S t₀ ^ n) ρ))
            ≤ θ * (mass P ((S t₀ ^ n) ρ) + lam * eV ((S t₀ ^ n) ρ)) :=
              onestep _ (hDpow ρ hρ n)
          _ ≤ θ * (θ ^ n * (mass P ρ + lam * eV ρ)) := by
              exact mul_le_mul_of_nonneg_left ih hθ0
          _ = θ ^ (n + 1) * (mass P ρ + lam * eV ρ) := by ring
  have h0 : 0 ≤ lam * eV ((S t₀ ^ n) ρ) :=
    mul_nonneg hlam0.le (heV _ (hDpow ρ hρ n))
  linarith [hiter n]

end QuantumMarkovSemigroup

/-!
### A Cauchy–Schwarz estimate for the trace norm

`‖A B‖₁ ≤ ‖A⋆‖₂ ‖B‖₂`, in the form needed for `‖Π ρ (1-Π)‖₁ ≤ √(mass ρ)`.
-/

namespace TraceClassOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- `‖T‖₁ = ofReal ‖T‖` for a trace-class operator.  Natural home:
`MathematicalPhysics/TraceClass/Banach.lean`. -/
theorem traceNorm_eq_ofReal_norm (T : TraceClassOp H) :
    traceNorm T.toCLM = ENNReal.ofReal ‖T‖ := by
  rw [norm_def, ENNReal.ofReal_toReal T.isTraceClass]

/-- `‖√ρ X‖₂² = tr (X⋆ ρ X)`.  Natural home: `MathematicalPhysics/TraceClass/Trace.lean`. -/
theorem hsNormSq_sqrt_mul {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) (X : H →L[ℂ] H) :
    hsNormSq (CFC.sqrt ρ * X) = posTrace (star X * ρ * X) := by
  obtain ⟨w, bb, -⟩ := exists_hilbertBasis ℂ H
  have hpos : (0 : H →L[ℂ] H) ≤ star X * ρ * X := star_left_conjugate_nonneg hρ X
  rw [hsNormSq_eq _ bb, posTrace_eq_tsum_re_inner hpos bb, hsSum]
  refine tsum_congr fun i => ?_
  have hinner : (inner ℂ (bb i) ((star X * ρ * X) (bb i)) : ℂ)
      = inner ℂ (X (bb i)) (ρ (X (bb i))) := by
    have h1 : (star X * ρ * X) (bb i) = star X (ρ (X (bb i))) := rfl
    rw [h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hinner, re_inner_eq_norm_sq_sqrt hρ (X (bb i))]
  have h2 : (CFC.sqrt ρ * X) (bb i) = CFC.sqrt ρ (X (bb i)) := rfl
  have h3 : ((‖CFC.sqrt ρ (X (bb i))‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖CFC.sqrt ρ (X (bb i))‖ := by
    rw [← ENNReal.ofReal_coe_nnreal (p := ‖CFC.sqrt ρ (X (bb i))‖₊), coe_nnnorm]
  rw [h2, h3, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Cauchy–Schwarz for the trace norm.**  If `‖A⋆‖₂² ≤ α` and `‖B‖₂² ≤ β` then
`‖A B‖₁ ≤ √α √β`.  Proved from `two_mul_traceNorm_mul_le` with the weights
`t = √(β+ε)/√(α+ε)`, `s = 1/t`, letting `ε → 0⁺`. -/
theorem traceNorm_mul_le_sqrt {A B : H →L[ℂ] H} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : hsNormSq (star A) ≤ ENNReal.ofReal α) (hB : hsNormSq B ≤ ENNReal.ofReal β) :
    traceNorm (A * B) ≤ ENNReal.ofReal (Real.sqrt α * Real.sqrt β) := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      traceNorm (A * B) ≤ ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
    intro ε hε
    have hα' : (0 : ℝ) < α + ε := by linarith
    have hβ' : (0 : ℝ) < β + ε := by linarith
    have hsa : 0 < Real.sqrt (α + ε) := Real.sqrt_pos.mpr hα'
    have hsb : 0 < Real.sqrt (β + ε) := Real.sqrt_pos.mpr hβ'
    have hsa2 : Real.sqrt (α + ε) * Real.sqrt (α + ε) = α + ε := Real.mul_self_sqrt hα'.le
    have hsb2 : Real.sqrt (β + ε) * Real.sqrt (β + ε) = β + ε := Real.mul_self_sqrt hβ'.le
    set tr : ℝ := Real.sqrt (β + ε) / Real.sqrt (α + ε) with htr
    set sr : ℝ := Real.sqrt (α + ε) / Real.sqrt (β + ε) with hsr
    have htr0 : 0 < tr := by rw [htr]; positivity
    have hsr0 : 0 < sr := by rw [hsr]; positivity
    have htrsr : tr * sr = 1 := by rw [htr, hsr]; field_simp
    have harith : tr * (α + ε) + sr * (β + ε)
        = 2 * (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
      have e1 : tr * (α + ε) = Real.sqrt (β + ε) * Real.sqrt (α + ε) := by
        rw [htr, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
      have e2 : sr * (β + ε) = Real.sqrt (α + ε) * Real.sqrt (β + ε) := by
        rw [hsr, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
      rw [e1, e2]; ring
    set t : ℝ≥0 := tr.toNNReal with ht
    set s : ℝ≥0 := sr.toNNReal with hs
    have hts : t * s = 1 := by
      rw [ht, hs, ← Real.toNNReal_mul htr0.le, htrsr, Real.toNNReal_one]
    have hmain := two_mul_traceNorm_mul_le A B hts
    have hcoeT : (t : ℝ≥0∞) = ENNReal.ofReal tr := rfl
    have hcoeS : (s : ℝ≥0∞) = ENNReal.ofReal sr := rfl
    have hub : (t : ℝ≥0∞) * hsNormSq (star A) + (s : ℝ≥0∞) * hsNormSq B
        ≤ ENNReal.ofReal (2 * (Real.sqrt (α + ε) * Real.sqrt (β + ε))) := by
      have h1 : (t : ℝ≥0∞) * hsNormSq (star A) ≤ ENNReal.ofReal (tr * (α + ε)) := by
        rw [ENNReal.ofReal_mul htr0.le, hcoeT]
        gcongr
        exact hA.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have h2 : (s : ℝ≥0∞) * hsNormSq B ≤ ENNReal.ofReal (sr * (β + ε)) := by
        rw [ENNReal.ofReal_mul hsr0.le, hcoeS]
        gcongr
        exact hB.trans (ENNReal.ofReal_le_ofReal (by linarith))
      refine le_trans (add_le_add h1 h2) ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), harith]
    have h2eq : ENNReal.ofReal (2 * (Real.sqrt (α + ε) * Real.sqrt (β + ε)))
        = 2 * ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hfinal : 2 * traceNorm (A * B)
        ≤ 2 * ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
      rw [← h2eq]
      exact hmain.trans hub
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hfinal
  have hcont : Continuous
      (fun ε : ℝ => ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε))) :=
    ENNReal.continuous_ofReal.comp
      (((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))))
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.sqrt α * Real.sqrt β))) := by
    have := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hstep ε hε

end TraceClassOp

namespace TraceClassOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- `‖Q ρ Q‖₁ = Re tr (ρ Q)` for a projection `Q` and a positive `ρ`. -/
theorem norm_sandwich_self {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) {ρ : TraceClassOp H}
    (hρ : 0 ≤ ρ.toCLM) : ‖sandwich Q Q ρ‖ = (trace (ρ.toCLM * Q)).re := by
  have hpos : 0 ≤ (sandwich Q Q ρ).toCLM := by
    have h := star_left_conjugate_nonneg hρ Q
    rwa [hQ.isSelfAdjoint.star_eq] at h
  have h1 : trace ((sandwich Q Q ρ).toCLM) = ((‖sandwich Q Q ρ‖ : ℝ) : ℂ) :=
    trace_eq_norm_of_nonneg hpos
  have h2 : trace ((sandwich Q Q ρ).toCLM) = trace (ρ.toCLM * Q) := by
    have h3 := trace_sandwich_mul Q ρ 1
    simp only [mul_one] at h3
    rw [hQ.isIdempotentElem] at h3
    exact h3
  rw [← h2, h1, Complex.ofReal_re]

/-- `‖√ρ X‖₂² = ‖X ρ X‖₁` for a self-adjoint `X`. -/
theorem hsNormSq_sqrt_mul_selfAdjoint {ρ : TraceClassOp H} (hρ : 0 ≤ ρ.toCLM)
    {X : H →L[ℂ] H} (hX : star X = X) :
    hsNormSq (CFC.sqrt ρ.toCLM * X) = ENNReal.ofReal ‖sandwich X X ρ‖ := by
  have hpos : 0 ≤ (sandwich X X ρ).toCLM := by
    have h := star_left_conjugate_nonneg hρ X
    rwa [hX] at h
  have hcoe : X * ρ.toCLM * X = (sandwich X X ρ).toCLM := rfl
  rw [hsNormSq_sqrt_mul hρ X, hX, hcoe, ← traceNorm_of_nonneg hpos, traceNorm_eq_ofReal_norm]

/-- **`‖ρ - P ρ P‖₁ ≤ 2 √(m(ρ))`** for a density operator `ρ`.

This corrects [RRS] (32)–(33), which claim the (false) bound `‖Π ρ (1-Π)‖₁ ≤ m(ρ)`; the
Cauchy–Schwarz estimate only gives the square root. -/
theorem norm_sub_compress_le {P : H →L[ℂ] H} (hP : IsStarProjection P) {ρ : TraceClassOp H}
    (hρ : IsDensityOperator ρ.toCLM) :
    ‖ρ - sandwich P P ρ‖ ≤ 2 * Real.sqrt (mass P ρ) := by
  obtain ⟨hρ0, hρ1⟩ := isDensityOperator_iff.mp hρ
  have hQ : IsStarProjection ((1 : H →L[ℂ] H) - P) := hP.one_sub
  have hQstar : star ((1 : H →L[ℂ] H) - P) = 1 - P := hQ.isSelfAdjoint.star_eq
  have hPstar : star P = P := hP.isSelfAdjoint.star_eq
  have hsq : CFC.sqrt ρ.toCLM * CFC.sqrt ρ.toCLM = ρ.toCLM := CFC.sqrt_mul_sqrt_self _ hρ0
  set r : H →L[ℂ] H := CFC.sqrt ρ.toCLM with hr
  have hrstar : star r = r := (isSelfAdjoint_cfcSqrt ρ.toCLM).star_eq
  set m : ℝ := mass P ρ with hm
  have hm0 : 0 ≤ m := mass_nonneg hP hρ0
  have hmQ : ‖sandwich ((1 : H →L[ℂ] H) - P) (1 - P) ρ‖ = m := norm_sandwich_self hQ hρ0
  -- `a = ‖P ρ P‖₁ ≤ 1`
  have ha1 : ‖sandwich P P ρ‖ ≤ 1 := by
    rw [norm_sandwich_self hP hρ0]
    have h := re_trace_mul_mono hρ0 hP.le_one
    rw [mul_one] at h
    have h2 : trace ρ.toCLM = ((‖ρ‖ : ℝ) : ℂ) := trace_eq_norm_of_nonneg hρ0
    rw [h2, hρ1] at h
    simpa using h
  have ha0 : 0 ≤ ‖sandwich P P ρ‖ := norm_nonneg _
  -- (B) `‖(1-P) ρ‖₁ ≤ √m`
  have hB : ‖sandwich ((1 : H →L[ℂ] H) - P) 1 ρ‖ ≤ Real.sqrt m := by
    have hAB : (((1 : H →L[ℂ] H) - P) * r) * r = (sandwich ((1 : H →L[ℂ] H) - P) 1 ρ).toCLM := by
      rw [toCLM_sandwich, mul_one, mul_assoc, hsq]
    have hstarA : star (((1 : H →L[ℂ] H) - P) * r) = r * (1 - P) := by
      rw [star_mul, hrstar, hQstar]
    have h1 : hsNormSq (star (((1 : H →L[ℂ] H) - P) * r)) ≤ ENNReal.ofReal m := by
      rw [hstarA, hsNormSq_sqrt_mul_selfAdjoint hρ0 hQstar, hmQ]
    have h2 : hsNormSq r ≤ ENNReal.ofReal 1 := by
      have : hsNormSq (CFC.sqrt ρ.toCLM * (1 : H →L[ℂ] H))
          = ENNReal.ofReal ‖sandwich (1 : H →L[ℂ] H) 1 ρ‖ :=
        hsNormSq_sqrt_mul_selfAdjoint hρ0 (star_one _)
      rw [mul_one] at this
      simpa [hρ1] using this.le
    have := traceNorm_mul_le_sqrt hm0 zero_le_one h1 h2
    rw [hAB] at this
    have hfin := (traceNorm_eq_ofReal_norm (sandwich ((1 : H →L[ℂ] H) - P) 1 ρ)) ▸ this
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
    simpa using this
  -- (C) `‖P ρ (1-P)‖₁ ≤ √m`
  have hC : ‖sandwich P ((1 : H →L[ℂ] H) - P) ρ‖ ≤ Real.sqrt m := by
    have hAB : (P * r) * (r * (1 - P)) = (sandwich P ((1 : H →L[ℂ] H) - P) ρ).toCLM := by
      rw [toCLM_sandwich, mul_assoc, ← mul_assoc r r, hsq, mul_assoc]
    have hstarA : star (P * r) = r * P := by rw [star_mul, hrstar, hPstar]
    have h1 : hsNormSq (star (P * r)) ≤ ENNReal.ofReal ‖sandwich P P ρ‖ := by
      rw [hstarA, hsNormSq_sqrt_mul_selfAdjoint hρ0 hPstar]
    have h2 : hsNormSq (r * ((1 : H →L[ℂ] H) - P)) ≤ ENNReal.ofReal m := by
      rw [hsNormSq_sqrt_mul_selfAdjoint hρ0 hQstar, hmQ]
    have hcs := traceNorm_mul_le_sqrt ha0 hm0 h1 h2
    rw [hAB] at hcs
    have hfin := (traceNorm_eq_ofReal_norm (sandwich P ((1 : H →L[ℂ] H) - P) ρ)) ▸ hcs
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
    refine hle.trans ?_
    have : Real.sqrt ‖sandwich P P ρ‖ ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt ha1
    nlinarith [Real.sqrt_nonneg m, Real.sqrt_nonneg ‖sandwich P P ρ‖]
  -- (A) the decomposition
  have hdecomp : ρ - sandwich P P ρ
      = sandwich ((1 : H →L[ℂ] H) - P) 1 ρ + sandwich P ((1 : H →L[ℂ] H) - P) ρ := by
    apply toCLM_injective
    simp only [toCLM_sub, toCLM_add, toCLM_sandwich, mul_one]
    noncomm_ring
  rw [hdecomp]
  calc ‖sandwich ((1 : H →L[ℂ] H) - P) 1 ρ + sandwich P ((1 : H →L[ℂ] H) - P) ρ‖
      ≤ ‖sandwich ((1 : H →L[ℂ] H) - P) 1 ρ‖ + ‖sandwich P ((1 : H →L[ℂ] H) - P) ρ‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt m + Real.sqrt m := add_le_add hB hC
    _ = 2 * Real.sqrt m := by ring

end TraceClassOp

namespace Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- Two positive operators are ordered as soon as their quadratic forms are. -/
theorem le_of_re_inner_le {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x, RCLike.re (inner ℂ x (A x)) ≤ RCLike.re (inner ℂ x (B x))) : A ≤ B := by
  rw [← sub_nonneg]
  refine nonneg_of_forall_inner_nonneg fun v => ?_
  have e1 : (inner ℂ v (A v) : ℂ) = ((RCLike.re (inner ℂ v (A v)) : ℝ) : ℂ) :=
    inner_eq_re_of_nonneg hA v
  have e2 : (inner ℂ v (B v) : ℂ) = ((RCLike.re (inner ℂ v (B v)) : ℝ) : ℂ) :=
    inner_eq_re_of_nonneg hB v
  have hrw : (inner ℂ v ((B - A) v) : ℂ)
      = ((RCLike.re (inner ℂ v (B v)) - RCLike.re (inner ℂ v (A v)) : ℝ) : ℂ) := by
    simp only [sub_apply, inner_sub_right]
    rw [e1, e2]
    simp
  rw [hrw]
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · simpa using sub_nonneg.mpr (h v)
  · simp

/-- **`|v⟩⟨v| ≤ ‖v‖² Π` for a vector of the range of a star projection `Π`.** -/
theorem rankOne_le_smul_proj {P : H →L[ℂ] H} (hP : IsStarProjection P) {v : H} (hv : P v = v) :
    (rankOne v v : H →L[ℂ] H) ≤ (‖v‖ ^ 2 : ℝ) • P := by
  have hPsa : ∀ x y : H, (inner ℂ (P x) y : ℂ) = inner ℂ x (P y) := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq]
  have hPP : ∀ x : H, P (P x) = P x := by
    intro x
    change (P * P) x = P x
    rw [hP.isIdempotentElem.eq]
  have hPsq : ∀ x : H, (inner ℂ x (P x) : ℂ) = inner ℂ (P x) (P x) := by
    intro x
    rw [hPsa x (P x), hPP x]
  have hreP : ∀ x : H, RCLike.re (inner ℂ x (P x) : ℂ) = ‖P x‖ ^ 2 := by
    intro x
    rw [hPsq x]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (P x)
  have himP : ∀ x : H, RCLike.im (inner ℂ x (P x) : ℂ) = 0 := by
    intro x
    rw [hPsq x]
    exact inner_self_im (𝕜 := ℂ) (P x)
  have hreS : ∀ x : H, RCLike.re (inner ℂ x (((‖v‖ ^ 2 : ℝ) • P) x) : ℂ)
      = ‖v‖ ^ 2 * ‖P x‖ ^ 2 := by
    intro x
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ((‖v‖ : ℝ) ^ 2) P,
      smul_apply, inner_smul_right, RCLike.re_ofReal_mul, hreP x]
  have himS : ∀ x : H, RCLike.im (inner ℂ x (((‖v‖ ^ 2 : ℝ) • P) x) : ℂ) = 0 := by
    intro x
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ((‖v‖ : ℝ) ^ 2) P,
      smul_apply, inner_smul_right, RCLike.im_ofReal_mul, himP x, mul_zero]
  have hnn : (0 : H →L[ℂ] H) ≤ (‖v‖ ^ 2 : ℝ) • P := by
    refine nonneg_of_forall_inner_nonneg fun x => ?_
    refine RCLike.nonneg_iff.mpr ⟨?_, himS x⟩
    rw [hreS x]
    positivity
  refine le_of_re_inner_le (rankOne_self_nonneg v) hnn fun x => ?_
  rw [hreS x]
  have hl : RCLike.re (inner ℂ x (rankOne v v x) : ℂ) = ‖(inner ℂ v x : ℂ)‖ ^ 2 := by
    have he : (inner ℂ x (rankOne v v x) : ℂ)
        = (inner ℂ v x : ℂ) * (starRingEnd ℂ) (inner ℂ v x) := by
      rw [rankOne_apply, inner_smul_right, inner_conj_symm]
    rw [he, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hl]
  have hvx : (inner ℂ v x : ℂ) = inner ℂ v (P x) := by rw [← hPsa v x, hv]
  rw [hvx]
  calc ‖(inner ℂ v (P x) : ℂ)‖ ^ 2 ≤ (‖v‖ * ‖P x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) v (P x)) 2
    _ = ‖v‖ ^ 2 * ‖P x‖ ^ 2 := by ring

end Absorbing

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P : H →L[ℂ] H}

/-! #### Consequences of `IsFixingProj` -/

/-- A unit vector of `ran P` gives a star projection `|v⟩⟨v|` below `P`. -/
theorem isStarProjection_rankOne {v : H} (hnv : ‖v‖ = 1) :
    IsStarProjection (rankOne v v) where
  isIdempotentElem := by
    change rankOne v v * rankOne v v = rankOne v v
    rw [rankOne_mul_rankOne]
    rw [inner_self_eq_norm_sq_to_K, hnv]
    simp
  isSelfAdjoint := star_rankOne_self v

/-- **[RRS] (26)**: `T_s (|v⟩⟨v|) ≥ |v⟩⟨v|` for a unit vector `v ∈ ran P`, when the states
supported on `ran P` are stationary. -/
theorem rankOne_le_dual_rankOne (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (hfix : IsFixingProj S P) {s : ℝ} (hs : 0 ≤ s) {v : H} (hv : P v = v) (hnv : ‖v‖ = 1) :
    rankOne v v ≤ dualMap (S s) (rankOne v v) := by
  have hR : IsStarProjection (rankOne v v) := isStarProjection_rankOne hnv
  have hRP : rankOne v v * P = rankOne v v := by
    ext z
    change rankOne v v (P z) = rankOne v v z
    rw [rankOne_apply, rankOne_apply]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq, hv]
  have hPR : P * rankOne v v = rankOne v v := by
    ext z
    change P (rankOne v v z) = rankOne v v z
    rw [rankOne_apply, map_smul, hv]
  refine le_of_compress_eq (dual_nonneg b S hs hR.nonneg) (dual_le_one b S hs hR.le_one)
    hP hR hRP hPR (fun w hw => ?_)
  have h1 : (inner ℂ w (dualMap (S s) (rankOne v v) w) : ℂ)
      = trace ((S s (mkRankOne w w)).toCLM * rankOne v v) :=
    inner_dualMap_eq_trace b (S s) (rankOne v v) w w
  rw [h1, hfix s hs w hw, trace_mkRankOne_mul]

/-- **[RRS] (24)–(27)**: `Re ⟪v, ρ v⟫` is nondecreasing along the flow for `v ∈ ran P`. -/
theorem re_inner_apply_le (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (hfix : IsFixingProj S P) {s : ℝ} (hs : 0 ≤ s) {ν : TraceClassOp H} (hν : 0 ≤ ν.toCLM)
    {v : H} (hv : P v = v) :
    RCLike.re (inner ℂ v (ν.toCLM v)) ≤ RCLike.re (inner ℂ v ((S s ν).toCLM v)) := by
  -- the unit case
  have unit : ∀ u : H, P u = u → ‖u‖ = 1 →
      RCLike.re (inner ℂ u (ν.toCLM u)) ≤ RCLike.re (inner ℂ u ((S s ν).toCLM u)) := by
    intro u hu hnu
    have e1 : (inner ℂ u (ν.toCLM u) : ℂ) = trace (ν.toCLM * rankOne u u) := by
      rw [trace_mul_comm ν.isTraceClass]
      exact (trace_mkRankOne_mul ν.toCLM u u).symm
    have e2 : (inner ℂ u ((S s ν).toCLM u) : ℂ)
        = trace (ν.toCLM * dualMap (S s) (rankOne u u)) := by
      rw [trace_dualMap b (S s) (rankOne u u) ν, trace_mul_comm (S s ν).isTraceClass]
      exact (trace_mkRankOne_mul (S s ν).toCLM u u).symm
    rw [e1, e2]
    have := re_trace_mul_mono hν (rankOne_le_dual_rankOne b hP hfix hs hu hnu)
    simpa using this
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hn0 : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
    set u : H := (‖v‖⁻¹ : ℂ) • v with hudef
    have hnu : ‖u‖ = 1 := by
      rw [hudef, norm_smul]
      simp [inv_mul_cancel₀ hn0.ne']
    have hPu : P u = u := by rw [hudef, map_smul, hv]
    have hvu : v = (‖v‖ : ℂ) • u := by
      rw [hudef, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hn0.ne', Complex.ofReal_one, one_smul]
    have hscale : ∀ T : H →L[ℂ] H,
        RCLike.re (inner ℂ v (T v)) = ‖v‖ ^ 2 * RCLike.re (inner ℂ u (T u)) := by
      intro T
      conv_lhs => rw [hvu]
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp
      ring
    rw [hscale ν.toCLM, hscale (S s ν).toCLM]
    exact mul_le_mul_of_nonneg_left (unit u hPu hnu) (by positivity)

end QuantumMarkovSemigroup

namespace TraceClassOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- For ordered positive trace-class operators the trace norm is additive on the difference. -/
theorem norm_sub_of_le {X Y : TraceClassOp H} (hX : 0 ≤ X.toCLM) (hY : 0 ≤ Y.toCLM)
    (h : X.toCLM ≤ Y.toCLM) : ‖Y - X‖ = ‖Y‖ - ‖X‖ := by
  have hd : 0 ≤ (Y - X).toCLM := by rw [toCLM_sub]; exact sub_nonneg.mpr h
  have h1 : ((‖Y - X‖ : ℝ) : ℂ) = ((‖Y‖ : ℝ) : ℂ) - ((‖X‖ : ℝ) : ℂ) := by
    rw [← trace_eq_norm_of_nonneg hd, ← trace_eq_norm_of_nonneg hX,
      ← trace_eq_norm_of_nonneg hY, toCLM_sub,
      trace_sub' Y.isTraceClass X.isTraceClass]
  exact_mod_cast h1

end TraceClassOp

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P : H →L[ℂ] H}

/-- **`IsFixingProj` implies `IsAbsorbing`.**  The converse fails: for `P = 1` the absorbing
property is vacuous, while `IsFixingProj` says that every pure state is stationary. -/
theorem IsFixingProj.isAbsorbing (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (hfix : IsFixingProj S P) : IsAbsorbing S P := by
  have hdual : ∀ t : ℝ, 0 ≤ t → P ≤ dualMap (S t) P := by
    intro t ht
    refine le_of_compress_eq (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one)
      hP hP hP.isIdempotentElem hP.isIdempotentElem (fun v hv => ?_)
    have h1 : (inner ℂ v (dualMap (S t) P v) : ℂ) = trace ((S t (mkRankOne v v)).toCLM * P) :=
      inner_dualMap_eq_trace b (S t) P v v
    rw [h1, hfix t ht v hv, trace_mkRankOne_mul]
  intro t ht ρ hρ
  have h := re_trace_mul_mono hρ (hdual t ht)
  rwa [trace_dualMap b (S t) P ρ] at h

end QuantumMarkovSemigroup

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P : H →L[ℂ] H}

/-- **The quantitative form of [RRS] Lemma 5.**

If the states supported on `ran P` are stationary and the mass of `ρ_t = S t ρ₀` outside
`ran P` tends to `0`, then `ρ_t` converges in trace norm to a density operator `ρ_∞`
supported on `ran P`, with the explicit rate `‖ρ_t - ρ_∞‖₁ ≤ 3 √(m(ρ_t))`.

The square root is unavoidable: [RRS] (32) claims `‖Π ρ (1-Π)‖₁ ≤ m(ρ)`, but Cauchy–Schwarz
only gives `√(‖Π ρ Π‖₁ · m(ρ))`. -/
theorem exists_limit_of_tendsto_mass (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (hfix : IsFixingProj S P) {ρ₀ : TraceClassOp H} (hρ₀ : IsDensityOperator ρ₀.toCLM)
    (hlim : Tendsto (fun t : ℝ => mass P (S t ρ₀)) atTop (𝓝 0)) :
    ∃ rinf : TraceClassOp H, IsDensityOperator rinf.toCLM ∧ sandwich P P rinf = rinf ∧
      ∀ t : ℝ, 0 ≤ t → ‖S t ρ₀ - rinf‖ ≤ 3 * Real.sqrt (mass P (S t ρ₀)) := by
  have hPsa : ∀ y z : H, (inner ℂ (P y) z : ℂ) = inner ℂ y (P z) := by
    intro y z
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq]
  have hPP : ∀ x : H, P (P x) = P x := by
    intro x
    have h := hP.isIdempotentElem
    change (P * P) x = P x
    rw [h]
  have hdens : ∀ t : ℝ, 0 ≤ t → IsDensityOperator (S t ρ₀).toCLM := fun t ht =>
    S.isDensityOperator_apply ht hρ₀
  have hposρ : ∀ t : ℝ, 0 ≤ t → 0 ≤ (S t ρ₀).toCLM := fun t ht =>
    (isDensityOperator_iff.mp (hdens t ht)).1
  have hnatpos : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) := fun n => Nat.cast_nonneg n
  set r : ℝ → TraceClassOp H := fun t => sandwich P P (S t ρ₀) with hrdef
  have hrpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ (r t).toCLM := by
    intro t ht
    have h := star_left_conjugate_nonneg (hposρ t ht) P
    rwa [hP.isSelfAdjoint.star_eq] at h
  have hmass0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ mass P (S t ρ₀) := fun t ht => mass_nonneg hP (hposρ t ht)
  have hmass1 : ∀ t : ℝ, 0 ≤ t → mass P (S t ρ₀) ≤ 1 := by
    intro t ht
    rw [mass_of_isDensityOperator (hdens t ht)]
    have := re_trace_mul_nonneg (hposρ t ht) hP.nonneg
    linarith
  have hrnorm : ∀ t : ℝ, 0 ≤ t → ‖r t‖ = 1 - mass P (S t ρ₀) := by
    intro t ht
    simp only [hrdef]
    rw [norm_sandwich_self hP (hposρ t ht), mass_of_isDensityOperator (hdens t ht)]
    ring
  -- (1) monotonicity of `r`, [RRS] (23)
  have hmono : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → (r t).toCLM ≤ (r (t + s)).toCLM := by
    intro t s ht hs
    have hstep : S (t + s) ρ₀ = S s (S t ρ₀) := by
      rw [add_comm]
      exact S.apply_add hs ht ρ₀
    refine le_of_re_inner_le (hrpos t ht) (hrpos (t + s) (by linarith)) fun x => ?_
    have e : ∀ ν : TraceClassOp H, (inner ℂ x ((sandwich P P ν).toCLM x) : ℂ)
        = inner ℂ (P x) (ν.toCLM (P x)) := fun ν => (hPsa x (ν.toCLM (P x))).symm
    simp only [hrdef, e, hstep]
    exact re_inner_apply_le b hP hfix hs (hposρ t ht) (hPP x)
  have hmonoNat : ∀ m n : ℕ, m ≤ n → (r m).toCLM ≤ (r n).toCLM := by
    intro m n hmn
    have hd : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
      have : ((m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have h := hmono (m : ℝ) ((n : ℝ) - (m : ℝ)) (hnatpos m) hd
    simpa using h
  have hnormmono : ∀ m n : ℕ, m ≤ n → ‖r n - r m‖ = ‖r n‖ - ‖r m‖ := fun m n hmn =>
    norm_sub_of_le (hrpos m (hnatpos m)) (hrpos n (hnatpos n)) (hmonoNat m n hmn)
  have hmassNat : Tendsto (fun n : ℕ => mass P (S (n : ℝ) ρ₀)) atTop (𝓝 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  -- (2) `r` is Cauchy along the integers
  have hcauchy : CauchySeq (fun n : ℕ => r n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmassNat) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, hnormmono N n hn, hrnorm _ (hnatpos n), hrnorm _ (hnatpos N)]
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmass0 _ (hnatpos N))] at h1
    have h2 := hmass0 n (hnatpos n)
    linarith
  obtain ⟨rinf, hconv⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- (3) the limit at real times
  have hrlim : ∀ t : ℝ, 0 ≤ t → ‖r t - rinf‖ ≤ mass P (S t ρ₀) := by
    intro t ht
    have hT : Tendsto (fun n : ℕ => ‖r t - r n‖) atTop (𝓝 ‖r t - rinf‖) :=
      (tendsto_const_nhds.sub hconv).norm
    refine le_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    have htn : t ≤ (n : ℝ) := le_trans (Nat.le_ceil t) (by exact_mod_cast hn)
    have hmt : (r t).toCLM ≤ (r (n : ℝ)).toCLM := by
      have h := hmono t ((n : ℝ) - t) ht (by linarith)
      simpa using h
    have hflip : r t - r (n : ℕ) = -(r (n : ℕ) - r t) := by abel
    rw [hflip, norm_neg, norm_sub_of_le (hrpos t ht) (hrpos (n : ℝ) (hnatpos n)) hmt,
      hrnorm _ (hnatpos n), hrnorm t ht]
    have := hmass0 (n : ℝ) (hnatpos n)
    linarith
  refine ⟨rinf, ?_, ?_, ?_⟩
  · rw [isDensityOperator_iff]
    refine ⟨?_, ?_⟩
    · refine ContinuousLinearMap.nonneg_of_tendsto (tendsto_toCLM hconv) ?_
      exact Filter.Eventually.of_forall fun n => hrpos n (hnatpos n)
    · have h1 : Tendsto (fun n : ℕ => ‖r n‖) atTop (𝓝 ‖rinf‖) := hconv.norm
      have hEq : (fun n : ℕ => ‖r n‖) = fun n : ℕ => 1 - mass P (S (n : ℝ) ρ₀) :=
        funext fun n => hrnorm _ (hnatpos n)
      rw [hEq] at h1
      have h2 : Tendsto (fun n : ℕ => 1 - mass P (S (n : ℝ) ρ₀)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hmassNat
      exact tendsto_nhds_unique h1 h2
  · have hfixr : ∀ n : ℕ, sandwich P P (r n) = r n := by
      intro n
      simp only [hrdef]
      rw [← ContinuousLinearMap.comp_apply, sandwich_comp, hP.isIdempotentElem]
    have hc : Tendsto (fun n : ℕ => sandwich P P (r n)) atTop (𝓝 (sandwich P P rinf)) :=
      ((sandwich P P).continuous.tendsto rinf).comp hconv
    simp only [hfixr] at hc
    exact tendsto_nhds_unique hc hconv
  · intro t ht
    have h1 : ‖S t ρ₀ - r t‖ ≤ 2 * Real.sqrt (mass P (S t ρ₀)) :=
      norm_sub_compress_le hP (hdens t ht)
    have h2 := hrlim t ht
    have hm0 := hmass0 t ht
    have hm1 := hmass1 t ht
    have h3 : mass P (S t ρ₀) ≤ Real.sqrt (mass P (S t ρ₀)) := by
      nlinarith [Real.sq_sqrt hm0, Real.sqrt_nonneg (mass P (S t ρ₀)),
        Real.sqrt_le_one.mpr hm1]
    have hsplit : S t ρ₀ - rinf = (S t ρ₀ - r t) + (r t - rinf) := by abel
    calc ‖S t ρ₀ - rinf‖ ≤ ‖S t ρ₀ - r t‖ + ‖r t - rinf‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * Real.sqrt (mass P (S t ρ₀)) + mass P (S t ρ₀) := add_le_add h1 h2
      _ ≤ 3 * Real.sqrt (mass P (S t ρ₀)) := by linarith

end QuantumMarkovSemigroup

namespace QuantumMarkovSemigroup

open TraceClassOp Absorbing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}
variable {S : QuantumMarkovSemigroup H} {P C : H →L[ℂ] H}

/-- `S (n t) = (S t)ⁿ`. -/
theorem apply_natCast_mul (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    S ((n : ℝ) * t) = S t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hcast : ((n : ℝ) + 1) * t = t + (n : ℝ) * t := by ring
      have hnn : (0 : ℝ) ≤ (n : ℝ) * t := by positivity
      rw [Nat.cast_succ, hcast, S.map_add ht hnn, ih, pow_succ']
      rfl

/-- **From the sampled chain to continuous time.**  The mass is nonincreasing, so the discrete
bound at the times `n t₀` controls all times. -/
theorem mass_le_of_iterate (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {ρ : TraceClassOp H} (hρ : 0 ≤ ρ.toCLM) {c θ : ℝ}
    (h : ∀ n : ℕ, mass P ((S t₀ ^ n) ρ) ≤ θ ^ n * c) {t : ℝ} (ht : 0 ≤ t) :
    mass P (S t ρ) ≤ θ ^ ⌊t / t₀⌋₊ * c := by
  set n : ℕ := ⌊t / t₀⌋₊ with hn
  have hle : (n : ℝ) * t₀ ≤ t := by
    have h1 : ((⌊t / t₀⌋₊ : ℕ) : ℝ) ≤ t / t₀ := Nat.floor_le (by positivity)
    rw [hn]
    rw [le_div_iff₀ ht₀] at h1
    exact h1
  have hpow : 0 ≤ ((S t₀ ^ n) ρ).toCLM :=
    (IsPositivityPreserving.pow (S.isPositivityPreserving ht₀.le) n) ρ hρ
  have hsplit : S t ρ = S (t - (n : ℝ) * t₀) ((S t₀ ^ n) ρ) := by
    have h2 : t = (t - (n : ℝ) * t₀) + (n : ℝ) * t₀ := by ring
    rw [show S t ρ = S ((t - (n : ℝ) * t₀) + (n : ℝ) * t₀) ρ by rw [← h2],
      S.apply_add (by linarith) (by positivity), apply_natCast_mul S ht₀.le n]
  rw [hsplit]
  exact le_trans (mass_apply_le habs (by linarith) hpow) (h n)

/-- **The exponential convergence theorem in continuous time.**

Combining `harris_contraction` with the monotonicity of the mass: for every `ρ` in the
tightness set `D`,
`m (S t ρ) ≤ θ ^ ⌊t / t₀⌋ (m ρ + lam · e_V ρ)`  with `θ < 1` and `lam > 0`. -/
theorem harris_exponential (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hreach : ∀ u : H, P u = 0 → S.defect P t₀ u = 0 → u = 0)
    (hC : IsCompactOperator C)
    {D : Set (TraceClassOp H)} (hDpos : ∀ ρ ∈ D, 0 ≤ ρ.toCLM) (hDinv : ∀ ρ ∈ D, S t₀ ρ ∈ D)
    {eV : TraceClassOp H → ℝ} (heV : ∀ ρ ∈ D, 0 ≤ eV ρ)
    (htight : ∀ ρ ∈ D, ∀ B : H →L[ℂ] H, 0 ≤ B →
      (trace (((1 - P) * ρ.toCLM * (1 - P)) * B)).re ≤ ‖star C * B * C‖ * eV ρ)
    {γ K : ℝ} (hγ : γ < 1)
    (hlyap : ∀ ρ ∈ D, eV (S t₀ ρ) ≤ γ * eV ρ + K * mass P ρ) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∃ lam, 0 < lam ∧ ∀ ρ ∈ D, ∀ t : ℝ, 0 ≤ t →
      mass P (S t ρ) ≤ θ ^ ⌊t / t₀⌋₊ * (mass P ρ + lam * eV ρ) := by
  obtain ⟨θ, hθ0, hθ1, lam, hlam, hbound⟩ :=
    harris_contraction b hP habs ht₀.le hreach hC hDpos hDinv heV htight hγ hlyap
  exact ⟨θ, hθ0, hθ1, lam, hlam, fun ρ hρ t ht =>
    mass_le_of_iterate habs ht₀ (hDpos ρ hρ) (hbound ρ hρ) ht⟩

/-- **The qualitative theorem of [RRS] as a corollary.**

Under the Harris hypotheses together with `IsFixingProj`, every density operator of the
tightness set converges in trace norm to a density operator supported on `ran P`. -/
theorem tendsto_of_harris (b : HilbertBasis κ ℂ H) (hP : IsStarProjection P)
    (hfix : IsFixingProj S P) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hreach : ∀ u : H, P u = 0 → S.defect P t₀ u = 0 → u = 0)
    (hC : IsCompactOperator C)
    {D : Set (TraceClassOp H)} (hDpos : ∀ ρ ∈ D, 0 ≤ ρ.toCLM) (hDinv : ∀ ρ ∈ D, S t₀ ρ ∈ D)
    {eV : TraceClassOp H → ℝ} (heV : ∀ ρ ∈ D, 0 ≤ eV ρ)
    (htight : ∀ ρ ∈ D, ∀ B : H →L[ℂ] H, 0 ≤ B →
      (trace (((1 - P) * ρ.toCLM * (1 - P)) * B)).re ≤ ‖star C * B * C‖ * eV ρ)
    {γ K : ℝ} (hγ : γ < 1)
    (hlyap : ∀ ρ ∈ D, eV (S t₀ ρ) ≤ γ * eV ρ + K * mass P ρ)
    {ρ₀ : TraceClassOp H} (hρ₀D : ρ₀ ∈ D) (hρ₀ : IsDensityOperator ρ₀.toCLM) :
    Tendsto (fun t : ℝ => mass P (S t ρ₀)) atTop (𝓝 0) ∧
      ∃ rinf : TraceClassOp H, IsDensityOperator rinf.toCLM ∧ sandwich P P rinf = rinf ∧
        Tendsto (fun t : ℝ => S t ρ₀) atTop (𝓝 rinf) := by
  have habs : IsAbsorbing S P := IsFixingProj.isAbsorbing b hP hfix
  obtain ⟨θ, hθ0, hθ1, lam, hlam, hbound⟩ :=
    harris_exponential b hP habs ht₀ hreach hC hDpos hDinv heV htight hγ hlyap
  -- the mass tends to `0`
  have hfloor : Tendsto (fun t : ℝ => ⌊t / t₀⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Filter.Tendsto.atTop_div_const ht₀ tendsto_id)
  have hθpow : Tendsto (fun t : ℝ => θ ^ ⌊t / t₀⌋₊ * (mass P ρ₀ + lam * eV ρ₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    have h2 := (h1.comp hfloor).mul_const (mass P ρ₀ + lam * eV ρ₀)
    simpa using h2
  have hmass : Tendsto (fun t : ℝ => mass P (S t ρ₀)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hθpow
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mass_nonneg hP (S.isPositivityPreserving ht ρ₀ (hDpos ρ₀ hρ₀D))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hbound ρ₀ hρ₀D t ht
  refine ⟨hmass, ?_⟩
  obtain ⟨rinf, hdens, hsupp, hrate⟩ :=
    exists_limit_of_tendsto_mass b hP hfix hρ₀ hmass
  refine ⟨rinf, hdens, hsupp, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ => 3 * Real.sqrt (mass P (S t ρ₀))) ?_ ?_ ?_
  · filter_upwards with t using norm_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hrate t ht
  · have : Tendsto (fun t : ℝ => Real.sqrt (mass P (S t ρ₀))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hmass
      rw [Function.comp_def] at h
      simpa using h
    simpa using this.const_mul 3

end QuantumMarkovSemigroup
