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

* `TraceClassOp.defect_nonneg`, `TraceClassOp.defect_mul_proj`, `TraceClassOp.defect_le_one_sub`,
  `TraceClassOp.ker_defect`: the elementary structure of `Y = T_{t₀} Π - Π`.
* `QuantumMarkovSemigroup.harris_contraction`: the exponential decay
  `mass ((S t₀)^n ρ) ≤ θ^n (mass ρ + lam * eV ρ)` with `θ < 1`, obtained from the `f_δ`
  minorisation and the Lyapunov drift.
* `QuantumMarkovSemigroup.mass_iterate_le` / `mass_apply_le`: the same in continuous time.
* `QuantumMarkovSemigroup.exists_limit_of_tendsto_mass`: the quantitative form of [RRS]
  Lemma 5 — if the mass tends to `0` then the state converges in trace norm to a state
  supported on `H_L`, with the explicit rate `‖ρ_t - ρ_∞‖₁ ≤ 4 √(mass ρ_t)`.
* `QuantumMarkovSemigroup.tendsto_of_harris`: the qualitative theorem of [RRS] as a corollary.

## Implementation notes

Two statements of [RRS]/the plan turned out to be **wrong** and are corrected here.

* [RRS] (32) drops two square roots: the Cauchy–Schwarz estimate really is
  `‖Π ρ (1-Π)‖₁ ≤ √(‖Π ρ Π‖₁ ‖(1-Π) ρ (1-Π)‖₁) ≤ √(mass ρ)`, *not* `≤ mass ρ`.  Hence
  `‖ρ - Π ρ Π‖₁ ≤ 2 √(mass ρ) + mass ρ` (`TraceClassOp.norm_sub_compress_le`) and the final
  bound of Lemma 5 is `4 √(mass ρ_t)`, not `4 mass ρ_t`.  The exponential rate survives,
  halved.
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
    (hCE : ∀ u : H, C u ∈ E) (hC : IsCompactOperator C) (hbd : ∀ i, ‖A i‖ ≤ 1)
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
  filter_upwards [hev] with i hi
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
      nlinarith [hbd i, norm_nonneg (C x' - y), norm_nonneg (A i)]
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

theorem delta_mul_one_sub_cutoff_le {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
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

theorem cfc_cutoff_le_one {Y : H →L[ℂ] H} (hY : 0 ≤ Y) {δ : ℝ} (hδ : 0 < δ) : cfc (cutoff δ) Y ≤ 1 :=
  cfc_le_one _ _ fun x hx => cutoff_le_one hδ (spectrum_nonneg_of_nonneg hY hx)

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
    simp [ContinuousLinearMap.mul_apply, ← map_add]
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
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
        map_sub]
      rw [h1]; ring
    have h3 := eq_zero_of_re_inner_eq_zero hone h2
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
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

end Absorbing

/-!
### The mass outside a projection, and the Heisenberg picture
-/

namespace TraceClassOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

/-! #### The dual (Heisenberg) map of a positive, trace-preserving map -/

theorem dualMap_one_of_isTracePreserving (b : HilbertBasis ℕ ℂ H)
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H} (htr : IsTracePreserving Ψ) :
    dualMap Ψ 1 = 1 := by
  refine pairing_injective ?_
  rw [pairing_dualMap b]
  ext ρ
  simp [htr ρ]

theorem dualMap_mono (b : HilbertBasis ℕ ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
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

theorem dual_one (b : HilbertBasis ℕ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t) :
    dualMap (S t) 1 = 1 :=
  dualMap_one_of_isTracePreserving b (S.isTracePreserving ht)

theorem dual_nonneg (b : HilbertBasis ℕ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t)
    {V : H →L[ℂ] H} (hV : 0 ≤ V) : 0 ≤ dualMap (S t) V :=
  dualMap_nonneg b (S.isPositivityPreserving ht) hV

theorem dual_le_one (b : HilbertBasis ℕ ℂ H) (S : QuantumMarkovSemigroup H) {t : ℝ} (ht : 0 ≤ t)
    {V : H →L[ℂ] H} (hV : V ≤ 1) : dualMap (S t) V ≤ 1 := by
  rw [← dual_one b S ht]
  exact dualMap_mono b (S.isPositivityPreserving ht) hV

theorem trace_mkRankOne_mul (V : H →L[ℂ] H) (y x : H) :
    trace ((mkRankOne y x).toCLM * V) = inner ℂ y (V x) := by
  rw [← pairing_apply]
  exact pairing_mkRankOne V y x

/-- **The absorbing property, in the Heisenberg picture, on `ran P`.**  Combined with
`T_t P ≤ T_t 1 = 1` the inequality of `IsAbsorbing` is an equality there. -/
theorem re_inner_dual_proj_eq (b : HilbertBasis ℕ ℂ H) (hP : IsStarProjection P)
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
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      map_sub] at h2
    linarith
  rw [hv] at hlow
  rw [hv]
  refine le_antisymm hup ?_
  rw [hkey]
  simpa using hlow

theorem proj_le_dual_proj (b : HilbertBasis ℕ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) : P ≤ dualMap (S t) P :=
  le_of_compress_eq (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one) hP hP
    hP.isIdempotentElem hP.isIdempotentElem (fun _ hv => re_inner_dual_proj_eq b hP habs ht hv)

theorem dual_proj_mul_proj (b : HilbertBasis ℕ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) : dualMap (S t) P * P = P :=
  mul_proj_eq_of_compress_eq (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one) hP hP
    hP.isIdempotentElem hP.isIdempotentElem (fun _ hv => re_inner_dual_proj_eq b hP habs ht hv)

theorem dual_proj_sub_eq (b : HilbertBasis ℕ ℂ H) (hP : IsStarProjection P)
    (habs : IsAbsorbing S P) {t : ℝ} (ht : 0 ≤ t) :
    dualMap (S t) P - P = (1 - P) * dualMap (S t) P * (1 - P) :=
  sub_eq_compl_compress (dual_nonneg b S ht hP.nonneg) (dual_le_one b S ht hP.le_one) hP hP
    hP.isIdempotentElem hP.isIdempotentElem (fun _ hv => re_inner_dual_proj_eq b hP habs ht hv)

end QuantumMarkovSemigroup
