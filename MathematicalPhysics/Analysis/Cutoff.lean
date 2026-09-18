/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The cut-off function `f_δ` and its continuous functional calculus

`f_δ(y) = max (0, 1 - y/δ)` is the continuous cut-off used to replace a spectral projector in
the Harris minorisation of `MathematicalPhysics/Convergence/Absorbing.lean`: it is `1` at `0`,
vanishes for `y ≥ δ`, and satisfies the two inequalities `δ (1 - f_δ y) ≤ y` and
`y f_δ y ≤ δ` on `[0, ∞)`.  Applied to a positive operator `Y` through the continuous
functional calculus, these become `δ (1 - f_δ(Y)) ≤ Y` and `‖f_δ(Y) Y‖ ≤ δ`, and
`f_δ(Y) u → 0` as `δ → 0⁺` for every `u ⊥ ker Y`.

## Main results

* `smul_one_sub_cfc_cutoff_le` — `δ • (1 - f_δ(Y)) ≤ Y`.
* `norm_cfc_cutoff_mul_le` — `‖f_δ(Y) Y‖ ≤ δ`.
* `tendsto_cfc_cutoff_apply` — `f_δ(Y) u → 0` for `u` in the closure of the range of `Y`.
-/

open Filter Topology
open scoped ComplexOrder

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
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
