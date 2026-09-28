/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.DiagonalOperator
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Compact diagonal operators

A diagonal contraction whose coefficients tend to zero outside finite sets is compact.
The proof approximates it in operator norm by finite-rank diagonal truncations.
-/

open Filter Topology

namespace DiagonalOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private theorem compact_of_finite_detector {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (T : H →L[ℂ] H) (f : H →ₗ[ℂ] Z)
    (h : ∀ x, f (T x) = 0 → T x = 0) : IsCompactOperator T := by
  let S := LinearMap.range T.toLinearMap
  have hinj : Function.Injective (f.comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (h x hx)
  have : FiniteDimensional ℂ S := FiniteDimensional.of_injective _ hinj
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  have hid : IsCompactOperator (id : S → S) := isCompactOperator_id
  have hc : IsCompactOperator (T.codRestrict S fun x ↦ ⟨x, rfl⟩) :=
    hid.comp_clm (T.codRestrict S fun x ↦ ⟨x, rfl⟩)
  exact hc.clm_comp S.subtypeL

omit [CompleteSpace H] in
/-- A finite-support diagonal operator has finite-dimensional range and is compact. -/
theorem isCompactOperator_diagCLM_of_support_finite
    (b : HilbertBasis ι ℂ H) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (s : Finset ι) (hs : ∀ i, i ∉ s → w i = 0) : IsCompactOperator (diagCLM b w hw) := by
  classical
  let f : H →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun x i ↦ b.repr x i
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp }
  apply compact_of_finite_detector (diagCLM b w hw) f
  intro x hx
  apply eq_of_repr_eq b
  intro i
  by_cases hi : i ∈ s
  · simpa [f] using congrFun hx ⟨i, hi⟩
  · simp [repr_diagCLM, hs i hi]

omit [CompleteSpace H] in
/-- Uniform coefficient error bounds operator-norm error. -/
theorem norm_diagCLM_sub_le (b : HilbertBasis ι ℂ H) (w v : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, ‖w i - v i‖ ≤ ε) :
    ‖diagCLM b w hw - diagCLM b v hv‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  have hmono := lp.norm_mono (p := 2) (by norm_num)
    (x := b.repr ((diagCLM b w hw - diagCLM b v hv) x))
    (y := (ε : ℂ) • b.repr x) fun i ↦ by
      simp only [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
        repr_diagCLM, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  rw [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε] at hmono
  exact hmono

/-- A diagonal contraction is compact when its coefficients vanish at infinity.
The index set need not be countable. -/
theorem isCompactOperator_diagCLM_of_tendsto_zero
    (b : HilbertBasis ι ℂ H) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hzero : Tendsto w cofinite (𝓝 0)) : IsCompactOperator (diagCLM b w hw) := by
  classical
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hev : ∀ᶠ i in cofinite, ‖w i‖ < ε / 2 := by
    have hz : Tendsto (fun i ↦ ‖w i‖) cofinite (𝓝 (0 : ℝ)) := by
      simpa using hzero.norm
    exact hz.eventually (gt_mem_nhds (half_pos hε))
  have hfin : {i | ¬ ‖w i‖ < ε / 2}.Finite := by
    simpa only [Filter.eventually_cofinite] using hev
  let s := hfin.toFinset
  let v : ι → ℂ := fun i ↦ if i ∈ s then w i else 0
  have hv : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    simp only [v]
    split_ifs <;> simp_all
  refine ⟨diagCLM b v hv, isCompactOperator_diagCLM_of_support_finite b v hv s
    (by intro i hi; simp [v, hi]), ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_diagCLM_sub_le b w v hw hv (le_of_lt (half_pos hε)) ?_)
    (half_lt_self hε)
  intro i
  by_cases hi : i ∈ s
  · simp [v, hi, le_of_lt (half_pos hε)]
  · have hwi : ‖w i‖ < ε / 2 := by
      simpa [s] using hi
    simpa [v, hi] using hwi.le

end DiagonalOperator
