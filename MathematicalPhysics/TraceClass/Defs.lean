/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.HilbertSchmidt
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The trace of a positive operator, and the trace norm

For a **positive** operator `T` the sum `∑ᵢ ⟪eᵢ, T eᵢ⟫` makes sense in `ℝ≥0∞` with no
convergence hypothesis, and writing `T = (√T)²` turns it into the Hilbert–Schmidt sum of the
self-adjoint operator `√T`.  So `hsSum_eq_hsSum` gives basis independence immediately, and
`posTrace` below is a total, well-defined function `(H →L[ℂ] H) → ℝ≥0∞`.

The **trace norm** is then simply `‖T‖₁ = posTrace |T|`, and `T` is trace class when that is
finite.

## Why start with the positive trace

The trace of a general trace-class operator requires more: to know that `∑ᵢ ⟪eᵢ, T eᵢ⟫`
converges absolutely one factors `T = U|T|` through a partial isometry, and **Mathlib has no
polar decomposition for bounded operators**.  The positive case avoids that entirely.

This is not a detour.  Assumption 2 of Gondolf–Möbus–Rouzé — the moment bound
`tr[𝓛(x)(N+1)^{k/2}] ≤ ω tr[x(N+1)^{k/2}]` — is stated *only for positive semi-definite* `x`,
and density operators are positive by definition.  So the positive trace is exactly what the
bosonic generation theorem needs.

## Main results

* `posTrace_eq_tsum_re_inner` — `posTrace T = ∑ᵢ ⟪eᵢ, T eᵢ⟫`, in any basis.
* `posTrace_add` — the trace is **additive** on positive operators.
* `posTrace_mono` — and monotone for the operator order.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

/-! ### Square roots -/

lemma isSelfAdjoint_cfcSqrt (T : H →L[ℂ] H) : IsSelfAdjoint (CFC.sqrt T) :=
  IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)

/-- For a positive `T`, the quadratic form of `T` is the squared norm of `√T`. -/
lemma re_inner_eq_norm_sq_sqrt {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    RCLike.re (inner ℂ x (T x)) = ‖CFC.sqrt T x‖ ^ 2 := by
  have h : inner ℂ x (T x) = inner ℂ (CFC.sqrt T x) (CFC.sqrt T x) := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self T hT]
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T)
      (CFC.sqrt T x) x, (isSelfAdjoint_cfcSqrt T).adjoint_eq]
  rw [h, inner_self_eq_norm_sq]

/-- The quadratic form of a positive operator is nonnegative. -/
lemma re_inner_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ RCLike.re (inner ℂ x (T x)) := by
  rw [re_inner_eq_norm_sq_sqrt hT]
  positivity

open scoped ComplexOrder in
omit [CompleteSpace H] in
/-- A bounded operator whose quadratic form is a non-negative **complex** number everywhere is
positive.  Over `ℂ` the symmetry is free: `⟪v, T v⟫ ≥ 0` forces it to be real. -/
theorem nonneg_of_forall_inner_nonneg {T : H →L[ℂ] H}
    (h : ∀ v : H, (0 : ℂ) ≤ inner ℂ v (T v)) : 0 ≤ T := by
  have hz : ∀ v : H, inner ℂ (T v) v = inner ℂ v (T v) := fun v => by
    rw [← inner_conj_symm (T v) v]
    exact Complex.conj_eq_iff_im.2 (by simpa using (RCLike.nonneg_iff.1 (h v)).2)
  refine (ContinuousLinearMap.nonneg_iff_isPositive _).2
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).1 ((LinearMap.isPositive_iff _).2 ?_))
  refine ⟨?_, fun v => ?_⟩
  · rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    simp only [ContinuousLinearMap.coe_coe]
    rw [hz v]
    exact Complex.conj_eq_iff_im.2 (by simpa using (RCLike.nonneg_iff.1 (h v)).2)
  · simp only [ContinuousLinearMap.coe_coe]
    rw [hz v]
    exact h v

/-! ### The trace of a positive operator -/

/-- The trace of `T` relative to a Hilbert basis, valued in `ℝ≥0∞`.  Meaningful for `0 ≤ T`;
see `posTrace_eq_tsum_re_inner`. -/
noncomputable def posTraceSum (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) : ℝ≥0∞ :=
  hsSum (CFC.sqrt T) b

/-- **The trace of a positive operator does not depend on the basis.** -/
theorem posTraceSum_eq_posTraceSum (T : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    posTraceSum T b = posTraceSum T c :=
  hsSum_eq_hsSum (isSelfAdjoint_cfcSqrt T) b c

/-- The **trace of a positive operator**, `tr T ∈ ℝ≥0∞`. -/
noncomputable def posTrace (T : H →L[ℂ] H) : ℝ≥0∞ :=
  posTraceSum T (exists_hilbertBasis ℂ H).choose_spec.choose

theorem posTrace_eq (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    posTrace T = posTraceSum T b :=
  posTraceSum_eq_posTraceSum _ _ _

/-- `tr T = ∑ᵢ ⟪eᵢ, T eᵢ⟫`, computed in any Hilbert basis. -/
theorem posTrace_eq_tsum_re_inner {T : H →L[ℂ] H} (hT : 0 ≤ T) (b : HilbertBasis ι ℂ H) :
    posTrace T = ∑' i, ENNReal.ofReal (RCLike.re (inner ℂ (b i) (T (b i)))) := by
  rw [posTrace_eq T b, posTraceSum, hsSum]
  refine tsum_congr fun i => ?_
  rw [re_inner_eq_norm_sq_sqrt hT, ENNReal.ofReal_pow (norm_nonneg _)]
  simp [enorm_eq_nnnorm]

@[simp] theorem posTrace_zero : posTrace (0 : H →L[ℂ] H) = 0 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [posTrace_eq _ b, posTraceSum, hsSum]
  simp

/-- **The trace is additive on positive operators.** -/
theorem posTrace_add {S T : H →L[ℂ] H} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    posTrace (S + T) = posTrace S + posTrace T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [posTrace_eq_tsum_re_inner (add_nonneg hS hT) b, posTrace_eq_tsum_re_inner hS b,
    posTrace_eq_tsum_re_inner hT b, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.ofReal_add (re_inner_nonneg_of_nonneg hS _) (re_inner_nonneg_of_nonneg hT _)]
  congr 1
  simp [inner_add_right]

/-- **The trace is monotone.**  If `S ≤ T` (with `S` positive) then `tr S ≤ tr T`. -/
theorem posTrace_mono {S T : H →L[ℂ] H} (hS : 0 ≤ S) (hST : S ≤ T) :
    posTrace S ≤ posTrace T := by
  have hdiff : 0 ≤ T - S := sub_nonneg.mpr hST
  have : posTrace T = posTrace (T - S) + posTrace S := by
    rw [← posTrace_add hdiff hS, sub_add_cancel]
  rw [this]
  exact le_add_self

/-! ### The trace norm and trace-class operators -/

/-- The **trace norm** `‖T‖₁ = tr |T| ∈ ℝ≥0∞`, where `|T| = √(T⋆T)`. -/
noncomputable def traceNorm (T : H →L[ℂ] H) : ℝ≥0∞ := posTrace (CFC.abs T)

theorem traceNorm_eq_tsum_re_inner (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    traceNorm T = ∑' i, ENNReal.ofReal (RCLike.re (inner ℂ (b i) (CFC.abs T (b i)))) :=
  posTrace_eq_tsum_re_inner (CFC.abs_nonneg T) b

/-- `T` is **trace class** if its trace norm is finite. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop := traceNorm T ≠ ⊤

/-- Trace-class-ness may be tested in **any** Hilbert basis. -/
theorem isTraceClass_iff (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    IsTraceClass T ↔ posTraceSum (CFC.abs T) b ≠ ⊤ := by
  rw [IsTraceClass, traceNorm, posTrace_eq _ b]

@[simp] theorem isTraceClass_zero : IsTraceClass (0 : H →L[ℂ] H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [isTraceClass_iff _ b, posTraceSum, hsSum]
  simp

/-- A **density operator**: a positive operator of unit trace.  This is the state space of the
Lindblad master equation. -/
structure IsDensityOperator (ρ : H →L[ℂ] H) : Prop where
  nonneg : 0 ≤ ρ
  trace_eq_one : posTrace ρ = 1

theorem IsDensityOperator.isTraceClass {ρ : H →L[ℂ] H} (h : IsDensityOperator ρ) :
    IsTraceClass ρ := by
  have habs : CFC.abs ρ = ρ := CFC.abs_of_nonneg ρ h.nonneg
  rw [IsTraceClass, traceNorm, habs, h.trace_eq_one]
  exact ENNReal.one_ne_top
