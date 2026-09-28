/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing

/-!
# Bounded perturbations of a compact inverse

If `R` is the inverse of an unbounded operator `A`, then the inverse of `A + V` is
`R * (1 + V * R)⁻¹`. The theorems here establish this formula through its actual
left and right inverse equations on the range of `R`. They also establish compactness,
injectivity, preservation of the range, and self-adjointness of the new bounded inverse.

The norm condition `‖V‖ * ‖R‖ < 1` is sufficient for the required bounded invertibility.
No spectrum or eigenvalue estimate is assumed.
-/

namespace CompactResolventPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The candidate inverse of `R⁻¹ + V`. -/
noncomputable def perturbedInverse (R V : H →L[ℂ] H) : H →L[ℂ] H :=
  R * Ring.inverse (1 + V * R)

theorem isUnit_one_add_mul_of_norm_lt (R V : H →L[ℂ] H)
    (h : ‖V‖ * ‖R‖ < 1) : IsUnit (1 + V * R) := by
  have hsmall : ‖-(V * R)‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans_lt h
  simpa using isUnit_one_sub_of_norm_lt_one hsmall

omit [CompleteSpace H] in
theorem perturbedInverse_mul (R V : H →L[ℂ] H) (h : IsUnit (1 + V * R)) :
    perturbedInverse R V * (1 + V * R) = R := by
  rw [perturbedInverse, mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]

omit [CompleteSpace H] in
theorem mul_perturbedInverse (R V : H →L[ℂ] H) (h : IsUnit (1 + V * R)) :
    (1 + R * V) * perturbedInverse R V = R := by
  have heq : (1 + R * V) * R = R * (1 + V * R) := by noncomm_ring
  rw [perturbedInverse, ← mul_assoc, heq, mul_assoc,
    Ring.mul_inverse_cancel _ h, mul_one]

omit [CompleteSpace H] in
/-- On the old operator domain `range R`, the inverse solves the perturbed equation. -/
theorem perturbedInverse_apply_equation (R V : H →L[ℂ] H)
    (h : IsUnit (1 + V * R)) (x : H) :
    perturbedInverse R V (x + V (R x)) = R x := by
  exact congrArg (fun T : H →L[ℂ] H ↦ T x) (perturbedInverse_mul R V h)

omit [CompleteSpace H] in
/-- The new inverse takes every vector into the old operator domain. -/
theorem perturbedInverse_mem_range (R V : H →L[ℂ] H) (x : H) :
    perturbedInverse R V x ∈ LinearMap.range R.toLinearMap :=
  ⟨Ring.inverse (1 + V * R) x, rfl⟩

omit [CompleteSpace H] in
/-- A bounded perturbation does not change the domain represented by the inverse range. -/
theorem range_perturbedInverse (R V : H →L[ℂ] H) (h : IsUnit (1 + V * R)) :
    LinearMap.range (perturbedInverse R V).toLinearMap = LinearMap.range R.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact perturbedInverse_mem_range R V x
  · rintro _ ⟨x, rfl⟩
    exact ⟨x + V (R x), perturbedInverse_apply_equation R V h x⟩

theorem perturbedInverse_injective (R V : H →L[ℂ] H)
    (h : IsUnit (1 + V * R)) (hR : Function.Injective R) :
    Function.Injective (perturbedInverse R V) := by
  have hInv : Function.Injective (Ring.inverse (1 + V * R) : H →L[ℂ] H) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp h.ringInverse).1
  exact hR.comp hInv

omit [CompleteSpace H] in
theorem isCompactOperator_perturbedInverse (R V : H →L[ℂ] H)
    (hR : IsCompactOperator R) : IsCompactOperator (perturbedInverse R V) :=
  hR.comp_clm (Ring.inverse (1 + V * R))

/-- The inverse remains self-adjoint for a self-adjoint bounded perturbation. -/
theorem isSelfAdjoint_perturbedInverse (R V : H →L[ℂ] H)
    (h : IsUnit (1 + V * R)) (hR : IsSelfAdjoint R) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (perturbedInverse R V) := by
  have hstar := congrArg star (mul_perturbedInverse R V h)
  simp only [star_mul, star_add, star_one, hR.star_eq, hV.star_eq] at hstar
  have hright := perturbedInverse_mul R V h
  have heq : star (perturbedInverse R V) * (1 + V * R) =
      perturbedInverse R V * (1 + V * R) := hstar.trans hright.symm
  have heq' := congrArg (fun T : H →L[ℂ] H ↦ T * Ring.inverse (1 + V * R)) heq
  rw [isSelfAdjoint_iff]
  simpa only [mul_assoc, Ring.mul_inverse_cancel _ h, mul_one] using heq'

end CompactResolventPerturbation
