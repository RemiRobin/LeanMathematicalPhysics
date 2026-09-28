/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
module

public import MathematicalPhysics.Analysis.CompactResolvent

/-!
# The spectrum of an unbounded inverse

This file defines a resolvent point for a `LinearPMap` by exhibiting a bounded two-sided inverse
of `z - A`.  For the unbounded inverse of an injective compact operator, the Fredholm alternative
then identifies failure of the resolvent with reciprocal eigenvalues of the compact operator.
-/

@[expose] public section

noncomputable section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `z` is a bounded resolvent point of a partial linear operator `A` if `z - A` has a bounded
two-sided inverse.  The first identity includes the assertion that the inverse lands in `A.domain`.
-/
structure BoundedResolventAt (A : H →ₗ.[ℂ] H) (z : ℂ) where
  /-- The bounded inverse of `z - A`. -/
  resolvent : H →L[ℂ] H
  /-- The resolvent lands in the operator domain. -/
  resolvent_mem : ∀ y, resolvent y ∈ A.domain
  /-- Applying `z - A` after the resolvent is the identity. -/
  apply_resolvent : ∀ y, z • resolvent y - A ⟨resolvent y, resolvent_mem y⟩ = y
  /-- Applying the resolvent after `z - A` is the identity on the operator domain. -/
  resolvent_apply : ∀ x : A.domain, resolvent (z • (x : H) - A x) = x

/-- A partial linear operator has a bounded resolvent at `z` when the corresponding resolvent
data is inhabited. -/
def HasBoundedResolventAt (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop :=
  Nonempty (BoundedResolventAt A z)

end LinearPMap

namespace CompactResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def resolventOfIsUnit (R : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  -(R * Ring.inverse (1 - z • R))

omit [CompleteSpace H] in
private theorem resolventOfIsUnit_mem (R : H →L[ℂ] H) (z : ℂ) (y : H) :
    resolventOfIsUnit R z y ∈ (inversePMap R).domain := by
  rw [domain_inversePMap]
  exact ⟨-(Ring.inverse (1 - z • R) y), by simp [resolventOfIsUnit]⟩

omit [CompleteSpace H] in
private theorem resolventOfIsUnit_left {R : H →L[ℂ] H} {z : ℂ}
    (hinj : Function.Injective R) (hunit : IsUnit (1 - z • R)) (y : H) :
    z • resolventOfIsUnit R z y -
        inversePMap R ⟨resolventOfIsUnit R z y, resolventOfIsUnit_mem R z y⟩ = y := by
  let U : H →L[ℂ] H := Ring.inverse (1 - z • R)
  have hRU : resolventOfIsUnit R z y = R (-U y) := by
    simp [resolventOfIsUnit, U]
  have hA : inversePMap R
      ⟨resolventOfIsUnit R z y, resolventOfIsUnit_mem R z y⟩ = -U y := by
    apply hinj
    rw [apply_inversePMap hinj]
    exact hRU
  rw [hA, hRU]
  have hmul := congrArg (fun T : H →L[ℂ] H ↦ T y)
    (Ring.mul_inverse_cancel (1 - z • R) hunit)
  change z • R (-U y) - -U y = y
  simpa [U, sub_eq_add_neg, add_comm] using hmul

omit [CompleteSpace H] in
private theorem resolventOfIsUnit_right {R : H →L[ℂ] H} {z : ℂ}
    (hinj : Function.Injective R) (hunit : IsUnit (1 - z • R))
    (x : (inversePMap R).domain) :
    resolventOfIsUnit R z (z • (x : H) - inversePMap R x) = x := by
  let u : H := inversePMap R x
  have hx : (x : H) = R u := (apply_inversePMap hinj x).symm
  have hmul := congrArg (fun T : H →L[ℂ] H ↦ T u)
    (Ring.inverse_mul_cancel (1 - z • R) hunit)
  change resolventOfIsUnit R z (z • (x : H) - u) = (x : H)
  rw [hx]
  simpa [resolventOfIsUnit, map_sub, map_smul, sub_eq_add_neg, add_comm] using congrArg R hmul

omit [CompleteSpace H] in
/-- Invertibility of `1 - zR` supplies the bounded resolvent of the unbounded inverse of `R`. -/
theorem hasBoundedResolventAt_of_isUnit {R : H →L[ℂ] H} (hinj : Function.Injective R)
    {z : ℂ} (hunit : IsUnit (1 - z • R)) :
    (inversePMap R).HasBoundedResolventAt z := by
  exact ⟨⟨resolventOfIsUnit R z, resolventOfIsUnit_mem R z,
    resolventOfIsUnit_left hinj hunit, resolventOfIsUnit_right hinj hunit⟩⟩

omit [CompleteSpace H] in
/-- Zero is a resolvent point of `R⁻¹`; its bounded resolvent is `-R`. -/
theorem hasBoundedResolventAt_zero {R : H →L[ℂ] H} (hinj : Function.Injective R) :
    (inversePMap R).HasBoundedResolventAt 0 := by
  apply hasBoundedResolventAt_of_isUnit hinj
  simpa only [zero_smul, sub_zero] using (isUnit_one : IsUnit (1 : H →L[ℂ] H))

omit [CompleteSpace H] in
private theorem not_hasBoundedResolventAt_of_hasEigenvalue {R : H →L[ℂ] H}
    (hinj : Function.Injective R) {z : ℂ} (hz : z ≠ 0)
    (heig : Module.End.HasEigenvalue (R.toLinearMap : Module.End ℂ H) z⁻¹) :
    ¬ (inversePMap R).HasBoundedResolventAt z := by
  intro hres
  obtain ⟨hres⟩ := hres
  let S := hres.resolvent
  obtain ⟨v, hv, hv0⟩ := heig.exists_hasEigenvector
  have hev : R v = z⁻¹ • v := by
    simpa [Module.End.mem_genEigenspace_one] using hv
  have hvrep : v = R (z • v) := by
    rw [map_smul, hev, smul_smul]
    simp [hz]
  have hvdom : v ∈ (inversePMap R).domain := by
    rw [hvrep]
    exact mem_domain_inversePMap_apply R (z • v)
  have hAv : inversePMap R ⟨v, hvdom⟩ = z • v := by
    apply hinj
    rw [apply_inversePMap hinj, map_smul, hev, smul_smul]
    simp [hz]
  have := hres.resolvent_apply ⟨v, hvdom⟩
  simp [hAv] at this
  exact hv0 this.symm

private theorem isUnit_one_sub_smul_of_not_hasEigenvalue {R : H →L[ℂ] H}
    (hcompact : IsCompactOperator R) {z : ℂ} (hz : z ≠ 0)
    (heig : ¬ Module.End.HasEigenvalue (R.toLinearMap : Module.End ℂ H) z⁻¹) :
    IsUnit (1 - z • R) := by
  have hres : z⁻¹ ∈ resolventSet ℂ R :=
    (hcompact.hasEigenvalue_or_mem_resolventSet (inv_ne_zero hz)).resolve_left heig
  rw [spectrum.mem_resolventSet_iff] at hres
  have hzunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) z) := (isUnit_iff_ne_zero.mpr hz).map _
  have hprod := hzunit.mul hres
  have heq : algebraMap ℂ (H →L[ℂ] H) z *
      (algebraMap ℂ (H →L[ℂ] H) z⁻¹ - R) = 1 - z • R := by
    ext x
    simp [smul_sub, smul_smul, hz]
  rwa [heq] at hprod

/-- The compact Fredholm alternative for the unbounded inverse: away from zero, failure of the
bounded resolvent is equivalent to a reciprocal eigenvalue of `R`. -/
theorem not_hasBoundedResolventAt_iff_hasEigenvalue {R : H →L[ℂ] H}
    (hcompact : IsCompactOperator R) (hinj : Function.Injective R) {z : ℂ} (hz : z ≠ 0) :
    ¬ (inversePMap R).HasBoundedResolventAt z ↔
      Module.End.HasEigenvalue (R.toLinearMap : Module.End ℂ H) z⁻¹ := by
  constructor
  · intro hres
    by_contra heig
    exact hres (hasBoundedResolventAt_of_isUnit hinj
      (isUnit_one_sub_smul_of_not_hasEigenvalue hcompact hz heig))
  · exact not_hasBoundedResolventAt_of_hasEigenvalue hinj hz

end CompactResolvent
