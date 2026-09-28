/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.CompactResolvent
import MathematicalPhysics.Analysis.CompactResolventPerturbation

/-!
# The unbounded operator associated with a perturbed compact inverse

The inverse construction represents the actual sum `A + V` on the unchanged domain of `A`.
Together with compactness of the perturbed inverse, this supplies a domain-aware bounded
perturbation result without postulating any eigenvalue bounds.
-/

namespace CompactResolventPerturbation

open CompactResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Bounded perturbation preserves the unbounded inverse's domain. -/
theorem domain_inversePMap_perturbedInverse (R V : H →L[ℂ] H)
    (h : IsUnit (1 + V * R)) :
    (inversePMap (perturbedInverse R V)).domain = (inversePMap R).domain := by
  simp only [domain_inversePMap, range_perturbedInverse R V h]

/-- The new unbounded inverse is `A + V`, with the original domain and action. -/
theorem inversePMap_perturbedInverse_apply (R V : H →L[ℂ] H)
    (h : IsUnit (1 + V * R)) (hinj : Function.Injective R)
    (x : (inversePMap R).domain) :
    inversePMap (perturbedInverse R V)
        ⟨x, by rw [domain_inversePMap_perturbedInverse R V h]; exact x.property⟩ =
      inversePMap R x + V x := by
  apply perturbedInverse_injective R V h hinj
  rw [apply_inversePMap (perturbedInverse_injective R V h hinj)]
  have heq := perturbedInverse_apply_equation R V h (inversePMap R x)
  rw [apply_inversePMap hinj] at heq
  exact heq.symm

/-- A self-adjoint bounded perturbation with invertible `1 + V R` gives a self-adjoint
operator on the same domain, whose inverse is compact whenever `R` is compact. -/
theorem selfAdjoint_compactInverse_perturbation (R V : H →L[ℂ] H)
    (h : IsUnit (1 + V * R)) (hinj : Function.Injective R)
    (hR : IsSelfAdjoint R) (hV : IsSelfAdjoint V) (hc : IsCompactOperator R) :
    IsSelfAdjoint (inversePMap (perturbedInverse R V)) ∧
      IsCompactOperator (perturbedInverse R V) ∧
      (inversePMap (perturbedInverse R V)).domain = (inversePMap R).domain := by
  exact ⟨CompactResolvent.isSelfAdjoint (isSelfAdjoint_perturbedInverse R V h hR hV)
      (perturbedInverse_injective R V h hinj),
    isCompactOperator_perturbedInverse R V hc, domain_inversePMap_perturbedInverse R V h⟩

end CompactResolventPerturbation
