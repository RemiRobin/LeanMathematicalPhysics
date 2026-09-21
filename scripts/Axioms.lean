/-
The axiom check run by CI: the headline results of this library must depend on nothing
beyond `propext`, `Classical.choice` and `Quot.sound`.

    lake env lean scripts/Axioms.lean
-/
import MathematicalPhysics

#print axioms QuantumMarkovSemigroup.harris_exponential
#print axioms C0Semigroup.eq_of_integral_eq_on_core
#print axioms isCompletelyPositive_gkslSemigroup
