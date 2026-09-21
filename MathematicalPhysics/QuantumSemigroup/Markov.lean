/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.CompletelyPositive
import MathematicalPhysics.OperatorSemigroup.Bounded
import MathematicalPhysics.OperatorSemigroup.BoundedGenerator

/-!
# Quantum Markov semigroups

A **quantum Markov semigroup** (a *quantum dynamical semigroup*, in the Schrödinger picture)
is a `C₀`-semigroup `P t` on the trace-class operators `𝓢¹(H)` such that every `P t`,
`t ≥ 0`, is completely positive and trace preserving.  It is the general form of the
irreversible time evolution of an open quantum system: the Lindblad/GKSL equation
`ρ' = 𝓛 ρ` is the special case where the generator `𝓛` is of GKSL form.

## Design

`C0Semigroup ℂ (TraceClassOp H)` indexes its operators by all of `ℝ`, the values at negative
times fixed to the identity. The structural axioms are imposed only for
`0 ≤ t`, and every lemma below carries that hypothesis.

The `C0Semigroup` structure is inherited through `extends`, and a `FunLike` instance makes
`P t : TraceClassOp H →L[ℂ] TraceClassOp H` the notation for the operator at time `t`;
`QuantumMarkovSemigroup.coe_toC0Semigroup` transports the `C0Semigroup` API across it.

## Main results

* `QuantumMarkovSemigroup.norm_apply_of_nonneg` — `‖P t ρ‖₁ = ‖ρ‖₁` for `ρ ≥ 0`: the
  semigroup preserves the norm of positive elements. (The trace norm
  of a positive operator is its trace, and the trace is conserved.)
* `QuantumMarkovSemigroup.isDensityOperator_apply` — **a density operator evolves to a
  density operator.**  This is the physical content of the definition.
* `QuantumMarkovSemigroup.continuousOn_apply` — the orbit `t ↦ P t ρ` of a state is
  continuous on `[0, ∞)`, so the evolution really is a trajectory in the state space.
* `QuantumMarkovSemigroup.trivial` — a witness that the definition is not vacuous.
-/

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A **quantum Markov semigroup** on `H`: a `C₀`-semigroup of operators on the trace-class
operators `𝓢¹(H)`, each of which (at nonnegative time) is completely positive and trace
preserving. Positivity is retained as a redundant field for the existing API. -/
structure QuantumMarkovSemigroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends C0Semigroup ℂ (TraceClassOp H) where
  /-- Every operator of the semigroup maps positive operators to positive operators. -/
  isPositivityPreserving' : ∀ t : ℝ, 0 ≤ t → IsPositivityPreserving (toC0Semigroup t)
  /-- Every operator of the semigroup conserves the trace. -/
  isTracePreserving' : ∀ t : ℝ, 0 ≤ t → IsTracePreserving (toC0Semigroup t)
  /-- Positivity persists after adjoining any finite-dimensional ancilla. -/
  isCompletelyPositive' : ∀ t : ℝ, 0 ≤ t → IsCompletelyPositive (toC0Semigroup t)

namespace QuantumMarkovSemigroup

noncomputable instance :
    FunLike (QuantumMarkovSemigroup H) ℝ (TraceClassOp H →L[ℂ] TraceClassOp H) where
  coe P := ⇑P.toC0Semigroup
  coe_injective P Q h := by
    cases P
    cases Q
    simpa using DFunLike.coe_injective h

variable (P : QuantumMarkovSemigroup H)

@[simp] theorem coe_toC0Semigroup : ⇑P.toC0Semigroup = ⇑P := rfl

/-- **The trivial quantum Markov semigroup**, `P t = 1`: a closed system with zero
Hamiltonian, and a witness that the definition above is not vacuous. -/
noncomputable def trivial (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : QuantumMarkovSemigroup H where
  toC0Semigroup := C0Semigroup.ofBounded 0
  isPositivityPreserving' t ht := by
    simpa [C0Semigroup.ofBounded_apply _ ht] using IsPositivityPreserving.one (H := H)
  isTracePreserving' t ht := by
    simpa [C0Semigroup.ofBounded_apply _ ht] using IsTracePreserving.one (H := H)
  isCompletelyPositive' t ht := by
    simpa [C0Semigroup.ofBounded_apply _ ht] using isCompletelyPositive_one (H := H)

@[simp] theorem trivial_apply (t : ℝ) (T : TraceClassOp H) : trivial H t T = T := by
  change (C0Semigroup.ofBounded 0) t T = T
  simp [C0Semigroup.ofBounded_apply_max]

/-! ### The structural properties -/

theorem isPositivityPreserving {t : ℝ} (ht : 0 ≤ t) : IsPositivityPreserving (P t) :=
  P.isPositivityPreserving' t ht

theorem isTracePreserving {t : ℝ} (ht : 0 ≤ t) : IsTracePreserving (P t) :=
  P.isTracePreserving' t ht

theorem isCompletelyPositive {t : ℝ} (ht : 0 ≤ t) : IsCompletelyPositive (P t) :=
  P.isCompletelyPositive' t ht

/-! ### The semigroup law, transported across the `FunLike` coercion -/

@[simp] theorem apply_zero_eq_one : P 0 = 1 := P.toC0Semigroup.map_zero

@[simp] theorem apply_zero (T : TraceClassOp H) : P 0 T = T := P.toC0Semigroup.apply_zero T

theorem map_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : P (s + t) = (P s).comp (P t) :=
  P.toC0Semigroup.map_add hs ht

theorem apply_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (T : TraceClassOp H) :
    P (s + t) T = P s (P t T) :=
  P.toC0Semigroup.apply_add hs ht T

/-! ### Consistency: the two properties are closed under the semigroup law -/

/-- The semigroup law is consistent with the axioms: `P (s + t)`, being `P s ∘ P t`, is
positivity preserving because each factor is.  (A sanity check, and the shape of the
argument any construction of such a semigroup will need.) -/
theorem isPositivityPreserving_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IsPositivityPreserving (P (s + t)) := by
  rw [P.map_add hs ht]
  exact (P.isPositivityPreserving hs).comp (P.isPositivityPreserving ht)

/-- Trace preservation is likewise multiplicative along the semigroup law. -/
theorem isTracePreserving_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IsTracePreserving (P (s + t)) := by
  rw [P.map_add hs ht]
  exact (P.isTracePreserving hs).comp (P.isTracePreserving ht)

/-! ### Behaviour on the positive cone -/

/-- **The evolution preserves the norm of positive elements**: `‖P t ρ‖₁ = ‖ρ‖₁` for `ρ ≥ 0`.

For a positive operator the trace norm is the trace, which is conserved; and `P t ρ` is
again positive, so the same identification applies to it.  In particular `P t` is a
contraction for `‖·‖₁` when restricted to positive elements. -/
theorem norm_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) :
    ‖P t T‖ = ‖T‖ :=
  (P.isPositivityPreserving ht).norm_apply_of_nonneg (P.isTracePreserving ht) hT

theorem norm_apply_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) :
    ‖P t T‖ ≤ ‖T‖ :=
  (P.norm_apply_of_nonneg ht hT).le

/-- The positive cone is invariant. -/
theorem nonneg_apply {t : ℝ} (ht : 0 ≤ t) {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) :
    0 ≤ (P t T).toCLM :=
  P.isPositivityPreserving ht T hT

/-- The trace is a conserved quantity of the evolution. -/
theorem trace_apply {t : ℝ} (ht : 0 ≤ t) (T : TraceClassOp H) :
    trace (P t T).toCLM = trace T.toCLM :=
  P.isTracePreserving ht T

/-! ### States evolve to states -/

/-- **A density operator evolves to a density operator.**

This is the physical content of the whole definition, and — by design — a one-line
corollary of `IsPositivityPreserving.isDensityOperator_apply`: positivity gives
`P t ρ ≥ 0`, trace conservation gives it unit trace, and those two together *are*
`IsDensityOperator`. -/
theorem isDensityOperator_apply {t : ℝ} (ht : 0 ≤ t) {ρ : TraceClassOp H}
    (hρ : IsDensityOperator ρ.toCLM) : IsDensityOperator (P t ρ).toCLM :=
  (P.isPositivityPreserving ht).isDensityOperator_apply (P.isTracePreserving ht) hρ

/-- The orbit of a state is a genuine trajectory: `t ↦ P t ρ` is continuous on `[0, ∞)`,
and stays in the state space by `isDensityOperator_apply`. -/
theorem continuousOn_apply (T : TraceClassOp H) :
    ContinuousOn (fun t : ℝ => P t T) (Set.Ici 0) :=
  P.toC0Semigroup.continuousOn_apply T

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

/-- The semigroup law in applied form: `S_{τ+r} ρ = S_r (S_τ ρ)`. -/
theorem apply_add_apply (S : QuantumMarkovSemigroup H) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r)
    (ρ : TraceClassOp H) : S (τ + r) ρ = S r (S τ ρ) := by
  have h : S.toC0Semigroup (r + τ) = (S.toC0Semigroup r).comp (S.toC0Semigroup τ) :=
    S.toC0Semigroup.map_add hr hτ
  have h2 := congrArg (fun A : TraceClassOp H →L[ℂ] TraceClassOp H => A ρ) h
  simpa [add_comm] using h2

end QuantumMarkovSemigroup

/-! ### Quantum Markov semigroups -/

namespace QuantumMarkovSemigroup

/-- **A quantum Markov semigroup that is a strong limit of completely positive maps is
completely positive.**

Every construction of a quantum Markov semigroup in this repository — Trotter products, Fock
truncation and Trotter–Kato — produces `P t` as such a limit, and this is the form in which
complete positivity is transported to it. -/
theorem isCompletelyPositive_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    (P : QuantumMarkovSemigroup H) {t : ℝ}
    {Φ : α → TraceClassOp H →L[ℂ] TraceClassOp H}
    (hconv : ∀ T, Tendsto (fun m => Φ m T) l (𝓝 (P t T)))
    (hcp : ∀ᶠ m in l, IsCompletelyPositive (Φ m)) : IsCompletelyPositive (P t) :=
  IsCompletelyPositive.of_tendsto hconv hcp

end QuantumMarkovSemigroup
