/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Banach

/-!
# Sandwiching a trace-class operator: `x ↦ V x R`

The trace-class operators are a two-sided ideal in `H →L[ℂ] H`, with

`‖V x R‖₁ ≤ ‖V‖ ‖x‖₁ ‖R‖`.

So for fixed bounded `V` and `R` the map `x ↦ V x R` is a bounded operator on `𝓢¹(H)`.  This
one construction turns out to be the workhorse of everything built on the trace class:

* every term of a GKSL generator with bounded coefficients is a sandwich, which is why that
  generator is bounded on `𝓢¹(H)` and generates a semigroup with no analytic work at all;
* the inverse bosonic Sobolev weight `x ↦ (1+N)^{-k/4} x (1+N)^{-k/4}` is a sandwich, and so
  is the Fock truncation `x ↦ Q_M x Q_M` used to prove the Sobolev embedding compact.

Isolating it here keeps those two developments from each defining their own copy.

## Main definitions

* `TraceClassOp.sandwichₗ V R` — `x ↦ V x R` as a linear map.
* `TraceClassOp.sandwich V R` — the same, as a bounded operator of norm at most `‖V‖ ‖R‖`.

## Main results

* `TraceClassOp.norm_sandwich_le` — `‖sandwich V R‖ ≤ ‖V‖ ‖R‖`, in the operator norm.
* `TraceClassOp.sandwich_one` and `TraceClassOp.sandwich_comp` — sandwiching is a
  (contravariant in the right slot) monoid action: `sandwich 1 1 = id` and
  `sandwich V R ∘ sandwich V' R' = sandwich (V V') (R' R)`.
* `TraceClassOp.trace_sandwich` — `tr (V x R) = tr (R V x)`, cyclicity in the form that makes
  `tr (𝓛 x) = 0` fall out.
-/

open scoped NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceClassOp

/-- `toCLM` commutes with finite sums, being additive. -/
theorem toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → TraceClassOp H) :
    (∑ i ∈ s, f i).toCLM = ∑ i ∈ s, (f i).toCLM := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toCLM_add, ih]

/-- `‖V x R‖₁ ≤ ‖V‖ ‖R‖ ‖x‖₁`, the two-sided ideal bound, in `ℝ≥0∞`. -/
theorem traceNorm_sandwich_le (V R x : H →L[ℂ] H) :
    traceNorm (V * x * R) ≤ (‖V‖₊ : ℝ≥0∞) * (‖R‖₊ : ℝ≥0∞) * traceNorm x := by
  calc traceNorm (V * x * R) ≤ traceNorm (V * x) * (‖R‖₊ : ℝ≥0∞) := traceNorm_mul_right_le _ _
    _ ≤ ((‖V‖₊ : ℝ≥0∞) * traceNorm x) * (‖R‖₊ : ℝ≥0∞) := by gcongr; exact traceNorm_mul_le V x
    _ = (‖V‖₊ : ℝ≥0∞) * (‖R‖₊ : ℝ≥0∞) * traceNorm x := by ring

/-- The **sandwich map** `x ↦ V x R` on `𝓢¹(H)`, as a linear map.  It is well defined by the
ideal property `IsTraceClass.mul_left`/`mul_right`. -/
noncomputable def sandwichₗ (V R : H →L[ℂ] H) : TraceClassOp H →ₗ[ℂ] TraceClassOp H where
  toFun x := mk (V * x.toCLM * R) ((x.isTraceClass.mul_left V).mul_right R)
  map_add' x y := toCLM_injective <| by simp [mul_add, add_mul]
  map_smul' c x := toCLM_injective <| by simp

@[simp] theorem toCLM_sandwichₗ (V R : H →L[ℂ] H) (x : TraceClassOp H) :
    (sandwichₗ V R x).toCLM = V * x.toCLM * R := rfl

/-- **`‖V x R‖₁ ≤ ‖V‖ ‖R‖ ‖x‖₁`**, the two-sided ideal property in the bundled setting. -/
theorem norm_sandwichₗ_le (V R : H →L[ℂ] H) (x : TraceClassOp H) :
    ‖sandwichₗ V R x‖ ≤ ‖V‖ * ‖R‖ * ‖x‖ := by
  change (traceNorm (V * x.toCLM * R)).toReal ≤ ‖V‖ * ‖R‖ * (traceNorm x.toCLM).toReal
  have hfin : (‖V‖₊ : ℝ≥0∞) * (‖R‖₊ : ℝ≥0∞) * traceNorm x.toCLM ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) x.isTraceClass
  have h := ENNReal.toReal_mono hfin (traceNorm_sandwich_le V R x.toCLM)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    coe_nnnorm, coe_nnnorm] at h

/-- The **sandwich operator** `x ↦ V x R` on `𝓢¹(H)`, bounded with `‖V x R‖₁ ≤ ‖V‖ ‖R‖ ‖x‖₁`. -/
noncomputable def sandwich (V R : H →L[ℂ] H) : TraceClassOp H →L[ℂ] TraceClassOp H :=
  LinearMap.mkContinuous (sandwichₗ V R) (‖V‖ * ‖R‖) (norm_sandwichₗ_le V R)

@[simp] theorem toCLM_sandwich (V R : H →L[ℂ] H) (x : TraceClassOp H) :
    (sandwich V R x).toCLM = V * x.toCLM * R := rfl

/-- `‖x ↦ V x R‖ ≤ ‖V‖ ‖R‖`, in the operator norm of `𝓢¹(H) →L[ℂ] 𝓢¹(H)`. -/
theorem norm_sandwich_le (V R : H →L[ℂ] H) : ‖sandwich (H := H) V R‖ ≤ ‖V‖ * ‖R‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The same bound, applied to a point. -/
theorem norm_sandwich_apply_le (V R : H →L[ℂ] H) (x : TraceClassOp H) :
    ‖sandwich V R x‖ ≤ ‖V‖ * ‖R‖ * ‖x‖ := norm_sandwichₗ_le V R x

@[simp] theorem sandwich_one : sandwich (H := H) 1 1 = ContinuousLinearMap.id ℂ (TraceClassOp H) :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp

/-- Sandwiching twice is sandwiching once: `V (V' x R') R = (V V') x (R' R)`. -/
theorem sandwich_comp (V R V' R' : H →L[ℂ] H) :
    sandwich V R ∘L sandwich V' R' = sandwich (H := H) (V * V') (R' * R) :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toCLM_sandwich]
    noncomm_ring

/-- **`tr (V x R) = tr (R V x)`.**  Cyclicity applied to the trace-class operator `V x` and the
bounded operator `R`; this single identity is what makes `tr (𝓛 x) = 0` work. -/
theorem trace_sandwich (V R : H →L[ℂ] H) (x : TraceClassOp H) :
    trace ((sandwich V R x).toCLM) = trace (R * V * x.toCLM) := by
  rw [toCLM_sandwich, mul_assoc R V x.toCLM]
  exact trace_mul_comm (x.isTraceClass.mul_left V) R

end TraceClassOp
