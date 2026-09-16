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
* `TraceClassOp.sandwich_mkRankOne` — `V |u⟩⟨v| W = |V u⟩⟨W⋆ v|`.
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

/-- **`V |u⟩⟨v| W = |V u⟩⟨W⋆ v|`.**  The right factor acts on the bra slot through its
adjoint. -/
theorem sandwich_mkRankOne (V W : H →L[ℂ] H) (v u : H) :
    sandwich V W (mkRankOne v u) = mkRankOne (star W v) (V u) := by
  refine toCLM_injective ?_
  rw [toCLM_sandwich, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  simp only [mul_apply_eq_comp, rankOne_apply, map_smul, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_left]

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

/-! ### Sandwiching is additive, and multiplicative in each slot separately

Enough structure to exponentiate a one-sided sandwich: `V ↦ sandwich V 1` is a continuous ring
homomorphism, and `R ↦ sandwich 1 R` is one out of the *opposite* algebra (the right slot is
contravariant, by `sandwich_comp`).
-/

theorem sandwich_add_left (V V' R : H →L[ℂ] H) :
    sandwich (V + V') R = sandwich V R + sandwich V' R :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [add_mul]

theorem sandwich_add_right (V R R' : H →L[ℂ] H) :
    sandwich V (R + R') = sandwich V R + sandwich V R' :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [mul_add]

theorem sandwich_zero_left (R : H →L[ℂ] H) : sandwich (0 : H →L[ℂ] H) R = 0 :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp

theorem sandwich_zero_right (V : H →L[ℂ] H) : sandwich V (0 : H →L[ℂ] H) = 0 :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp

theorem sandwich_sub_left (V V' R : H →L[ℂ] H) :
    sandwich (V - V') R = sandwich V R - sandwich V' R :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [sub_mul]

theorem sandwich_sub_right (V R R' : H →L[ℂ] H) :
    sandwich V (R - R') = sandwich V R - sandwich V R' :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [mul_sub]


theorem sandwich_smul_left (c : ℝ) (V R : H →L[ℂ] H) :
    sandwich (c • V) R = c • sandwich V R := by
  refine ContinuousLinearMap.ext fun x => toCLM_injective ?_
  rw [toCLM_sandwich, smul_apply, toCLM_real_smul, toCLM_sandwich, smul_mul_assoc,
    smul_mul_assoc]

theorem sandwich_smul_right (c : ℝ) (V R : H →L[ℂ] H) :
    sandwich V (c • R) = c • sandwich V R := by
  refine ContinuousLinearMap.ext fun x => toCLM_injective ?_
  rw [toCLM_sandwich, smul_apply, toCLM_real_smul, toCLM_sandwich, mul_smul_comm]

/-- **`V ↦ (x ↦ V x)` is a ring homomorphism** into the bounded operators on `𝓢¹(H)`:
`sandwich 1 1 = 1` and `sandwich (V V') 1 = sandwich V 1 ∘ sandwich V' 1`. -/
noncomputable def sandwichLeftRingHom :
    (H →L[ℂ] H) →+* (TraceClassOp H →L[ℂ] TraceClassOp H) where
  toFun V := sandwich V 1
  map_one' := sandwich_one
  map_mul' V V' := by
    change sandwich (V * V') 1 = sandwich V 1 ∘L sandwich V' 1
    rw [sandwich_comp, one_mul]
  map_zero' := sandwich_zero_left 1
  map_add' V V' := sandwich_add_left V V' 1

/-- **`R ↦ (x ↦ x R)` is an anti-homomorphism**, i.e. a ring homomorphism out of the opposite
algebra: `sandwich 1 R ∘ sandwich 1 R' = sandwich 1 (R' R)`. -/
noncomputable def sandwichRightRingHom :
    (H →L[ℂ] H)ᵐᵒᵖ →+* (TraceClassOp H →L[ℂ] TraceClassOp H) where
  toFun R := sandwich 1 R.unop
  map_one' := sandwich_one
  map_mul' R R' := by
    change sandwich 1 (R'.unop * R.unop) = sandwich 1 R.unop ∘L sandwich 1 R'.unop
    rw [sandwich_comp, one_mul]
  map_zero' := sandwich_zero_right 1
  map_add' R R' := sandwich_add_right 1 R.unop R'.unop

theorem continuous_sandwichLeftRingHom :
    Continuous (sandwichLeftRingHom : (H →L[ℂ] H) → TraceClassOp H →L[ℂ] TraceClassOp H) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun V V' => ?_)
  have h : sandwich V (1 : H →L[ℂ] H) - sandwich V' 1 = sandwich (V - V') 1 :=
    (sandwich_sub_left V V' 1).symm
  rw [dist_eq_norm, dist_eq_norm]
  change ‖sandwich V (1 : H →L[ℂ] H) - sandwich V' 1‖ ≤ (1 : ℝ≥0) * ‖V - V'‖
  rw [h, NNReal.coe_one, one_mul]
  refine (norm_sandwich_le _ _).trans ?_
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (V - V'), norm_nonneg (1 : H →L[ℂ] H)]

theorem continuous_sandwichRightRingHom :
    Continuous (sandwichRightRingHom : (H →L[ℂ] H)ᵐᵒᵖ → TraceClassOp H →L[ℂ] TraceClassOp H) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun R R' => ?_)
  have h : sandwich (1 : H →L[ℂ] H) R.unop - sandwich 1 R'.unop
      = sandwich 1 (R.unop - R'.unop) := (sandwich_sub_right 1 R.unop R'.unop).symm
  rw [dist_eq_norm, dist_eq_norm]
  change ‖sandwich (1 : H →L[ℂ] H) R.unop - sandwich 1 R'.unop‖ ≤ (1 : ℝ≥0) * ‖R - R'‖
  rw [h, NNReal.coe_one, one_mul]
  refine (norm_sandwich_le _ _).trans ?_
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖R.unop - R'.unop‖ = ‖R - R'‖ := rfl
  rw [h2]
  nlinarith [norm_nonneg (R - R')]

end TraceClassOp
