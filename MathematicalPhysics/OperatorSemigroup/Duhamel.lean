/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Trotter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Duhamel (variation-of-constants) formula for bounded generators

For bounded operators `A`, `B` on a Banach space `E` over `𝕜` (`RCLike`) and every real `t`,

`exp (t (A + B)) = exp (t A) + ∫₀ᵗ exp ((t - s) (A + B)) B exp (s A) ds`,

the Bochner integral being taken in the Banach algebra `E →L[𝕜] E`.  This is the bounded
half of the variation-of-constants formula: with bounded generators there is no domain
question, no approximation theorem and no semigroup theory — only the product rule and the
fundamental theorem of calculus.

## The proof

The path `f s = exp ((t - s) (A + B)) * exp (s A)` interpolates between
`f 0 = exp (t (A + B))` and `f t = exp (t A)`.  Its derivative is computed by the product
rule, and the two second-order terms cancel because `exp (s A)` commutes with `A`:

`f' s = - exp ((t - s)(A+B)) (A+B) exp (s A) + exp ((t - s)(A+B)) A exp (s A)
      = - exp ((t - s)(A+B)) B exp (s A)`.

`f'` is norm-continuous, hence interval integrable, and
`intervalIntegral.integral_eq_sub_of_hasDerivAt` gives
`∫₀ᵗ f' = f t - f 0 = exp (t A) - exp (t (A + B))`.

Exchanging the roles of the two semigroups in the interpolation (`exp ((t - s) A)` on the
left and `exp (s (A + B))` on the right) gives the second form
`exp (t (A + B)) = exp (t A) + ∫₀ᵗ exp ((t - s) A) B exp (s (A + B)) ds` at no extra cost.

Note that `t ≥ 0` is *not* needed anywhere: the interval integral `∫ s in (0:ℝ)..t` is
signed, and the formula holds for every real `t`.

## Main results

* `C0Semigroup.hasDerivAt_expOp_const_sub` — `d/ds exp ((t - s) B) = - exp ((t - s) B) B`.
* `C0Semigroup.hasDerivAt_duhamel`, `C0Semigroup.hasDerivAt_duhamel'` — the derivative of the
  interpolating path, in the two orders.
* `C0Semigroup.exp_smul_add_eq_add_intervalIntegral`,
  `C0Semigroup.exp_smul_add_eq_add_intervalIntegral'` — the formula.
* `C0Semigroup.exp_smul_add_apply_eq_add_intervalIntegral`,
  `C0Semigroup.exp_smul_add_apply_eq_add_intervalIntegral'` — the same, applied to a vector,
  the integral now being taken in `E`.
* `C0Semigroup.continuous_duhamelIntegrand`,
  `C0Semigroup.intervalIntegrable_duhamelIntegrand` — the (elementary) side conditions.
-/

open Filter Topology NormedSpace

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-! ### The derivative of the interpolating path -/

/-- **`d/ds exp ((t - s) B) = - exp ((t - s) B) B`.** -/
theorem hasDerivAt_expOp_const_sub (B : E →L[𝕜] E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((t - u) • B)) (-(exp ((t - s) • B) * B)) s :=
  HasDerivAt.comp_const_sub t s (hasDerivAt_expOp B (t - s))

/-- **The derivative of the Duhamel path** `s ↦ exp ((t - s) (A + B)) exp (s A)`.

The product rule produces `- exp ((t-s)(A+B)) (A+B) exp (sA) + exp ((t-s)(A+B)) exp (sA) A`;
the second term is `exp ((t-s)(A+B)) A exp (sA)` because `exp (sA)` commutes with `A`, and
the `A` parts cancel. -/
theorem hasDerivAt_duhamel (A B : E →L[𝕜] E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((t - u) • (A + B)) * exp (u • A))
      (-(exp ((t - s) • (A + B)) * B * exp (s • A))) s := by
  have h1 := hasDerivAt_expOp_const_sub (A + B) t s
  have h2 := hasDerivAt_expOp A s
  have hmain := HasDerivAt.mul h1 h2
  have hc : exp (s • A) * A = A * exp (s • A) :=
    (((Commute.refl A).smul_left s).exp_left).eq
  have heq : -(exp ((t - s) • (A + B)) * (A + B)) * exp (s • A)
      + exp ((t - s) • (A + B)) * (exp (s • A) * A)
      = -(exp ((t - s) • (A + B)) * B * exp (s • A)) := by
    rw [hc]; noncomm_ring
  rwa [heq] at hmain

/-- **The derivative of the Duhamel path, in the other order**:
`s ↦ exp ((t - s) A) exp (s (A + B))`. -/
theorem hasDerivAt_duhamel' (A B : E →L[𝕜] E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((t - u) • A) * exp (u • (A + B)))
      (exp ((t - s) • A) * B * exp (s • (A + B))) s := by
  have h1 := hasDerivAt_expOp_const_sub A t s
  have h2 := hasDerivAt_expOp (A + B) s
  have hmain := HasDerivAt.mul h1 h2
  have hc : exp (s • (A + B)) * (A + B) = (A + B) * exp (s • (A + B)) :=
    (((Commute.refl (A + B)).smul_left s).exp_left).eq
  have heq : -(exp ((t - s) • A) * A) * exp (s • (A + B))
      + exp ((t - s) • A) * (exp (s • (A + B)) * (A + B))
      = exp ((t - s) • A) * B * exp (s • (A + B)) := by
    rw [hc]; noncomm_ring
  rwa [heq] at hmain

/-! ### The side conditions -/

/-- The Duhamel integrand is norm-continuous. -/
theorem continuous_duhamelIntegrand (C A B : E →L[𝕜] E) (t : ℝ) :
    Continuous (fun s : ℝ => exp ((t - s) • C) * B * exp (s • A)) := by
  have h1 : Continuous fun s : ℝ => exp ((t - s) • C) :=
    (continuous_expOp C).comp (continuous_const.sub continuous_id)
  exact (h1.mul continuous_const).mul (continuous_expOp A)

/-- The Duhamel integrand is interval integrable. -/
theorem intervalIntegrable_duhamelIntegrand (C A B : E →L[𝕜] E) (t a c : ℝ) :
    IntervalIntegrable (fun s : ℝ => exp ((t - s) • C) * B * exp (s • A))
      MeasureTheory.volume a c :=
  (continuous_duhamelIntegrand C A B t).intervalIntegrable a c

/-! ### The formula -/

/-- **The Duhamel (variation-of-constants) formula for bounded generators.**

`exp (t (A + B)) = exp (t A) + ∫₀ᵗ exp ((t - s) (A + B)) B exp (s A) ds`,

for every real `t`, the integral being a Bochner integral in the Banach algebra
`E →L[𝕜] E`. -/
theorem exp_smul_add_eq_add_intervalIntegral (A B : E →L[𝕜] E) (t : ℝ) :
    exp (t • (A + B))
      = exp (t • A) + ∫ s in (0 : ℝ)..t, exp ((t - s) • (A + B)) * B * exp (s • A) := by
  have hint := intervalIntegrable_duhamelIntegrand (A + B) A B t 0 t
  have hfun := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => exp ((t - u) • (A + B)) * exp (u • A))
    (f' := fun s : ℝ => -(exp ((t - s) • (A + B)) * B * exp (s • A)))
    (fun s _ => hasDerivAt_duhamel A B t s) hint.neg
  rw [intervalIntegral.integral_neg] at hfun
  have h0 : exp ((t - 0) • (A + B)) * exp ((0 : ℝ) • A) = exp (t • (A + B)) := by
    simp
  have ht : exp ((t - t) • (A + B)) * exp (t • A) = exp (t • A) := by
    simp
  rw [h0, ht] at hfun
  have : (∫ s in (0 : ℝ)..t, exp ((t - s) • (A + B)) * B * exp (s • A))
      = exp (t • (A + B)) - exp (t • A) := by
    linear_combination (norm := abel) -hfun
  rw [this]
  abel

/-- **The Duhamel formula with the roles of the two semigroups exchanged**:

`exp (t (A + B)) = exp (t A) + ∫₀ᵗ exp ((t - s) A) B exp (s (A + B)) ds`. -/
theorem exp_smul_add_eq_add_intervalIntegral' (A B : E →L[𝕜] E) (t : ℝ) :
    exp (t • (A + B))
      = exp (t • A) + ∫ s in (0 : ℝ)..t, exp ((t - s) • A) * B * exp (s • (A + B)) := by
  have hint := intervalIntegrable_duhamelIntegrand A (A + B) B t 0 t
  have hfun := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => exp ((t - u) • A) * exp (u • (A + B)))
    (f' := fun s : ℝ => exp ((t - s) • A) * B * exp (s • (A + B)))
    (fun s _ => hasDerivAt_duhamel' A B t s) hint
  have h0 : exp ((t - 0) • A) * exp ((0 : ℝ) • (A + B)) = exp (t • A) := by simp
  have ht : exp ((t - t) • A) * exp (t • (A + B)) = exp (t • (A + B)) := by simp
  rw [h0, ht] at hfun
  rw [hfun]
  abel

/-! ### The applied form -/

/-- **The Duhamel formula applied to a vector**, the integral now being a Bochner integral
in `E`:

`exp (t (A + B)) x = exp (t A) x + ∫₀ᵗ exp ((t - s) (A + B)) (B (exp (s A) x)) ds`. -/
theorem exp_smul_add_apply_eq_add_intervalIntegral (A B : E →L[𝕜] E) (t : ℝ) (x : E) :
    exp (t • (A + B)) x
      = exp (t • A) x + ∫ s in (0 : ℝ)..t, exp ((t - s) • (A + B)) (B (exp (s • A) x)) := by
  have hint := intervalIntegrable_duhamelIntegrand (A + B) A B t 0 t
  have h := congrArg (fun T : E →L[𝕜] E => T x) (exp_smul_add_eq_add_intervalIntegral A B t)
  simp only [add_apply, ContinuousLinearMap.intervalIntegral_apply hint x,
    mul_apply_eq_comp] at h
  exact h

/-- **The exchanged Duhamel formula applied to a vector.** -/
theorem exp_smul_add_apply_eq_add_intervalIntegral' (A B : E →L[𝕜] E) (t : ℝ) (x : E) :
    exp (t • (A + B)) x
      = exp (t • A) x + ∫ s in (0 : ℝ)..t, exp ((t - s) • A) (B (exp (s • (A + B)) x)) := by
  have hint := intervalIntegrable_duhamelIntegrand A (A + B) B t 0 t
  have h := congrArg (fun T : E →L[𝕜] E => T x) (exp_smul_add_eq_add_intervalIntegral' A B t)
  simp only [add_apply, ContinuousLinearMap.intervalIntegral_apply hint x,
    mul_apply_eq_comp] at h
  exact h

end C0Semigroup
