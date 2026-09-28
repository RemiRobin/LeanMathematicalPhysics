/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.MinMaxSubspace

/-!
# Stability of variational levels under bounded form perturbations

A pointwise error of at most `ε ‖x‖²` shifts every finite variational level by at most `ε`.
The domain may be incomplete, as for the inherited norm on an unbounded operator domain.
-/

namespace MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A uniform quadratic-form error gives two-sided variational bounds. -/
theorem level_bounds_of_abs_sub_le (q r : E → ℝ) (ε μ : ℝ) (j : ℕ)
    (h : ∀ x, |q x - r x| ≤ ε * ‖x‖ ^ 2) (hr : level r j = (μ : EReal)) :
    ((μ - ε : ℝ) : EReal) ≤ level q j ∧ level q j ≤ ((μ + ε : ℝ) : EReal) := by
  have hlo := level_mono (q := fun x ↦ r x - ε * ‖x‖ ^ 2) (r := q)
    (fun x ↦ by have hx := (abs_le.mp (h x)).1; linarith) j
  have hhi := level_mono (q := q) (r := fun x ↦ r x - (-ε) * ‖x‖ ^ 2)
    (fun x ↦ by have hx := (abs_le.mp (h x)).2; linarith) j
  rw [level_sub_normSq, hr] at hlo hhi
  constructor
  · simpa using hlo
  · rw [← EReal.coe_sub] at hhi
    simpa only [sub_neg_eq_add] using hhi

/-- Finite variational levels are Lipschitz under uniform form perturbations. -/
theorem abs_sub_le_of_level_eq (q r : E → ℝ) (ε nu μ : ℝ) (j : ℕ)
    (h : ∀ x, |q x - r x| ≤ ε * ‖x‖ ^ 2)
    (hq : level q j = (nu : EReal)) (hr : level r j = (μ : EReal)) :
    |nu - μ| ≤ ε := by
  obtain ⟨hlo, hhi⟩ := level_bounds_of_abs_sub_le q r ε μ j h hr
  rw [hq, EReal.coe_le_coe_iff] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

end MinMax
