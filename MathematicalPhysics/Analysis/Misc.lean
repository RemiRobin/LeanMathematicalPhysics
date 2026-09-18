/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Small general-purpose analysis lemmas

A holding place for statements that use nothing of this library and would fit in Mathlib as
they stand.  Everything here is about a complex inner-product space.

## Main results

* `abs_re_inner_le` — `|Re ⟪x, y⟫| ≤ ‖x‖ ‖y‖`, the real form of Cauchy–Schwarz.
* `two_abs_re_inner_le` — the weighted ("Peter–Paul") form `2 |Re ⟪x, y⟫| ≤ t ‖x‖² + t⁻¹ ‖y‖²`.
* `inner_star_apply` — `⟪u, A⋆ x⟫ = ⟪A u, x⟫` for a bounded operator.
* `HilbertBasis.hasSum_inner_repr` — Parseval, `⟪x, y⟫ = ∑ conj xₙ · yₙ`.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The basic Cauchy–Schwarz bound for the real part of an inner product. -/
theorem abs_re_inner_le (x y : E) : |(inner ℂ x y : ℂ).re| ≤ ‖x‖ * ‖y‖ :=
  le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) x y)

/-- Cauchy–Schwarz with a weight: `2|Re⟪x,y⟫| ≤ t‖x‖² + t⁻¹‖y‖²` for every `t > 0`. -/
theorem two_abs_re_inner_le (x y : E) {t : ℝ} (ht : 0 < t) :
    2 * |(inner ℂ x y : ℂ).re| ≤ t * ‖x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by
  have h := abs_re_inner_le x y
  have h0 : 0 ≤ t * (‖x‖ - t⁻¹ * ‖y‖) ^ 2 := by positivity
  have hexp : t * (‖x‖ - t⁻¹ * ‖y‖) ^ 2
      = t * ‖x‖ ^ 2 - 2 * (‖x‖ * ‖y‖) + t⁻¹ * ‖y‖ ^ 2 := by
    field_simp
    ring
  linarith [h, h0, hexp]

/-- `⟪u, A⋆ x⟫ = ⟪A u, x⟫`. -/
theorem inner_star_apply [CompleteSpace E] (A : E →L[ℂ] E) (u x : E) :
    (inner ℂ u (star A x) : ℂ) = inner ℂ (A u) x := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **Parseval**: `⟪x, y⟫ = ∑ᵢ conj (xᵢ) · yᵢ` in the coordinates of a Hilbert basis. -/
theorem HilbertBasis.hasSum_inner_repr [CompleteSpace E] {ι : Type*} (c : HilbertBasis ι ℂ E)
    (x y : E) :
    HasSum (fun i => (starRingEnd ℂ) (c.repr x i) * c.repr y i) (inner ℂ x y) := by
  have heq : (fun i => inner ℂ x (c i) * inner ℂ (c i) y)
      = fun i => (starRingEnd ℂ) (c.repr x i) * c.repr y i := by
    funext i
    rw [c.repr_apply_apply x i, c.repr_apply_apply y i, inner_conj_symm]
  rw [← heq]
  exact c.hasSum_inner_mul_inner x y
