/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.Misc
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Variational bounds for block operators

This file contains the elementary estimate behind Schur-complement and Feshbach-type
arguments.  If the lower diagonal block lies above `d`, the off-diagonal block has norm at
most `v`, and `R < d`, then eliminating the lower component costs at most
`v ^ 2 / (d - R)` in the upper quadratic form.

No spectral assumptions enter the estimate: it is purely a quadratic-form consequence of
Cauchy--Schwarz and the weighted Young inequality.
-/

open scoped InnerProductSpace

namespace VariationalBounds

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The bottom of the Rayleigh quotient is monotone in the quadratic-form order.  This is the
abstract variational step which turns an operator lower bound into a lower bound on its lowest
energy. -/
theorem iInf_rayleighQuotient_mono [CompleteSpace E] [Nontrivial E]
    {T S : E →L[ℂ] E} (hTS : T ≤ S) :
    (⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x) ≤
      ⨅ x : {x : E // x ≠ 0}, S.rayleighQuotient x := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let _ : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  have hbdd : BddBelow (Set.range fun x : {x : E // x ≠ 0} ↦ T.rayleighQuotient x) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm x)
  apply le_ciInf
  intro x
  refine (ciInf_le hbdd x).trans ?_
  have hq := hTS.re_inner_nonneg_right (x : E)
  have hnorm : 0 < ‖(x : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.property)
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.reApplyInnerSelf_apply]
  apply (div_le_div_iff_of_pos_right hnorm).2
  simp only [sub_apply, inner_sub_right, map_sub] at hq
  rw [inner_re_symm (x : E) (S x), inner_re_symm (x : E) (T x)] at hq
  linarith

/-- The off-diagonal term is controlled by a weighted Young inequality.  The formulation
with a supplied norm bound is convenient when the exact operator norm is unavailable. -/
theorem two_abs_re_inner_apply_le (B : E →L[ℂ] F) (x : E) (y : F)
    {v t : ℝ} (hB : ‖B‖ ≤ v) (ht : 0 < t) :
    2 * |RCLike.re (inner ℂ (B x) y)| ≤ t * v ^ 2 * ‖x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by
  have hv : 0 ≤ v := (norm_nonneg B).trans hB
  have hBx : ‖B x‖ ≤ v * ‖x‖ :=
    (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg x))
  have hyoung := two_abs_re_inner_le (B x) y ht
  calc
    2 * |RCLike.re (inner ℂ (B x) y)|
        ≤ t * ‖B x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := hyoung
    _ ≤ t * (v * ‖x‖) ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by
      gcongr
    _ = t * v ^ 2 * ‖x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by ring

/-- Quadratic form of the self-adjoint block expression
`[[A, B⋆], [B, D]]` at `(x,y)`.

Writing it in expanded form avoids imposing completeness merely to form the adjoint: when
the adjoint exists, its two mixed terms combine to the middle term below. -/
noncomputable def blockQuadraticForm (A : E →L[ℂ] E) (B : E →L[ℂ] F) (D : F →L[ℂ] F)
    (x : E) (y : F) : ℝ :=
  RCLike.re (inner ℂ x (A x)) + 2 * RCLike.re (inner ℂ (B x) y) +
    RCLike.re (inner ℂ y (D y))

/-- The expanded quadratic form is exactly the quadratic form of
`[[A, adjoint B], [B, D]]`. -/
theorem blockQuadraticForm_eq_adjoint [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : E →L[ℂ] F) (D : F →L[ℂ] F) (x : E) (y : F) :
    blockQuadraticForm A B D x y =
      RCLike.re (inner ℂ x (A x + ContinuousLinearMap.adjoint B y)) +
        RCLike.re (inner ℂ y (B x + D y)) := by
  rw [blockQuadraticForm, inner_add_right, inner_add_right, map_add, map_add,
    ContinuousLinearMap.adjoint_inner_right, inner_re_symm y (B x)]
  ring

/-- **Block variational bound.**  If `D ≥ d` in quadratic-form sense and `‖B‖ ≤ v`, then
for every cutoff `R < d`,

`[[A, B⋆], [B, D]] ≥ diag(A - v²/(d-R), R)`.

The conclusion is stated pointwise on quadratic forms, so it applies without any spectral
or finite-dimensional hypotheses. -/
theorem blockQuadraticForm_lower_bound
    (A : E →L[ℂ] E) (B : E →L[ℂ] F) (D : F →L[ℂ] F)
    {d v R : ℝ} (hD : ∀ y : F, d * ‖y‖ ^ 2 ≤ RCLike.re (inner ℂ y (D y)))
    (hB : ‖B‖ ≤ v) (hR : R < d) (x : E) (y : F) :
    RCLike.re (inner ℂ x (A x)) - (v ^ 2 / (d - R)) * ‖x‖ ^ 2 + R * ‖y‖ ^ 2
      ≤ blockQuadraticForm A B D x y := by
  have ht : 0 < d - R := sub_pos.mpr hR
  have htinv : 0 < (d - R)⁻¹ := inv_pos.mpr ht
  have hcross := two_abs_re_inner_apply_le B x y hB htinv
  rw [inv_inv] at hcross
  have hre : -2 * RCLike.re (inner ℂ (B x) y)
      ≤ (d - R)⁻¹ * v ^ 2 * ‖x‖ ^ 2 + (d - R) * ‖y‖ ^ 2 := by
    calc
      -2 * RCLike.re (inner ℂ (B x) y)
          ≤ 2 * |RCLike.re (inner ℂ (B x) y)| := by
            have habs : -RCLike.re (inner ℂ (B x) y) ≤
                |RCLike.re (inner ℂ (B x) y)| := neg_le_abs _
            linarith
      _ ≤ (d - R)⁻¹ * v ^ 2 * ‖x‖ ^ 2 + (d - R) * ‖y‖ ^ 2 := hcross
  have hDy := hD y
  rw [div_eq_inv_mul]
  unfold blockQuadraticForm
  linarith

end VariationalBounds
