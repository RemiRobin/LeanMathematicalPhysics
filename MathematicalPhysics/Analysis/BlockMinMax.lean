/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.MinMaxDirectSum
import MathematicalPhysics.Analysis.VariationalBoundsUnbounded

/-!
# Min--max bounds for a quadratic block form

This file combines the pointwise Schur-type form estimate with the min--max cutoff theorem.  It
turns bounds on the diagonal forms and the off-diagonal norm into a two-sided bound for an actual
variational level of the block form.
-/

open scoped InnerProductSpace

namespace MinMax

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A block form with lower diagonal gap `d` and coupling norm at most `v` has its `j`th
min--max level within `v² / (d - R)` below the corresponding upper-block spectral energy.

Only the spectral flag estimates at the chosen index are needed. -/
theorem blockForm_level_bounds_of_spectralFlag
    (qK : WithLp 2 (E × F) → ℝ) (qA : E → ℝ) (qD : F → ℝ)
    (B : E →L[ℂ] F) (b : ℕ → E) (energy : ℕ → ℝ)
    (d v R : ℝ) (j : ℕ)
    (hK : ∀ z, qK z =
      qA z.fst + 2 * RCLike.re (inner ℂ (B z.fst) z.snd) + qD z.snd)
    (hqA_smul : ∀ (c : ℂ) (x : E), qA (c • x) = ‖c‖ ^ 2 * qA x)
    (hqD_zero : qD 0 = 0)
    (hb : Orthonormal ℂ b)
    (hupper : ∀ x : E,
      x ∈ initialSpan b (j + 1) → ‖x‖ = 1 → qA x ≤ energy j)
    (hlower : ∀ x : E,
      (∀ i < j, ⟪b i, x⟫_ℂ = 0) → ‖x‖ = 1 → energy j ≤ qA x)
    (hD : ∀ y : F, d * ‖y‖ ^ 2 ≤ qD y)
    (hB : ‖B‖ ≤ v) (henergyR : energy j ≤ R) (hRd : R < d) :
    ((energy j - v ^ 2 / (d - R) : ℝ) : EReal) ≤ level qK j ∧
      level qK j ≤ (energy j : EReal) := by
  let eta : ℝ := v ^ 2 / (d - R)
  let qShift : E → ℝ := fun x ↦ qA x - eta * ‖x‖ ^ 2
  have hgap : 0 < d - R := sub_pos.mpr hRd
  have heta : 0 ≤ eta := div_nonneg (sq_nonneg v) hgap.le
  have hqShift_smul : ∀ (c : ℂ) (x : E),
      qShift (c • x) = ‖c‖ ^ 2 * qShift x := by
    intro c x
    simp only [qShift, hqA_smul, norm_smul]
    ring
  have hShiftUpper : ∀ x : E,
      x ∈ initialSpan b (j + 1) → ‖x‖ = 1 → qShift x ≤ energy j - eta := by
    intro x hx hnorm
    simp only [qShift, hnorm, one_pow, mul_one]
    linarith [hupper x hx hnorm]
  have hShiftLower : ∀ x : E,
      (∀ i < j, ⟪b i, x⟫_ℂ = 0) → ‖x‖ = 1 → energy j - eta ≤ qShift x := by
    intro x hx hnorm
    simp only [qShift, hnorm, one_pow, mul_one]
    linarith [hlower x hx hnorm]
  have hShiftR : energy j - eta ≤ R := by linarith
  have hpoint : ∀ z : WithLp 2 (E × F),
      directSumForm (F := F) qShift R z ≤ qK z := by
    intro z
    have h := VariationalBoundsUnbounded.blockForm_lower_bound_of_opNorm
      qA qD B hD hB hRd z.fst z.snd
    rw [hK]
    simp only [directSumForm, qShift, eta]
    convert h using 1
    ring
  have hlowerLevel :
      ((energy j - eta : ℝ) : EReal) ≤ level qK j := by
    rw [← level_directSumForm_eq_of_spectralFlag (F := F) qShift b
      (fun n ↦ energy n - eta) R j hb hqShift_smul hShiftUpper hShiftLower hShiftR]
    exact level_mono hpoint j
  have hrestrict : qK ∘ withLpInl (E := E) (F := F) = qA := by
    funext x
    simp [Function.comp_apply, hK, hqD_zero]
  have hupperLevel : level qK j ≤ (energy j : EReal) := by
    calc
      level qK j ≤ level (qK ∘ withLpInl (E := E) (F := F)) j :=
        level_le_level_comp_linearIsometry qK (withLpInl (E := E) (F := F)) j
      _ = level qA j := by rw [hrestrict]
      _ ≤ (energy j : EReal) := by
        apply (level_le_subspaceUpperValue qA j (initialSpan b (j + 1))
          (finrank_initialSpan hb _)).trans
        apply iSup_le
        intro x
        exact EReal.coe_le_coe_iff.mpr (hupper x.1 x.2.1 x.2.2)
  simpa only [eta] using And.intro hlowerLevel hupperLevel

end MinMax
