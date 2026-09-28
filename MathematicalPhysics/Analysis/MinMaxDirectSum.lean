/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.MinMaxEigenvalues
import MathematicalPhysics.Analysis.MinMaxSubspace
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A min--max cutoff on a Hilbert direct sum

An auxiliary summand whose constant Rayleigh quotient lies above the energy under consideration
does not change that min--max level.  The theorem is stated using the spectral flag estimates on
the first summand; these are precisely the hypotheses used to identify its min--max levels.
-/

open scoped InnerProductSpace

namespace MinMax

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The canonical isometric inclusion into the first factor of the Hilbert direct sum. -/
noncomputable def withLpInl : E →ₗᵢ[ℂ] WithLp 2 (E × F) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := by intros; simp [← WithLp.toLp_add]
      map_smul' := by intros; simp [← WithLp.toLp_smul] }
  norm_map' x := WithLp.norm_toLp_fst 2 E F x

@[simp]
theorem withLpInl_apply (x : E) :
    withLpInl (F := F) x = WithLp.toLp 2 (x, 0) := rfl

/-- The quadratic form obtained by adjoining a summand with constant Rayleigh quotient `R`. -/
def directSumForm (q : E → ℝ) (R : ℝ) (z : WithLp 2 (E × F)) : ℝ :=
  q z.fst + R * ‖z.snd‖ ^ 2

/-- A constant-energy auxiliary summand above `energy j` does not alter the `j`th min--max
level determined by a spectral flag in the first summand. -/
theorem level_directSumForm_eq_of_spectralFlag
    (q : E → ℝ) (b : ℕ → E) (energy : ℕ → ℝ) (R : ℝ) (j : ℕ)
    (hb : Orthonormal ℂ b)
    (hq_smul : ∀ (c : ℂ) (x : E), q (c • x) = ‖c‖ ^ 2 * q x)
    (hupper : ∀ x : E, x ∈ initialSpan b (j + 1) → ‖x‖ = 1 → q x ≤ energy j)
    (hlower : ∀ x : E, (∀ i < j, ⟪b i, x⟫_ℂ = 0) → ‖x‖ = 1 → energy j ≤ q x)
    (hR : energy j ≤ R) :
    level (directSumForm (F := F) q R) j = (energy j : EReal) := by
  let e : E →ₗᵢ[ℂ] WithLp 2 (E × F) := withLpInl
  let b' : ℕ → WithLp 2 (E × F) := e ∘ b
  have hb' : Orthonormal ℂ b' := hb.comp_linearIsometry e
  apply le_antisymm
  · refine (level_le_subspaceUpperValue (directSumForm (F := F) q R) j
      ((initialSpan b (j + 1)).map e.toLinearMap) ?_).trans ?_
    · rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective
          (initialSpan b (j + 1))).finrank_eq]
      exact finrank_initialSpan hb _
    · rw [subspaceUpperValue_map_linearIsometry]
      apply iSup_le
      intro x
      apply EReal.coe_le_coe_iff.mpr
      simpa [directSumForm, e] using hupper x.1 x.2.1 x.2.2
  · apply le_iInf
    rintro ⟨V, hV⟩
    obtain ⟨z, hzV, hznorm, hzorth⟩ :=
      exists_unit_mem_orthogonal_initial (b := b') V hV
    have horth : ∀ i < j, ⟪b i, z.fst⟫_ℂ = 0 := by
      intro i hi
      simpa [b', e, Function.comp_apply] using hzorth i hi
    have hpoint : energy j ≤ directSumForm (F := F) q R z := by
      by_cases hx : z.fst = 0
      · have hq0 : q 0 = 0 := by
          simpa using hq_smul 0 (0 : E)
        have hsnd : ‖z.snd‖ ^ 2 = 1 := by
          have hzsq := WithLp.prod_norm_sq_eq_of_L2 z
          rw [hznorm, hx] at hzsq
          simpa using hzsq.symm
        simp [directSumForm, hx, hq0, hsnd, hR]
      · let u : E := (‖z.fst‖ : ℂ)⁻¹ • z.fst
        have hxnorm : ‖z.fst‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        have hunorm : ‖u‖ = 1 := by
          simp [u, norm_smul, hxnorm]
        have huorth : ∀ i < j, ⟪b i, u⟫_ℂ = 0 := by
          intro i hi
          simp [u, inner_smul_right, horth i hi]
        have hlu : energy j ≤ q u := hlower u huorth hunorm
        have hxu : (‖z.fst‖ : ℂ) • u = z.fst := by
          simp [u, hxnorm]
        have hqx : q z.fst = ‖z.fst‖ ^ 2 * q u := by
          calc
            q z.fst = q ((‖z.fst‖ : ℂ) • u) := congrArg q hxu.symm
            _ = ‖(‖z.fst‖ : ℂ)‖ ^ 2 * q u := hq_smul _ _
            _ = ‖z.fst‖ ^ 2 * q u := by simp
        have hnormsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
          rw [← WithLp.prod_norm_sq_eq_of_L2 z, hznorm]
          norm_num
        have hxpart : ‖z.fst‖ ^ 2 * energy j ≤ ‖z.fst‖ ^ 2 * q u :=
          mul_le_mul_of_nonneg_left hlu (sq_nonneg _)
        have hypart : ‖z.snd‖ ^ 2 * energy j ≤ ‖z.snd‖ ^ 2 * R :=
          mul_le_mul_of_nonneg_left hR (sq_nonneg _)
        rw [directSumForm, hqx]
        calc
          energy j = ‖z.fst‖ ^ 2 * energy j + ‖z.snd‖ ^ 2 * energy j := by
            nth_rw 1 [← one_mul (energy j), ← hnormsq]
            ring
          _ ≤ ‖z.fst‖ ^ 2 * q u + ‖z.snd‖ ^ 2 * R := add_le_add hxpart hypart
          _ = ‖z.fst‖ ^ 2 * q u + R * ‖z.snd‖ ^ 2 := by ring
    exact (EReal.coe_le_coe_iff.mpr hpoint).trans
      (coe_le_subspaceUpperValue (directSumForm (F := F) q R) V hzV hznorm)

/-- Under ordered spectral estimates for `q`, adjoining a constant-energy summand above the
`j`th energy leaves the `j`th min--max level unchanged. -/
theorem level_directSumForm_eq
    (q : E → ℝ) (b : ℕ → E) (energy : ℕ → ℝ) (R : ℝ) (j : ℕ)
    (hb : Orthonormal ℂ b)
    (hq_smul : ∀ (c : ℂ) (x : E), q (c • x) = ‖c‖ ^ 2 * q x)
    (hupper : ∀ (n : ℕ) (x : E),
      x ∈ initialSpan b (n + 1) → ‖x‖ = 1 → q x ≤ energy n)
    (hlower : ∀ (n : ℕ) (x : E),
      (∀ i < n, ⟪b i, x⟫_ℂ = 0) → ‖x‖ = 1 → energy n ≤ q x)
    (hR : energy j ≤ R) :
    level (directSumForm (F := F) q R) j = level q j := by
  rw [level_directSumForm_eq_of_spectralFlag q b energy R j hb hq_smul
    (hupper j) (hlower j) hR]
  exact (level_eq_of_orthonormal q b energy hb hupper hlower j).symm

end MinMax
