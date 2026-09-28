/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.SchurComplement
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Schur complements of bounded operators

This file lifts the algebraic Feshbach--Schur reduction to continuous linear maps on Banach
spaces.  It gives a continuous linear equivalence for the reconstructed block operator and an
equivalence between invertibility of the block operator and its Schur complement.  The final
theorems express the corresponding resolvent and spectrum criterion.

All operators here are everywhere-defined and bounded.  Unbounded operators and domain questions
are deliberately outside the scope of these results.
-/

namespace ContinuousLinearMap

section Basic

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The bounded operator with block matrix `[[A, B], [C, D]]`. -/
def block (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F) :
    E × F →L[𝕜] E × F :=
  (A.coprod B).prod (C.coprod D)

@[simp]
theorem block_apply (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F →L[𝕜] F) (x : E × F) :
    block A B C D x = (A x.1 + B x.2, C x.1 + D x.2) :=
  rfl

@[simp, norm_cast]
theorem coe_block (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F →L[𝕜] F) :
    (block A B C D : E × F →ₗ[𝕜] E × F) =
      LinearMap.block A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearMap :=
  rfl

/-- The bounded Schur complement `A - B D⁻¹ C`. -/
def schurComplement (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F ≃L[𝕜] F) : E →L[𝕜] E :=
  A - B.comp (D.symm.toContinuousLinearMap.comp C)

@[simp]
theorem schurComplement_apply (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F ≃L[𝕜] F) (x : E) :
    schurComplement A B C D x = A x - B (D.symm (C x)) :=
  rfl

@[simp, norm_cast]
theorem coe_schurComplement (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F)
    (D : F ≃L[𝕜] F) :
    (schurComplement A B C D : E →ₗ[𝕜] E) =
      LinearMap.schurComplement A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv :=
  rfl

variable [CompleteSpace E] [CompleteSpace F]

/-- For bounded operators on Banach spaces, the block operator is invertible exactly when its
Schur complement is invertible.  The boundedness of the inverse follows from the open mapping
theorem through `ContinuousLinearMap.isUnit_iff_bijective`. -/
theorem block_isUnit_iff_schurComplement_isUnit
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F ≃L[𝕜] F) :
    IsUnit (block A B C D.toContinuousLinearMap) ↔ IsUnit (schurComplement A B C D) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  exact LinearMap.block_bijective_iff_schurComplement_bijective
    A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv

/-- Reconstruct the full bounded block equivalence from a bounded equivalence representing its
Schur complement. -/
noncomputable def blockEquivOfSchurEquiv
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F ≃L[𝕜] F)
    (S : E ≃L[𝕜] E) (hS : S.toContinuousLinearMap = schurComplement A B C D) :
    (E × F) ≃L[𝕜] (E × F) := by
  have hbij : Function.Bijective (block A B C D.toContinuousLinearMap) :=
    (LinearMap.block_bijective_iff_schurComplement_bijective
      A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv).2 <| by
        change Function.Bijective (schurComplement A B C D)
        rw [← hS]
        exact S.bijective
  exact ContinuousLinearEquiv.ofBijective (block A B C D.toContinuousLinearMap)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp]
theorem blockEquivOfSchurEquiv_apply
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F ≃L[𝕜] F)
    (S : E ≃L[𝕜] E) (hS : S.toContinuousLinearMap = schurComplement A B C D)
    (z : E × F) :
    blockEquivOfSchurEquiv A B C D S hS z = block A B C D.toContinuousLinearMap z :=
  rfl

@[simp]
theorem blockEquivOfSchurEquiv_symm_apply
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F ≃L[𝕜] F)
    (S : E ≃L[𝕜] E) (hS : S.toContinuousLinearMap = schurComplement A B C D)
    (uv : E × F) :
    (blockEquivOfSchurEquiv A B C D S hS).symm uv =
      let x := S.symm (uv.1 - B (D.symm uv.2))
      (x, D.symm (uv.2 - C x)) := by
  let x := S.symm (uv.1 - B (D.symm uv.2))
  let z : E × F := (x, D.symm (uv.2 - C x))
  apply (blockEquivOfSchurEquiv A B C D S hS).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, blockEquivOfSchurEquiv_apply]
  change uv = block A B C D.toContinuousLinearMap z
  apply Prod.ext
  · change uv.1 = A x + B (D.symm (uv.2 - C x))
    have hx : schurComplement A B C D x = uv.1 - B (D.symm uv.2) := by
      rw [← hS]
      exact S.apply_symm_apply _
    rw [schurComplement_apply] at hx
    rw [map_sub, map_sub]
    calc
      uv.1 = (uv.1 - B (D.symm uv.2)) + B (D.symm uv.2) := by abel
      _ = (A x - B (D.symm (C x))) + B (D.symm uv.2) := by rw [hx]
      _ = A x + (B (D.symm uv.2) - B (D.symm (C x))) := by abel
  · change uv.2 = C x + D (D.symm (uv.2 - C x))
    rw [D.apply_symm_apply]
    abel

end Basic

section Spectrum

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Subtracting a block operator from a scalar multiple of the identity subtracts its diagonal
blocks and negates its off-diagonal blocks. -/
theorem algebraMap_sub_block (μ : 𝕜) (A : E →L[𝕜] E) (B : F →L[𝕜] E)
    (C : E →L[𝕜] F) (D : F →L[𝕜] F) :
    algebraMap 𝕜 (E × F →L[𝕜] E × F) μ - block A B C D =
      block (algebraMap 𝕜 (E →L[𝕜] E) μ - A) (-B) (-C)
        (algebraMap 𝕜 (F →L[𝕜] F) μ - D) := by
  ext z <;> simp [Algebra.algebraMap_eq_smul_one]

variable [CompleteSpace E] [CompleteSpace F]

/-- Feshbach--Schur resolvent criterion for a bounded block operator at a parameter `λ` where
the shifted lower-right block `λ - D` has a bounded inverse. -/
theorem mem_resolventSet_block_iff_isUnit_schurComplement
    (μ : 𝕜) (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F)
    (Dμ : F ≃L[𝕜] F)
    (hDμ : Dμ.toContinuousLinearMap = algebraMap 𝕜 (F →L[𝕜] F) μ - D) :
    μ ∈ resolventSet 𝕜 (block A B C D) ↔
      IsUnit (schurComplement (algebraMap 𝕜 (E →L[𝕜] E) μ - A) (-B) (-C) Dμ) := by
  rw [spectrum.mem_resolventSet_iff, algebraMap_sub_block, ← hDμ,
    block_isUnit_iff_schurComplement_isUnit]

/-- Feshbach--Schur spectrum criterion for a bounded block operator. -/
theorem mem_spectrum_block_iff_not_isUnit_schurComplement
    (μ : 𝕜) (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F)
    (Dμ : F ≃L[𝕜] F)
    (hDμ : Dμ.toContinuousLinearMap = algebraMap 𝕜 (F →L[𝕜] F) μ - D) :
    μ ∈ spectrum 𝕜 (block A B C D) ↔
      ¬IsUnit (schurComplement (algebraMap 𝕜 (E →L[𝕜] E) μ - A) (-B) (-C) Dμ) := by
  rw [spectrum.mem_iff, algebraMap_sub_block, ← hDμ,
    block_isUnit_iff_schurComplement_isUnit]

end Spectrum

end ContinuousLinearMap
