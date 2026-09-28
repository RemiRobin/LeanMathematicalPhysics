/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Schur complements of block linear maps

This file proves the algebraic Feshbach--Schur reduction for linear maps on a product.  No
finite-dimensionality is assumed.  If the lower-right block `D` is invertible, the kernel of
the block map is linearly equivalent to the kernel of its Schur complement
`A - B D⁻¹ C`.

The inverse of the kernel equivalence reconstructs the eliminated component explicitly as
`-D⁻¹ C x`.
-/

namespace LinearMap

section

variable {R E F : Type*} [Ring R]
  [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]

/-- The linear map with block matrix `[[A, B], [C, D]]`. -/
def block (A : E →ₗ[R] E) (B : F →ₗ[R] E) (C : E →ₗ[R] F) (D : F →ₗ[R] F) :
    E × F →ₗ[R] E × F :=
  (A.coprod B).prod (C.coprod D)

@[simp]
theorem block_apply (A : E →ₗ[R] E) (B : F →ₗ[R] E) (C : E →ₗ[R] F)
    (D : F →ₗ[R] F) (x : E × F) :
    block A B C D x = (A x.1 + B x.2, C x.1 + D x.2) :=
  rfl

/-- The Schur complement `A - B D⁻¹ C`, with invertibility of `D` carried by a linear
equivalence. -/
def schurComplement (A : E →ₗ[R] E) (B : F →ₗ[R] E) (C : E →ₗ[R] F)
    (D : F ≃ₗ[R] F) : E →ₗ[R] E :=
  A - B.comp (D.symm.toLinearMap.comp C)

@[simp]
theorem schurComplement_apply (A : E →ₗ[R] E) (B : F →ₗ[R] E) (C : E →ₗ[R] F)
    (D : F ≃ₗ[R] F) (x : E) :
    schurComplement A B C D x = A x - B (D.symm (C x)) :=
  rfl

/-- The elementary row-elimination identity underlying the Schur complement. -/
theorem schurComplement_add_eliminated (A : E →ₗ[R] E) (B : F →ₗ[R] E)
    (C : E →ₗ[R] F) (D : F ≃ₗ[R] F) (x : E) (y : F) :
    schurComplement A B C D x + B (D.symm (C x + D y)) = A x + B y := by
  simp only [schurComplement_apply, map_add, D.symm_apply_apply]
  abel

/-- Feshbach--Schur kernel reduction.  A vector in the kernel of the full block map is
determined uniquely by its first component; its second component is `-D⁻¹ C x`. -/
def kerBlockEquivKerSchur (A : E →ₗ[R] E) (B : F →ₗ[R] E) (C : E →ₗ[R] F)
    (D : F ≃ₗ[R] F) :
    LinearMap.ker (block A B C D.toLinearMap) ≃ₗ[R]
      LinearMap.ker (schurComplement A B C D) where
  toFun z := ⟨z.1.1, by
    have hz := z.2
    have htop : A z.1.1 + B z.1.2 = 0 := congrArg Prod.fst hz
    have hbottom : C z.1.1 + D z.1.2 = 0 := congrArg Prod.snd hz
    have hy : z.1.2 = -D.symm (C z.1.1) := by
      apply D.injective
      simp only [D.apply_symm_apply, map_neg]
      exact eq_neg_of_add_eq_zero_right hbottom
    simp only [LinearMap.mem_ker, schurComplement_apply]
    rw [sub_eq_add_neg, ← map_neg B, ← hy]
    exact htop
    ⟩
  invFun x := ⟨(x.1, -D.symm (C x.1)), by
    apply Prod.ext
    · simpa only [block_apply, Prod.fst_zero, map_neg, schurComplement_apply, sub_eq_add_neg,
        LinearMap.mem_ker] using x.2
    · simp
    ⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hz := z.2
      have hbottom : C z.1.1 + D z.1.2 = 0 := congrArg Prod.snd hz
      apply D.injective
      simp only [map_neg, D.apply_symm_apply]
      exact (eq_neg_of_add_eq_zero_right hbottom).symm
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' r x := rfl

@[simp]
theorem kerBlockEquivKerSchur_apply_fst (A : E →ₗ[R] E) (B : F →ₗ[R] E)
    (C : E →ₗ[R] F) (D : F ≃ₗ[R] F)
    (z : LinearMap.ker (block A B C D.toLinearMap)) :
    (kerBlockEquivKerSchur A B C D z : E) = z.1.1 :=
  rfl

@[simp]
theorem kerBlockEquivKerSchur_symm_apply (A : E →ₗ[R] E) (B : F →ₗ[R] E)
    (C : E →ₗ[R] F) (D : F ≃ₗ[R] F)
    (x : LinearMap.ker (schurComplement A B C D)) :
    ((kerBlockEquivKerSchur A B C D).symm x : E × F) =
      (x.1, -D.symm (C x.1)) :=
  rfl

/-- A block map with invertible lower-right block is bijective exactly when its Schur
complement is bijective.  This is the dimension-free invertibility criterion behind block
Gaussian elimination. -/
theorem block_bijective_iff_schurComplement_bijective
    (A : E →ₗ[R] E) (B : F →ₗ[R] E) (C : E →ₗ[R] F) (D : F ≃ₗ[R] F) :
    Function.Bijective (block A B C D.toLinearMap) ↔
      Function.Bijective (schurComplement A B C D) := by
  constructor
  · rintro ⟨hblock_inj, hblock_surj⟩
    constructor
    · intro x x' hxx'
      have hpair :
          block A B C D.toLinearMap (x, -D.symm (C x)) =
            block A B C D.toLinearMap (x', -D.symm (C x')) := by
        apply Prod.ext
        · simpa only [block_apply, map_neg, schurComplement_apply, sub_eq_add_neg] using hxx'
        · simp
      exact congrArg Prod.fst (hblock_inj hpair)
    · intro u
      obtain ⟨z, hz⟩ := hblock_surj (u, 0)
      refine ⟨z.1, ?_⟩
      have htop : A z.1 + B z.2 = u := congrArg Prod.fst hz
      have hbottom : C z.1 + D z.2 = 0 := congrArg Prod.snd hz
      rw [← htop, ← schurComplement_add_eliminated A B C D z.1 z.2]
      simp only [hbottom, map_zero, add_zero]
  · rintro ⟨hschur_inj, hschur_surj⟩
    constructor
    · intro z z' hzz'
      have htop : A z.1 + B z.2 = A z'.1 + B z'.2 := congrArg Prod.fst hzz'
      have hbottom : C z.1 + D z.2 = C z'.1 + D z'.2 := congrArg Prod.snd hzz'
      have hx : z.1 = z'.1 := hschur_inj <| by
        apply add_right_cancel (b := B (D.symm (C z.1 + D z.2)))
        calc
          schurComplement A B C D z.1 + B (D.symm (C z.1 + D z.2)) =
              A z.1 + B z.2 := schurComplement_add_eliminated A B C D z.1 z.2
          _ = A z'.1 + B z'.2 := htop
          _ = schurComplement A B C D z'.1 + B (D.symm (C z'.1 + D z'.2)) :=
            (schurComplement_add_eliminated A B C D z'.1 z'.2).symm
          _ = schurComplement A B C D z'.1 + B (D.symm (C z.1 + D z.2)) := by
            rw [hbottom]
      apply Prod.ext hx
      apply D.injective
      apply add_left_cancel (a := C z.1)
      calc
        C z.1 + D z.2 = C z'.1 + D z'.2 := hbottom
        _ = C z.1 + D z'.2 := by rw [hx]
    · intro uv
      obtain ⟨x, hx⟩ := hschur_surj (uv.1 - B (D.symm uv.2))
      let y : F := D.symm (uv.2 - C x)
      refine ⟨(x, y), ?_⟩
      apply Prod.ext
      · simp only [block_apply, y]
        rw [← schurComplement_add_eliminated A B C D x y, hx]
        simp only [y, D.apply_symm_apply]
        abel
      · change C x + D y = uv.2
        simp only [y, D.apply_symm_apply]
        abel

end

end LinearMap
