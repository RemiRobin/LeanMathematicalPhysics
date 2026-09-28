/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.MinMax
import Mathlib.Data.EReal.Operations

/-!
# Min--max levels and isometric subspaces

This file records the functoriality of the abstract min--max levels under linear isometric
embeddings.  It is the variational statement used to bound the levels of an ambient operator by
those of its restriction to a trial space.
-/

open scoped InnerProductSpace

namespace MinMax

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Translation by a finite real number is an order automorphism of `EReal`. -/
private noncomputable def erealAddOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + c
  invFun x := x - c
  left_inv x := by
    induction x <;> simp [← EReal.coe_add, ← EReal.coe_sub]
  right_inv x := by
    induction x <;> simp [← EReal.coe_add, ← EReal.coe_sub]
  map_rel_iff' := (EReal.addLECancellable_coe c).add_le_add_iff_right

/-- Mapping a trial subspace through a linear isometry does not increase its upper value when the
form on the source is obtained by restriction. -/
theorem subspaceUpperValue_map_linearIsometry_le (q : F → ℝ) (e : E →ₗᵢ[ℂ] F)
    (V : Submodule ℂ E) :
    subspaceUpperValue q (V.map e.toLinearMap) ≤ subspaceUpperValue (q ∘ e) V := by
  apply iSup_le
  rintro ⟨_, ⟨⟨x, hxV, rfl⟩, hxnorm⟩⟩
  simpa [Function.comp_apply] using
    coe_le_subspaceUpperValue (q ∘ e) V hxV (by simpa using hxnorm)

/-- A linear isometry identifies the unit sphere of a subspace with the unit sphere of its image,
so the corresponding upper values agree exactly. -/
theorem subspaceUpperValue_map_linearIsometry (q : F → ℝ) (e : E →ₗᵢ[ℂ] F)
    (V : Submodule ℂ E) :
    subspaceUpperValue q (V.map e.toLinearMap) = subspaceUpperValue (q ∘ e) V := by
  apply le_antisymm (subspaceUpperValue_map_linearIsometry_le q e V)
  apply iSup_le
  rintro ⟨x, hxV, hxnorm⟩
  simpa [Function.comp_apply] using
    coe_le_subspaceUpperValue q (V.map e.toLinearMap)
      (show e x ∈ V.map e.toLinearMap from ⟨x, hxV, rfl⟩) (by simpa using hxnorm)

/-- Restricting a form along a linear isometric embedding can only increase its min--max levels.

Equivalently, every finite-dimensional trial space in the source maps to a trial space of the same
dimension in the ambient space. -/
theorem level_le_level_comp_linearIsometry (q : F → ℝ) (e : E →ₗᵢ[ℂ] F) (j : ℕ) :
    level q j ≤ level (q ∘ e) j := by
  apply le_iInf
  rintro ⟨V, hV⟩
  refine (level_le_subspaceUpperValue q j (V.map e.toLinearMap) ?_).trans
    (subspaceUpperValue_map_linearIsometry q e V).le
  rw [← (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq]
  exact hV

/-- On a unit sphere, subtracting `eta * ‖x‖²` translates the subspace upper value by
`-eta`. -/
theorem subspaceUpperValue_sub_normSq (q : E → ℝ) (eta : ℝ) (V : Submodule ℂ E) :
    subspaceUpperValue (fun x ↦ q x - eta * ‖x‖ ^ 2) V =
      subspaceUpperValue q V - eta := by
  unfold subspaceUpperValue
  have hpoint : ∀ x : unitSphereIn V,
      ((q x.1 - eta * ‖x.1‖ ^ 2 : ℝ) : EReal) = (q x.1 : EReal) - eta := by
    intro x
    rw [x.property.2]
    simp [EReal.coe_sub]
  simp_rw [hpoint]
  exact (erealAddOrderIso (-eta)).map_iSup (fun x : unitSphereIn V ↦ (q x.1 : EReal)) |>.symm

/-- Subtracting a scalar multiple of the squared norm translates every min--max level by the
same scalar. -/
theorem level_sub_normSq (q : E → ℝ) (eta : ℝ) (j : ℕ) :
    level (fun x ↦ q x - eta * ‖x‖ ^ 2) j = level q j - eta := by
  unfold level
  simp_rw [subspaceUpperValue_sub_normSq q eta]
  exact (erealAddOrderIso (-eta)).map_iInf
    (fun V : {V : Submodule ℂ E // Module.finrank ℂ V = j + 1} ↦ subspaceUpperValue q V) |>.symm

end MinMax
