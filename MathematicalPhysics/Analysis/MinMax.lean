/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Abstract min--max levels

This file defines the variational levels

`inf_{dim V = j + 1} sup_{x ∈ V, ‖x‖ = 1} q(x)`

of a real-valued quadratic form `q`.  The values lie in `EReal`.  Consequently the definition
also behaves predictably when the ambient space contains no subspace of the requested dimension,
and its order lemmas require no auxiliary boundedness hypotheses.

The operator specialization uses `ContinuousLinearMap.reApplyInnerSelf`.  No compactness or
spectral assumptions are involved; identifying these levels with ordered eigenvalues is a
separate spectral theorem.
-/

open scoped InnerProductSpace

namespace MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Unit vectors lying in a linear subspace. -/
def unitSphereIn (V : Submodule ℂ E) := {x : E // x ∈ V ∧ ‖x‖ = 1}

/-- The supremum of a real-valued form on the unit sphere of `V`.

This is `⊥` when `V = ⊥`, in accordance with the complete-lattice convention for an empty
supremum. -/
noncomputable def subspaceUpperValue (q : E → ℝ) (V : Submodule ℂ E) : EReal :=
  ⨆ x : unitSphereIn V, (q x.1 : EReal)

/-- The `j`th min--max level of a real-valued form, indexed from zero.  Thus the competitors for
level `j` are the subspaces of dimension `j + 1`. -/
noncomputable def level (q : E → ℝ) (j : ℕ) : EReal :=
  ⨅ V : {V : Submodule ℂ E // Module.finrank ℂ V = j + 1}, subspaceUpperValue q V

/-- A value of the form at a unit vector is bounded by the upper variational value of every
subspace containing that vector. -/
theorem coe_le_subspaceUpperValue (q : E → ℝ) (V : Submodule ℂ E) {x : E}
    (hxV : x ∈ V) (hx : ‖x‖ = 1) :
    (q x : EReal) ≤ subspaceUpperValue q V := by
  exact le_iSup (fun z : unitSphereIn V ↦ (q z.1 : EReal)) ⟨x, hxV, hx⟩

/-- Pointwise comparison of forms implies comparison of their upper values on every fixed
subspace. -/
theorem subspaceUpperValue_mono {q r : E → ℝ} (hqr : ∀ x, q x ≤ r x)
    (V : Submodule ℂ E) :
    subspaceUpperValue q V ≤ subspaceUpperValue r V := by
  apply iSup_mono
  intro x
  exact EReal.coe_le_coe_iff.mpr (hqr x.1)

/-- Pointwise comparison of quadratic forms implies comparison of every min--max level. -/
theorem level_mono {q r : E → ℝ} (hqr : ∀ x, q x ≤ r x) (j : ℕ) :
    level q j ≤ level r j := by
  apply iInf_mono
  intro V
  exact subspaceUpperValue_mono hqr V

/-- Any particular `(j+1)`-dimensional trial subspace gives an upper bound on the `j`th
min--max level. -/
theorem level_le_subspaceUpperValue (q : E → ℝ) (j : ℕ) (V : Submodule ℂ E)
    (hV : Module.finrank ℂ V = j + 1) :
    level q j ≤ subspaceUpperValue q V := by
  exact iInf_le_of_le ⟨V, hV⟩ le_rfl

/-- The min--max levels of a bounded operator, defined through its real quadratic form. -/
noncomputable def operatorLevel (T : E →L[ℂ] E) (j : ℕ) : EReal :=
  level T.reApplyInnerSelf j

/-- A trial subspace bounds the corresponding operator min--max level from above. -/
theorem operatorLevel_le_subspaceUpperValue (T : E →L[ℂ] E) (j : ℕ)
    (V : Submodule ℂ E) (hV : Module.finrank ℂ V = j + 1) :
    operatorLevel T j ≤ subspaceUpperValue T.reApplyInnerSelf V :=
  level_le_subspaceUpperValue _ _ _ hV

/-- Operator order implies monotonicity of all min--max levels. -/
theorem operatorLevel_mono [CompleteSpace E] {T S : E →L[ℂ] E} (hTS : T ≤ S) (j : ℕ) :
    operatorLevel T j ≤ operatorLevel S j := by
  apply level_mono (j := j)
  intro x
  have hq := hTS.re_inner_nonneg_right x
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [sub_apply, inner_sub_right, map_sub] at hq
  rw [inner_re_symm x (S x), inner_re_symm x (T x)] at hq
  linarith

end MinMax
