/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.RCLike.Basic

/-!
# A missing instance: `E →L[𝕜] E` is a normed `ℝ`-algebra

Mathlib gives the operator algebra `E →L[𝕜] E` an `Algebra ℝ` structure
(`ContinuousLinearMap.algebra`, via the `ℝ`-module structure on `E`) and a `NormedSpace ℝ`
structure, but never combines them into a `NormedAlgebra ℝ` instance.

That omission is load-bearing for semigroup theory.  Without it, none of
`hasDerivAt_exp_smul_const` (with *real* time), `HasDerivAt.mul` for operator-valued paths, or
`Commute.exp_right` applies to `E →L[𝕜] E`, and one is forced into awkward detours through
`RCLike.ofRealCLM`.  With it, all three work directly.

The instance is definitionally compatible with the `Module ℝ (E →L[𝕜] E)` already in scope —
see `normedAlgebraReal_toModule` — so it introduces no diamond.

This file is a candidate for upstreaming to Mathlib on its own.
-/

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The operator algebra `E →L[𝕜] E` is a normed algebra over `ℝ`. -/
noncomputable instance ContinuousLinearMap.normedAlgebraReal :
    NormedAlgebra ℝ (E →L[𝕜] E) :=
  { ContinuousLinearMap.algebra with norm_smul_le := norm_smul_le }

/-- The new instance agrees definitionally with the `ℝ`-module structure Mathlib already puts
on `E →L[𝕜] E`; in particular there is no diamond. -/
example : (ContinuousLinearMap.normedAlgebraReal (𝕜 := 𝕜) (E := E)).toAlgebra.toModule
    = (inferInstance : Module ℝ (E →L[𝕜] E)) := rfl
