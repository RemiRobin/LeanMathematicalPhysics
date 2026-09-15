/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.RCLike.Basic

/-!
# `E →L[𝕜] E` is a normed `ℝ`-algebra, uniformly in `RCLike 𝕜`

Mathlib supplies `NormedAlgebra ℝ (E →L[𝕜] E)` for each *concrete* scalar field — through
`NormedAlgebra.complexToReal` when `𝕜 = ℂ`, and `ContinuousLinearMap.toNormedAlgebra` when
`𝕜 = ℝ`.  What it does not supply is an instance that fires for an **abstract** `[RCLike 𝕜]`,
which is the setting this development works in; there, only `Algebra ℝ (E →L[𝕜] E)`
(`ContinuousLinearMap.algebra`) and `NormedSpace ℝ (E →L[𝕜] E)` are available separately, and
instance search does not combine them.

The gap is load-bearing for semigroup theory.  Without the instance, none of
`hasDerivAt_exp_smul_const` (with *real* time), `HasDerivAt.mul` for operator-valued paths, or
`Commute.exp_right` applies to `E →L[𝕜] E`, and one is forced into awkward detours through
`RCLike.ofRealCLM`.  With it, all three work directly.

The instance is definitionally compatible with the `Module ℝ (E →L[𝕜] E)` already in scope —
see `normedAlgebraReal_toModule` — and, for `𝕜 = ℂ` and `𝕜 = ℝ`, with Mathlib's own instances,
so it introduces no diamond.

Upstreaming this therefore means adding the `RCLike`-polymorphic instance, not a wholly missing
one — a smaller contribution than it first appears.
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
