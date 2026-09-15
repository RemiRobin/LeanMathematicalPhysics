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

/-! ### A continuous `𝕜`-linear map commutes with the real scalar action

`map_smul` only fires for the ring a map is bundled over.  With `IsScalarTower ℝ 𝕜 _` on both
sides the real action is the restriction of the `𝕜`-action, so a `𝕜`-linear map is `ℝ`-linear
too.  Mathlib has no direct rewrite for this, and every file in this development used to
open-code `RCLike.real_smul_eq_coe_smul` for it. -/

section RealSmul

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] [NormedSpace ℝ X₂]
  [IsScalarTower ℝ 𝕜 X₂]

/-- A continuous `𝕜`-linear map commutes with the real scalar action. -/
theorem ContinuousLinearMap.map_real_smul (ι : X₁ →L[𝕜] X₂) (r : ℝ) (v : X₁) :
    ι (r • v) = r • ι v := by
  have e : ι ((r : 𝕜) • v) = (r : 𝕜) • ι v := by simp
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r v, e,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜) r (ι v)]

/-- The combination actually needed: `ι` applied to `r • u - v`. -/
theorem ContinuousLinearMap.map_real_smul_sub (ι : X₁ →L[𝕜] X₂) (r : ℝ) (u v : X₁) :
    ι (r • u - v) = r • ι u - ι v := by
  have e : ι (r • u - v) = ι (r • u) - ι v := by simp
  rw [e, ContinuousLinearMap.map_real_smul]

end RealSmul
