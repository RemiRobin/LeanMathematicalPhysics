/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Jordan
import MathematicalPhysics.TraceClass.Sandwich

/-!
# `𝓢¹_sa(H)`: the self-adjoint trace-class operators as a real Banach space

Gondolf–Möbus–Rouzé work throughout on `𝓣_{1,sa}`, the **real** Banach space of self-adjoint
trace-class operators, and that choice is load bearing rather than cosmetic.  A positivity
preserving `Φ` with `‖Φ x‖₁ ≤ c ‖x‖₁` on the positive cone satisfies the *same* bound on every
self-adjoint `x`, because the Jordan decomposition `x = x₊ - x₋` is norm-additive:
`‖x‖₁ = ‖x₊‖₁ + ‖x₋‖₁`.  On general complex `x` the Cartesian decomposition `x = A + i B`
costs a factor `2` instead, and — see the docstring of
`MathematicalPhysics.QuantumSemigroup.Contraction` — that factor is a genuine feature of mere
positivity, repairable only by assuming 2-positivity.

A resolvent bound `‖R(λ)‖ ≤ M (λ - ω)⁻¹` with `M = 2` is useless for Lumer–Phillips: unlike a
free parameter, `ω` cannot absorb it, since `2/(λ-ω) ≤ 1/(λ-ω')` forces `ω' ≥ (λ+ω)/2`, which
diverges with `λ`.  So the real self-adjoint space is where the generation theorem has to live.

## The star structure on `𝓢¹(H)`

The whole `star` structure on `𝓢¹(H)` lives in `TraceClass/Jordan.lean`: the `StarAddMonoid`
instance, the isometry `TraceClassOp.norm_star`, conjugate linearity
`TraceClassOp.star_smul_complex` and the `StarModule ℂ`, `StarModule ℝ` and `NormedStarGroup`
instances it yields.  With those Mathlib supplies `NormedSpace ℝ (selfAdjoint (TraceClassOp H))`
for free, and `TraceClassOp.instCompleteSpaceSelfAdjoint` below adds completeness: `star` is
isometric, so `{x | x⋆ = x}` is closed in a complete space.

## Main definitions

* `SelfAdjointTraceClass H` — `𝓢¹_sa(H) = selfAdjoint (TraceClassOp H)`, a real Banach space.
* `SelfAdjointTraceClass.inclCLM` — the isometric inclusion `𝓢¹_sa(H) →L[ℝ] 𝓢¹(H)`.
* `TraceClassOp.restrictSa` — the restriction of a star-commuting `Φ` to `𝓢¹_sa(H)`, as an
  `ℝ`-linear bounded operator.

## Main results

* **`TraceClassOp.norm_apply_le_mul_of_isSelfAdjoint`** — the headline.  If
  `‖Φ x‖₁ ≤ c ‖x‖₁` for every *positive* `x`, then the same bound holds for every
  *self-adjoint* `x`, **with the same constant**.  Positivity preservation is not even needed:
  the only input is the norm bound on the cone plus `‖x‖₁ = ‖x₊‖₁ + ‖x₋‖₁`.
* `TraceClassOp.norm_restrictSa_le` — the same, read off the bundled restriction.
* `TraceClassOp.star_sandwich_star` — the sandwich `x ↦ V x V⋆` commutes with `star`, so it
  restricts to `𝓢¹_sa(H)`.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceClassOp

/-! ### The real Banach space `𝓢¹_sa(H)` -/

/-- **`𝓢¹_sa(H)`, the self-adjoint trace-class operators.**  This is the space on which
Gondolf–Möbus–Rouzé's Theorem 3.1 is stated: a *real* Banach space, on which a positivity
preserving map obeys the sharp bound `‖Φ x‖₁ ≤ c ‖x‖₁` of
`TraceClassOp.norm_apply_le_mul_of_isSelfAdjoint`. -/
abbrev _root_.SelfAdjointTraceClass (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Type _ :=
  selfAdjoint (TraceClassOp H)

/-- The self-adjoint elements form a **closed** subset of `𝓢¹(H)`: `star` is isometric, hence
continuous, and `{x | x⋆ = x}` is the equaliser of two continuous maps. -/
theorem isClosed_setOf_isSelfAdjoint :
    IsClosed {T : TraceClassOp H | IsSelfAdjoint T} :=
  isClosed_eq continuous_star continuous_id

/-- **`𝓢¹_sa(H)` is complete.**  A closed subgroup of a Banach space is a Banach space. -/
instance instCompleteSpaceSelfAdjoint : CompleteSpace (SelfAdjointTraceClass H) :=
  (isClosed_setOf_isSelfAdjoint (H := H)).completeSpace_coe

end TraceClassOp

namespace SelfAdjointTraceClass

/-- The underlying trace-class operator of `x ∈ 𝓢¹_sa(H)` is self-adjoint, as an operator. -/
theorem isSelfAdjoint_toCLM (x : SelfAdjointTraceClass H) :
    IsSelfAdjoint (x : TraceClassOp H).toCLM := by
  have h : star (x : TraceClassOp H) = (x : TraceClassOp H) := x.2
  have := congrArg TraceClassOp.toCLM h
  rwa [TraceClassOp.toCLM_star] at this

/-- The **isometric inclusion** `𝓢¹_sa(H) →L[ℝ] 𝓢¹(H)`.  The norm on the subtype is the
restricted trace norm, so this is an isometry on the nose. -/
def inclCLM : SelfAdjointTraceClass H →L[ℝ] TraceClassOp H where
  toFun x := (x : TraceClassOp H)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val

@[simp] theorem inclCLM_apply (x : SelfAdjointTraceClass H) :
    inclCLM x = (x : TraceClassOp H) := rfl

/-- `‖x‖` on `𝓢¹_sa(H)` *is* the trace norm of the underlying operator. -/
theorem norm_inclCLM (x : SelfAdjointTraceClass H) : ‖inclCLM x‖ = ‖x‖ := rfl

theorem isometry_inclCLM : Isometry (inclCLM : SelfAdjointTraceClass H → TraceClassOp H) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- Elements of `𝓢¹_sa(H)` are determined by the underlying operator. -/
theorem ext_toCLM {x y : SelfAdjointTraceClass H}
    (h : (x : TraceClassOp H).toCLM = (y : TraceClassOp H).toCLM) : x = y :=
  Subtype.ext (TraceClassOp.toCLM_injective h)

end SelfAdjointTraceClass

namespace TraceClassOp

/-! ### The Cartesian decomposition, landing in `𝓢¹_sa(H)` -/

/-! Nothing is needed here: with the `StarModule ℂ (TraceClassOp H)` instance of
`TraceClass/Jordan.lean`, Mathlib's `ℜ`/`ℑ` (`realPart`, `imaginaryPart`) are already
`ℝ`-linear maps `𝓢¹(H) →ₗ[ℝ] 𝓢¹_sa(H)`, decomposing `T = ℜ T + i ℑ T`
(`realPart_add_I_smul_imaginaryPart`), and `TraceClassOp.norm_realPart_le` /
`TraceClassOp.norm_imagPart_le` give `‖ℜ T‖₁, ‖ℑ T‖₁ ≤ ‖T‖₁` — the norm on the subtype being
the restricted trace norm. -/

/-! ### The sharp bound on self-adjoint elements -/

/-- **The point of this file.**  A map obeying `‖Φ x‖₁ ≤ c ‖x‖₁` on the *positive cone* obeys
it on every *self-adjoint* element, **with the same constant `c`**.

`x = x₊ - x₋` with both parts positive, and — this is what makes the constant sharp —
`‖x‖₁ = ‖x₊‖₁ + ‖x₋‖₁` exactly (`norm_eq_norm_posPart_add_norm_negPart`), so the triangle
inequality loses nothing:

`‖Φ x‖₁ ≤ ‖Φ x₊‖₁ + ‖Φ x₋‖₁ ≤ c(‖x₊‖₁ + ‖x₋‖₁) = c ‖x‖₁`.

Note that **positivity preservation of `Φ` is not used**; it is implicit in the hypothesis
`hc`, which is only ever verifiable through it.  On general complex `x` the same argument via
`x = A + i B` costs a factor `2` and cannot do better. -/
theorem norm_apply_le_mul_of_isSelfAdjoint {Φ : TraceClassOp H →L[ℂ] TraceClassOp H} {c : ℝ}
    (hc : ∀ y : TraceClassOp H, 0 ≤ y.toCLM → ‖Φ y‖ ≤ c * ‖y‖)
    {x : TraceClassOp H} (hx : IsSelfAdjoint x.toCLM) : ‖Φ x‖ ≤ c * ‖x‖ := by
  have hsplit : Φ x.posPart - Φ x.negPart = Φ x := by
    have e : Φ (x.posPart - x.negPart) = Φ x.posPart - Φ x.negPart := by simp
    rw [← e, posPart_sub_negPart hx]
  calc ‖Φ x‖ = ‖Φ x.posPart - Φ x.negPart‖ := by rw [hsplit]
    _ ≤ ‖Φ x.posPart‖ + ‖Φ x.negPart‖ := norm_sub_le _ _
    _ ≤ c * ‖x.posPart‖ + c * ‖x.negPart‖ :=
        add_le_add (hc _ (nonneg_posPart x)) (hc _ (nonneg_negPart x))
    _ = c * (‖x.posPart‖ + ‖x.negPart‖) := by ring
    _ = c * ‖x‖ := by rw [← norm_eq_norm_posPart_add_norm_negPart hx]

/-! ### Restricting a star-commuting map to `𝓢¹_sa(H)` -/

/-- A map commuting with `star` sends self-adjoint elements to self-adjoint elements. -/
theorem isSelfAdjoint_apply_of_star_comm {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΦ : ∀ y : TraceClassOp H, Φ (star y) = star (Φ y)) {x : TraceClassOp H}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (Φ x) := by
  have := hΦ x
  rwa [hx.star_eq, eq_comm] at this

/-- A `ℂ`-linear operator on `𝓢¹(H)` is a fortiori `ℝ`-linear, the real action being the
restriction of the complex one. -/
theorem map_real_smul (Φ : TraceClassOp H →L[ℂ] TraceClassOp H) (r : ℝ) (y : TraceClassOp H) :
    Φ (r • y) = r • Φ y := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r y, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r (Φ y)]

/-- **The restriction of `Φ` to `𝓢¹_sa(H)`**, as an `ℝ`-linear bounded operator, for a `Φ`
that commutes with `star`.  The norm bound is inherited from `Φ` because the inclusion is
isometric. -/
noncomputable def restrictSa (Φ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (hΦ : ∀ y : TraceClassOp H, Φ (star y) = star (Φ y)) :
    SelfAdjointTraceClass H →L[ℝ] SelfAdjointTraceClass H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨Φ (x : TraceClassOp H),
        isSelfAdjoint_apply_of_star_comm hΦ (x.2 : star (x : TraceClassOp H) = _)⟩
      map_add' := fun x y => Subtype.ext (by
        change Φ ((x : TraceClassOp H) + (y : TraceClassOp H)) = _
        rw [map_add]; rfl)
      map_smul' := fun r x => Subtype.ext (by
        simp only [RingHom.id_apply, selfAdjoint.val_smul]
        exact map_real_smul Φ r (x : TraceClassOp H)) }
    ‖Φ‖ (fun x => Φ.le_opNorm (x : TraceClassOp H))

@[simp] theorem val_restrictSa (Φ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (hΦ : ∀ y : TraceClassOp H, Φ (star y) = star (Φ y)) (x : SelfAdjointTraceClass H) :
    (restrictSa Φ hΦ x : TraceClassOp H) = Φ (x : TraceClassOp H) := rfl

/-- **The sharp bound, bundled**: the restriction of `Φ` to `𝓢¹_sa(H)` is bounded by `c` as
soon as `Φ` is bounded by `c` on the positive cone. -/
theorem norm_restrictSa_le {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΦ : ∀ y : TraceClassOp H, Φ (star y) = star (Φ y)) {c : ℝ}
    (hc : ∀ y : TraceClassOp H, 0 ≤ y.toCLM → ‖Φ y‖ ≤ c * ‖y‖) (x : SelfAdjointTraceClass H) :
    ‖restrictSa Φ hΦ x‖ ≤ c * ‖x‖ :=
  norm_apply_le_mul_of_isSelfAdjoint hc (SelfAdjointTraceClass.isSelfAdjoint_toCLM x)

/-! ### The sandwich `x ↦ V x V⋆` commutes with `star` -/

/-- **`(V x V⋆)⋆ = V x⋆ V⋆`.**  So the symmetric sandwich restricts to `𝓢¹_sa(H)`; this is the
shape every GKSL jump term and every Sobolev weight takes. -/
theorem star_sandwich_star (V : H →L[ℂ] H) (x : TraceClassOp H) :
    sandwich V (star V) (star x) = star (sandwich V (star V) x) :=
  toCLM_injective <| by
    rw [toCLM_sandwich, toCLM_star, toCLM_star, toCLM_sandwich, star_mul, star_mul, star_star,
      mul_assoc]

end TraceClassOp
