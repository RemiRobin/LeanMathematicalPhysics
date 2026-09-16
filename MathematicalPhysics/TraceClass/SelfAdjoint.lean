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

`TraceClass/Jordan.lean` gives `𝓢¹(H)` a `StarAddMonoid` instance and the isometry
`TraceClassOp.norm_star`.  This file records the two facts that turn that into the input
Mathlib's `selfAdjoint` wants:

* `TraceClassOp.star_smul_complex` — conjugate linearity, `(c • T)⋆ = c̅ T⋆`, i.e.
  `StarModule ℂ (TraceClassOp H)`, and hence `StarModule ℝ (TraceClassOp H)` since `ℝ` has
  trivial star;
* the `NormedStarGroup (TraceClassOp H)` instance, from `TraceClassOp.norm_star`.

With both in place Mathlib supplies `NormedSpace ℝ (selfAdjoint (TraceClassOp H))` for free,
and `TraceClassOp.instCompleteSpaceSelfAdjoint` below adds completeness: `star` is isometric,
so `{x | x⋆ = x}` is closed in a complete space.

## Main definitions

* `SelfAdjointTraceClass H` — `𝓢¹_sa(H) = selfAdjoint (TraceClassOp H)`, a real Banach space.
* `SelfAdjointTraceClass.inclCLM` — the isometric inclusion `𝓢¹_sa(H) →L[ℝ] 𝓢¹(H)`.
* `TraceClassOp.realPartSa`, `TraceClassOp.imagPartSa` — the Cartesian decomposition as
  `ℝ`-linear maps into `𝓢¹_sa(H)`.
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

/-! ### `star` is conjugate linear and isometric -/

/-- **`(c T)⋆ = c̅ T⋆`**: the adjoint is conjugate linear on `𝓢¹(H)`.  `Jordan.lean` gives only
the additive structure; this is the missing half, and it is what Mathlib's `selfAdjoint` needs
to be a module. -/
theorem star_smul_complex (c : ℂ) (T : TraceClassOp H) :
    star (c • T) = (starRingEnd ℂ) c • star T :=
  toCLM_injective <| by
    rw [toCLM_star, toCLM_smul, toCLM_smul, toCLM_star, star_smul]
    rfl

/-- `𝓢¹(H)` is a **star module over `ℂ`**: this is `star_smul_complex`. -/
instance : StarModule ℂ (TraceClassOp H) := ⟨star_smul_complex⟩

/-- `𝓢¹(H)` is a **star module over `ℝ`**, where `star` acts trivially on scalars.  This is the
instance `selfAdjoint (TraceClassOp H)` needs to carry a real vector space structure. -/
instance : StarModule ℝ (TraceClassOp H) :=
  ⟨fun r T => toCLM_injective <| by
    rw [toCLM_star, toCLM_real_smul, toCLM_real_smul, toCLM_star, star_smul]⟩

/-- `𝓢¹(H)` is a **normed star group**: `TraceClassOp.norm_star` says `star` is isometric. -/
instance : NormedStarGroup (TraceClassOp H) := ⟨fun T => (norm_star T).le⟩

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

/-- The **real part** of `T ∈ 𝓢¹(H)`, as an `ℝ`-linear map into `𝓢¹_sa(H)`.

With the `StarModule ℂ (TraceClassOp H)` instance above this is exactly Mathlib's `ℜ`, so
nothing has to be reproved; `val_realPartSa` identifies it with `TraceClassOp.realPart` of
`Jordan.lean`. -/
noncomputable def realPartSa : TraceClassOp H →ₗ[ℝ] SelfAdjointTraceClass H := _root_.realPart

/-- The **imaginary part** of `T ∈ 𝓢¹(H)`, as an `ℝ`-linear map into `𝓢¹_sa(H)`; Mathlib's
`ℑ`, identified with `TraceClassOp.imagPart` by `val_imagPartSa`. -/
noncomputable def imagPartSa : TraceClassOp H →ₗ[ℝ] SelfAdjointTraceClass H :=
  _root_.imaginaryPart

@[simp] theorem val_realPartSa (T : TraceClassOp H) :
    (realPartSa T : TraceClassOp H) = T.realPart := by
  rw [realPartSa, realPart_apply_coe, TraceClassOp.realPart,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num

@[simp] theorem val_imagPartSa (T : TraceClassOp H) :
    (imagPartSa T : TraceClassOp H) = T.imagPart := by
  rw [imagPartSa, imaginaryPart_apply_coe, TraceClassOp.imagPart,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (((2 : ℝ))⁻¹), smul_smul]
  congr 1
  push_cast
  rw [mul_inv, Complex.inv_I]
  ring

/-- **`T = A + i B`** with `A, B ∈ 𝓢¹_sa(H)`, the Cartesian decomposition read in the real
subspace. -/
theorem realPartSa_add_I_smul_imagPartSa (T : TraceClassOp H) :
    (realPartSa T : TraceClassOp H) + Complex.I • (imagPartSa T : TraceClassOp H) = T := by
  rw [val_realPartSa, val_imagPartSa]
  exact realPart_add_I_smul_imagPart T

theorem norm_realPartSa_le (T : TraceClassOp H) : ‖realPartSa T‖ ≤ ‖T‖ := by
  have h : ‖realPartSa T‖ = ‖(realPartSa T : TraceClassOp H)‖ := rfl
  rw [h, val_realPartSa]
  exact norm_realPart_le T

theorem norm_imagPartSa_le (T : TraceClassOp H) : ‖imagPartSa T‖ ≤ ‖T‖ := by
  have h : ‖imagPartSa T‖ = ‖(imagPartSa T : TraceClassOp H)‖ := rfl
  rw [h, val_imagPartSa]
  exact norm_imagPart_le T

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
