/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Strongly continuous one-parameter semigroups (`C₀`-semigroups)

This file introduces `C₀`-semigroups of bounded operators on a Banach space and their
infinitesimal generators.  Nothing of this exists in Mathlib as of Lean v4.33.

## Main definitions

* `C0Semigroup 𝕜 E` : a strongly continuous one-parameter semigroup of bounded operators
  on `E`.
* `C0Semigroup.HasGeneratorAt T x y` : the orbit `t ↦ T t x` is right-differentiable at
  `0` with derivative `y`.
* `C0Semigroup.generator T` : the infinitesimal generator, an *unbounded* operator packaged
  as a `LinearPMap` (a linear map defined only on a submodule).

## Implementation notes

The semigroup is indexed by all of `ℝ`, with the algebraic axioms imposed only for
nonnegative times; the values at negative times are unconstrained junk.  Indexing by `ℝ≥0`
would be algebraically tidier (a `C₀`-semigroup is exactly a monoid hom `(ℝ≥0, +) →* (E →L[𝕜] E, *)`
that is strongly continuous), but `ℝ≥0` is not a normed field, so none of Mathlib's calculus
API (`HasDerivAt`, `deriv`, …) applies to functions out of it.  Indexing by `ℝ` keeps the
door open to `HasDerivWithinAt _ _ (Set.Ici 0)`.
-/

open Filter Topology Set

/-- A **strongly continuous one-parameter semigroup**, or `C₀`-semigroup, of bounded
operators on `E`: a family `T t` of bounded operators, defined for `t ≥ 0`, with
`T 0 = 1`, `T (s + t) = T s ∘ T t`, and such that every orbit `t ↦ T t x` is continuous
at `t = 0` from the right.

## Why the time parameter is `ℝ`, and what happens at negative times

Mathematically a `C₀`-semigroup is a map on `[0, ∞)`.  It is stored here as a map on all of
`ℝ` because Mathlib's derivatives and integrals require a domain that is a normed *field*, and
`[0, ∞)` is not one: every analytic statement about orbits would otherwise have to be made
about an extension to `ℝ` anyway.

The three semigroup laws only constrain `t ≥ 0`.  Left there, the values at negative times
would be arbitrary, and two semigroups agreeing at every `t ≥ 0` could still be unequal as
terms — so "the generator determines the semigroup" could not be stated as `T = S`.  The
field `map_neg'` fixes the convention `T t = 1` for `t < 0`.  It carries no mathematics; it is
what makes `C0Semigroup.ext` true, and hence makes the structure equivalent to "a map on
`[0, ∞)` satisfying the laws". -/
structure C0Semigroup (𝕜 : Type*) (E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] where
  /-- The underlying family of operators. -/
  toFun : ℝ → (E →L[𝕜] E)
  /-- The operator at time `0` is the identity. -/
  map_zero' : toFun 0 = 1
  /-- The semigroup law, for nonnegative times. -/
  map_add' : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → toFun (s + t) = (toFun s).comp (toFun t)
  /-- Strong continuity at `0` from the right. -/
  tendsto_zero' : ∀ x : E, Tendsto (fun t : ℝ => toFun t x) (𝓝[≥] (0 : ℝ)) (𝓝 x)
  /-- The normalising convention at negative times; see the structure's docstring. -/
  map_neg' : ∀ ⦃t : ℝ⦄, t < 0 → toFun t = 1

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance : FunLike (C0Semigroup 𝕜 E) ℝ (E →L[𝕜] E) where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

variable (T : C0Semigroup 𝕜 E)

@[simp] lemma map_zero : T 0 = 1 := T.map_zero'

lemma map_neg {t : ℝ} (ht : t < 0) : T t = 1 := T.map_neg' ht

/-- `T t = T (max t 0)`: a semigroup only ever sees the non-negative part of its argument. -/
lemma apply_max (t : ℝ) : T t = T (max t 0) := by
  rcases le_or_gt 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h.le, T.map_neg h, T.map_zero]

/-- **Extensionality**: two semigroups agreeing at all non-negative times are equal. -/
@[ext] theorem ext {T S : C0Semigroup 𝕜 E} (h : ∀ t : ℝ, 0 ≤ t → T t = S t) : T = S := by
  apply DFunLike.coe_injective
  funext t
  rcases le_or_gt 0 t with ht | ht
  · exact h t ht
  · rw [T.map_neg ht, S.map_neg ht]

lemma map_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T (s + t) = (T s).comp (T t) :=
  T.map_add' hs ht

lemma tendsto_zero (x : E) : Tendsto (fun t : ℝ => T t x) (𝓝[≥] (0 : ℝ)) (𝓝 x) :=
  T.tendsto_zero' x

@[simp] lemma apply_zero (x : E) : T 0 x = x := by simp

lemma apply_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) : T (s + t) x = T s (T t x) := by
  rw [T.map_add hs ht]; rfl


/-- The semigroup law in multiplicative form: multiplication on `E →L[𝕜] E` is composition. -/
lemma map_add_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : T (s + t) = T s * T t :=
  T.map_add hs ht

/-- Iterating a single time step: `T (n * t) = (T t) ^ n`. -/
lemma map_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : T ((n : ℝ) * t) = (T t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℝ) * t = (n : ℝ) * t + t := by push_cast; ring
      rw [hcast, T.map_add_mul (mul_nonneg (Nat.cast_nonneg n) ht) ht, ih, pow_succ]

/-- Operators of a `C₀`-semigroup at nonnegative times commute with each other. -/
lemma comp_comm {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : (T s).comp (T t) = (T t).comp (T s) := by
  rw [← T.map_add hs ht, ← T.map_add ht hs, add_comm]


/-! ### The infinitesimal generator

The generator of a `C₀`-semigroup is in general an *unbounded* operator: it is only defined
on the subspace of vectors whose orbit is right-differentiable at `0`.  Mathlib's type for
such an operator is `LinearPMap` (`E →ₗ.[𝕜] E`), a bundled pair of a submodule and a linear
map on it.
-/

section Generator

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- `T.HasGeneratorAt x y` means that the orbit `t ↦ T t x` is right-differentiable at
`t = 0` with derivative `y`; that is, `x` lies in the domain of the generator `A` of `T`
and `A x = y`. -/
def HasGeneratorAt (T : C0Semigroup 𝕜 E) (x y : E) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (T t x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y)

variable {T}

omit [IsScalarTower ℝ 𝕜 E] in
/-- The generator is well defined: a vector has at most one derivative at `0`. -/
lemma HasGeneratorAt.unique {x y y' : E} (h : T.HasGeneratorAt x y)
    (h' : T.HasGeneratorAt x y') : y = y' :=
  tendsto_nhds_unique h h'

omit [IsScalarTower ℝ 𝕜 E] in
lemma HasGeneratorAt.add {x x' y y' : E} (h : T.HasGeneratorAt x y)
    (h' : T.HasGeneratorAt x' y') : T.HasGeneratorAt (x + x') (y + y') := by
  refine (Filter.Tendsto.add h h').congr fun t => ?_
  rw [← smul_add, (T t).map_add]
  congr 1
  abel

lemma HasGeneratorAt.const_smul {x y : E} (h : T.HasGeneratorAt x y) (c : 𝕜) :
    T.HasGeneratorAt (c • x) (c • y) := by
  refine (Filter.Tendsto.const_smul h c).congr fun t => ?_
  rw [(T t).map_smul, ← smul_sub, smul_comm]

variable (T)

omit [IsScalarTower ℝ 𝕜 E] in
lemma hasGeneratorAt_zero : T.HasGeneratorAt 0 0 := by
  simp only [HasGeneratorAt, ContinuousLinearMap.map_zero, sub_zero, smul_zero]
  exact tendsto_const_nhds

/-- The domain of the infinitesimal generator: the vectors whose orbit is
right-differentiable at `0`. -/
def genDomain (T : C0Semigroup 𝕜 E) : Submodule 𝕜 E where
  carrier := {x | ∃ y, T.HasGeneratorAt x y}
  zero_mem' := ⟨0, T.hasGeneratorAt_zero⟩
  add_mem' := fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', hy.add hy'⟩
  smul_mem' := fun c _ ⟨y, hy⟩ => ⟨c • y, hy.const_smul c⟩

@[simp] lemma mem_genDomain {x : E} : x ∈ T.genDomain ↔ ∃ y, T.HasGeneratorAt x y := Iff.rfl

lemma exists_hasGeneratorAt (x : T.genDomain) : ∃ y, T.HasGeneratorAt (x : E) y := x.2

/-- The **infinitesimal generator** of a `C₀`-semigroup, as an unbounded operator: a linear
map defined on the submodule `T.genDomain`. -/
noncomputable def generator (T : C0Semigroup 𝕜 E) : E →ₗ.[𝕜] E where
  domain := T.genDomain
  toFun :=
    { toFun := fun x => Classical.choose (T.exists_hasGeneratorAt x)
      map_add' := fun x x' => by
        refine HasGeneratorAt.unique (Classical.choose_spec (T.exists_hasGeneratorAt (x + x'))) ?_
        exact (Classical.choose_spec (T.exists_hasGeneratorAt x)).add
          (Classical.choose_spec (T.exists_hasGeneratorAt x'))
      map_smul' := fun c x => by
        refine HasGeneratorAt.unique (Classical.choose_spec (T.exists_hasGeneratorAt (c • x))) ?_
        exact (Classical.choose_spec (T.exists_hasGeneratorAt x)).const_smul c }

@[simp] lemma generator_domain : (T.generator).domain = T.genDomain := rfl

/-- The defining property of the generator: `t ↦ T t x` is right-differentiable at `0`
with derivative `A x`. -/
lemma hasGeneratorAt_generator (x : T.genDomain) :
    T.HasGeneratorAt (x : E) (T.generator x) :=
  Classical.choose_spec (T.exists_hasGeneratorAt x)

/-- The generator is characterised by its defining property. -/
lemma generator_eq {x : T.genDomain} {y : E} (h : T.HasGeneratorAt (x : E) y) :
    T.generator x = y :=
  (T.hasGeneratorAt_generator x).unique h

/-! ### Vanishing along an orbit -/

/-- **The limit step of Rule C.**  If a bounded operator `K` kills `Γ_r z` for every `r` in a
right-neighbourhood of `0`, and the orbit of `z` is right-differentiable at `0` with
derivative `y`, then `K y = 0`. -/
theorem eq_zero_of_hasGeneratorAt {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    {Kop : E →L[𝕜] F} {Γ : C0Semigroup 𝕜 E} {z y : E}
    (hg : Γ.HasGeneratorAt z y) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ r : ℝ, 0 ≤ r → r ≤ ε → Kop (Γ r z) = 0) : Kop y = 0 := by
  have hz : Kop z = 0 := by simpa using h 0 le_rfl hε.le
  have h1 : Tendsto (fun r : ℝ => Kop (r⁻¹ • (Γ r z - z))) (𝓝[>] (0 : ℝ)) (𝓝 (Kop y)) :=
    (Kop.continuous.tendsto y).comp hg
  have h2 : Tendsto (fun r : ℝ => Kop (r⁻¹ • (Γ r z - z))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : F)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hε)] with r hr1 hr2
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, h r (le_of_lt hr1) hr2.le, hz, sub_zero,
      smul_zero]
  exact tendsto_nhds_unique h1 h2

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- **The limit step at the end of Rule B.**  If `K` kills `Γ_r z` for every `r` in a
punctured right-neighbourhood of `0`, then it kills `z`: strong continuity of `Γ` at `0`. -/
theorem eq_zero_of_tendsto_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Kop : E →L[𝕜] F} {Γ : C0Semigroup 𝕜 E} {z : E}
    {ε : ℝ} (hε : 0 < ε) (h : ∀ r : ℝ, 0 < r → r ≤ ε → Kop (Γ r z) = 0) : Kop z = 0 := by
  have hnw : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono _ Set.Ioi_subset_Ici_self
  have h1 : Tendsto (fun r : ℝ => Kop (Γ r z)) (𝓝[>] (0 : ℝ)) (𝓝 (Kop z)) :=
    (Kop.continuous.tendsto z).comp ((Γ.tendsto_zero z).mono_left hnw)
  have h2 : Tendsto (fun r : ℝ => Kop (Γ r z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : F)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hε)] with r hr1 hr2
    exact (h r hr1 hr2.le).symm
  exact tendsto_nhds_unique h1 h2

end Generator

/-! ### Transport along a linear isometry equivalence -/

section Congr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A `C₀`-semigroup transported along a linear isometry equivalence.** -/
noncomputable def congr (e : E ≃ₗᵢ[𝕜] F) (T : C0Semigroup 𝕜 E) : C0Semigroup 𝕜 F where
  toFun t := (e.toLinearIsometry.toContinuousLinearMap).comp
    ((T t).comp (e.symm.toLinearIsometry.toContinuousLinearMap))
  map_zero' := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp [T.map_zero]
  map_add' s t hs ht := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [T.apply_add hs ht, e.symm_apply_apply]
  tendsto_zero' y := by
    have h := (e.continuous.tendsto (e.symm y)).comp (T.tendsto_zero (e.symm y))
    simpa [Function.comp_def] using h
  map_neg' t ht := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp [T.map_neg ht]

@[simp] theorem congr_apply (e : E ≃ₗᵢ[𝕜] F) (T : C0Semigroup 𝕜 E) (t : ℝ) (y : F) :
    congr e T t y = e (T t (e.symm y)) := rfl

theorem norm_congr_apply_le (e : E ≃ₗᵢ[𝕜] F) (T : C0Semigroup 𝕜 E) (t : ℝ) :
    ‖congr e T t‖ ≤ ‖T t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [congr_apply, e.norm_map, ← e.symm.norm_map y]
  exact (T t).le_opNorm _

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- The generator transports along the isometry. -/
theorem HasGeneratorAt.congr {T : C0Semigroup 𝕜 E} {x y : E} (h : T.HasGeneratorAt x y)
    (e : E ≃ₗᵢ[𝕜] F) : (C0Semigroup.congr e T).HasGeneratorAt (e x) (e y) := by
  have h' := (e.continuous.tendsto y).comp h
  refine h'.congr fun t => ?_
  simp only [Function.comp_apply, congr_apply, e.symm_apply_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    map_smul, map_sub]

end Congr

end C0Semigroup
