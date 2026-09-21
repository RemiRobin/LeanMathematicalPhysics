/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Weighted Banach spaces

This file develops the **weighted Banach spaces** `D(W)`; they are used by the bosonic
library, where `W` is a power of the number operator.

Numbered references below (Definition 2.1, Lemma 2.2) are to Gondolf, Möbus, Rouzé, *Energy
preserving evolutions over Bosonic systems*, Quantum **8**, 1551 (2024),
[arXiv:2307.13801](https://arxiv.org/abs/2307.13801), cited as **[GMR]**, whose Section 2
collects these standard facts about weighted spaces.

Given a Banach space `X` and an *unbounded* operator `W` on `X` with domain `D(W)` which is a
bijection from `D(W)` onto `X`, the **weighted space** is `D(W)` equipped with the norm
`‖x‖_W := ‖W x‖`. The basic fact is that this is again a Banach space, and that `‖·‖_W` is
equivalent to the graph norm `‖x‖ + ‖W x‖` of `W`.

## Choice of formulation

[GMR] takes `W` to be an unbounded operator which is invertible, and invokes the closed graph
theorem to see that `W⁻¹` is bounded. Formalising that literally (say with `LinearPMap`) means
carrying around a partially defined map together with a bijectivity statement, and reproving the
closed graph theorem step before anything else can be said.

We take the equivalent — and much more convenient — route of making **`W⁻¹` the data**:

* `Weighted.Weight 𝕜 X` bundles an injective `inv : X →L[𝕜] X`, thought of as `W⁻¹`.

This loses nothing. Indeed, if `W` is an unbounded operator that is a bijection `D(W) → X` with
bounded inverse, then `inv := W⁻¹` is an injective bounded operator and `D(W) = range W⁻¹`;
conversely an injective `inv : X →L[𝕜] X` determines the unbounded operator `W` with domain
`range inv` inverting it, and that `W` is automatically closed (its graph is the flip of the graph
of the continuous map `inv`). So the two descriptions carry the same information, and this one
makes `W` *definitionally* a linear equivalence, which is what every proof below uses.

The last section of this file makes that equivalence of formulations precise: `Weight.toPMap`
turns a weight into a Mathlib `LinearPMap`, `Weight.toPMap_isClosed` shows it is a closed
operator, and `Weight.ofPMap` goes back.

## Main definitions

* `Weighted.Weight 𝕜 X`: a weight on `X`, given by its bounded injective inverse.
* `Weighted.Weight.domain W`: the domain `D(W) = range W⁻¹`, a submodule of `X`.
* `Weighted.WeightedSpace W`: a type synonym for `D(W)` carrying the weighted norm `‖x‖_W = ‖W x‖`.
* `Weighted.Weight.op W : WeightedSpace W ≃ₗ[𝕜] X`: the weight itself, `x ↦ W x`.
* `Weighted.Weight.opᵢ W : WeightedSpace W ≃ₗᵢ[𝕜] X`: the same map, as a linear isometry.
* `Weighted.Weight.incl W : WeightedSpace W →L[𝕜] X`: the inclusion `D(W) ↪ X`.
* `Weighted.Weight.graphNorm W x`: the graph norm `‖x‖ + ‖W x‖`.
* `Weighted.Weight.restrict W P hP`: a bounded operator `P` on `X` preserving `D(W)`, viewed as a
  bounded operator on the weighted space.
* `Weighted.Weight.opNormWW W P hP`: the norm `‖P‖_{W→W}` of such an operator.
* `Weighted.Weight.toPMap W`, `Weighted.Weight.ofPMap`: the translation to and from Mathlib's
  unbounded operators (`LinearPMap`), i.e. the formulation used in [GMR].

## Main results

* `Weighted.Weight.norm_op_eq`: `‖x‖_W = ‖W x‖`, i.e. the weighted norm is the one from Def. 2.1.
* `Weighted.instCompleteSpaceWeightedSpace`: the weighted space is a Banach space (Lemma 2.2).
* `Weighted.Weight.norm_le_graphNorm`, `Weighted.Weight.graphNorm_le`: the weighted norm and the
  graph norm are equivalent, with the explicit constant `1 + ‖W⁻¹‖` (Lemma 2.2).
* `Weighted.Weight.continuous_restrictₗ`: a bounded operator on `X` preserving `D(W)` is
  automatically bounded for `‖·‖_W`; this is a closed graph argument.
* `Weighted.Weight.toPMap_isClosed`: the unbounded operator attached to a weight is closed, as
  [GMR]'s `W` is assumed to be.

## Notation

We deliberately introduce no notation: `‖x‖` *is* `‖x‖_W` once `x` is seen as an element of
`WeightedSpace W`, which is the whole point of the type synonym.
-/

namespace Weighted

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- A **weight** on a normed space `X`, presented by its inverse.

The datum is an injective bounded operator `inv : X →L[𝕜] X`, to be thought of as `W⁻¹`. The
associated (generally unbounded) weight `W` is the inverse bijection from `D(W) = range inv` onto
`X`; see the module docstring for why this is equivalent to, and more workable than, the
usual description of a weighted space by an unbounded `W`. -/
structure Weight (𝕜 : Type*) (X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  /-- The inverse `W⁻¹`, a bounded operator on all of `X`. -/
  inv : X →L[𝕜] X
  /-- `W⁻¹` is injective; equivalently `W` is well defined on `D(W) = range W⁻¹`. -/
  inv_injective : Function.Injective inv

namespace Weight

variable (W : Weight 𝕜 X)

/-- The domain `D(W)` of the weight, namely the range of `W⁻¹`. -/
def domain : Submodule 𝕜 X := LinearMap.range (W.inv : X →ₗ[𝕜] X)

/-- Membership in `D(W)`: `x ∈ D(W)` exactly when `x = W⁻¹ y` for some `y`. -/
theorem mem_domain_iff {x : X} : x ∈ W.domain ↔ ∃ y, W.inv y = x := Iff.rfl

/-- The range of `W⁻¹` is the domain of `W`, by definition. -/
theorem inv_mem_domain (y : X) : W.inv y ∈ W.domain := ⟨y, rfl⟩

/-- `W⁻¹`, viewed as a linear equivalence from `X` onto `D(W)`. This is the workhorse of the file:
every structure on the weighted space is transported along it. -/
noncomputable def invEquiv : X ≃ₗ[𝕜] W.domain :=
  LinearEquiv.ofInjective (W.inv : X →ₗ[𝕜] X) W.inv_injective

/-- `W.invEquiv` is `W⁻¹` with its codomain cut down to `D(W)`. -/
@[simp]
theorem coe_invEquiv (y : X) : (W.invEquiv y : X) = W.inv y :=
  LinearEquiv.ofInjective_apply _ _

end Weight

/-- The **weighted space** `X_W` of Definition 2.1: the domain `D(W)`, equipped with the norm
`‖x‖_W = ‖W x‖`.

This is a type synonym for `W.domain` (compare `WithLp` in Mathlib), so that the subspace norm
inherited from `X` and the weighted norm do not clash: on `↥W.domain` the norm is `‖x‖`, on
`WeightedSpace W` it is `‖W x‖`. -/
def WeightedSpace (W : Weight 𝕜 X) : Type _ := W.domain

namespace WeightedSpace

variable {W : Weight 𝕜 X}

/-- The additive group structure on the weighted space, inherited from the submodule `D(W)`. -/
instance : AddCommGroup (WeightedSpace W) := inferInstanceAs (AddCommGroup W.domain)

/-- The `𝕜`-module structure on the weighted space, inherited from the submodule `D(W)`. -/
instance : Module 𝕜 (WeightedSpace W) := inferInstanceAs (Module 𝕜 W.domain)

end WeightedSpace

namespace Weight

variable (W : Weight 𝕜 X)

/-- The weight `W` itself, as a linear equivalence from the weighted space onto `X`.

By construction of `WeightedSpace W` as `range W⁻¹`, this is nothing but the inverse of
`W.invEquiv`; in particular `W` really is a bijection `D(W) → X`. -/
noncomputable def op : WeightedSpace W ≃ₗ[𝕜] X := W.invEquiv.symm

/-- The inclusion `D(W) ↪ X`, as a linear map out of the weighted space. It is *not* the identity:
the source carries the weighted norm and the target the original one. -/
def inclₗ : WeightedSpace W →ₗ[𝕜] X := W.domain.subtype

/-- Distinct elements of `D(W)` are distinct in `X`: the inclusion is injective. -/
theorem inclₗ_injective : Function.Injective (W.inclₗ) := Subtype.coe_injective

/-- The defining relation between the weight and its inverse: `W⁻¹ (W x) = x` for `x ∈ D(W)`. -/
@[simp]
theorem inv_op (x : WeightedSpace W) : W.inv (W.op x) = W.inclₗ x := by
  have h : W.invEquiv (W.op x) = x := W.invEquiv.apply_symm_apply x
  calc W.inv (W.op x) = ((W.invEquiv (W.op x) : W.domain) : X) := (W.coe_invEquiv _).symm
    _ = W.inclₗ x := congrArg (fun z : W.domain => (z : X)) h

/-- `W (W⁻¹ y) = y`: applying the weight to an element of its domain written as `W⁻¹ y`. -/
theorem op_inv (y : X) : W.op ⟨W.inv y, W.inv_mem_domain y⟩ = y :=
  W.invEquiv.symm_apply_apply y

/-- The weighted norm `‖x‖_W = ‖W x‖` of Definition 2.1 is indeed a norm: it is the norm induced
by the injection `W : D(W) → X`. -/
noncomputable instance : NormedAddCommGroup (WeightedSpace W) :=
  NormedAddCommGroup.induced (WeightedSpace W) X W.op W.op.injective

/-- The weighted norm is compatible with scalar multiplication, again by transport along `W`. -/
noncomputable instance : NormedSpace 𝕜 (WeightedSpace W) :=
  NormedSpace.induced 𝕜 (WeightedSpace W) X W.op

/-- Definition 2.1: the norm on the weighted space is `‖x‖_W = ‖W x‖`. -/
@[simp]
theorem norm_op_eq (x : WeightedSpace W) : ‖x‖ = ‖W.op x‖ := rfl

/-- The weight, as a surjective linear isometry from the weighted space onto `X`.

This single map is the reason every analytic statement about `X_W` below is easy: `X_W` is an
isometric copy of `X`. -/
noncomputable def opᵢ : WeightedSpace W ≃ₗᵢ[𝕜] X where
  toLinearEquiv := W.op
  norm_map' _ := rfl

/-- The isometry `W.opᵢ` is the linear equivalence `W.op` as a function. -/
@[simp]
theorem coe_opᵢ : ⇑W.opᵢ = ⇑W.op := rfl

end Weight

/-- **Lemma 2.2.** The weighted space is a Banach space whenever `X` is.

The proof is immediate in this formulation: `W.opᵢ` is a surjective isometry onto `X`, and
completeness transfers along isometric equivalences. -/
instance instCompleteSpaceWeightedSpace {W : Weight 𝕜 X} [CompleteSpace X] :
    CompleteSpace (WeightedSpace W) :=
  W.opᵢ.toIsometryEquiv.completeSpace_iff.mpr ‹_›

namespace Weight

variable (W : Weight 𝕜 X)

/-! ### Comparison with the graph norm -/

/-- Elements of the weighted space are small in `X`: `‖x‖ ≤ ‖W⁻¹‖ ‖x‖_W`.

Indeed `x = W⁻¹ (W x)` and `W⁻¹` is bounded. This is the only place where boundedness of `W⁻¹` is
used, and it is what makes `‖·‖_W` dominate the graph norm. -/
theorem norm_inclₗ_le (x : WeightedSpace W) : ‖W.inclₗ x‖ ≤ ‖W.inv‖ * ‖x‖ := by
  rw [← W.inv_op x, norm_op_eq]
  exact W.inv.le_opNorm _

/-- The inclusion `D(W) ↪ X` is bounded, with norm at most `‖W⁻¹‖`. -/
noncomputable def incl : WeightedSpace W →L[𝕜] X :=
  LinearMap.mkContinuous W.inclₗ ‖W.inv‖ W.norm_inclₗ_le

/-- The bounded inclusion is the linear inclusion as a function. -/
@[simp]
theorem coe_incl : ⇑W.incl = ⇑W.inclₗ := rfl

/-- The bounded inclusion `X_W → X` is injective. -/
theorem incl_injective : Function.Injective W.incl := W.inclₗ_injective

/-- The **graph norm** of the weight, `‖x‖ + ‖W x‖`, as a function on the weighted space. -/
noncomputable def graphNorm (x : WeightedSpace W) : ℝ := ‖W.inclₗ x‖ + ‖x‖

/-- Unfolding lemma for the graph norm. -/
theorem graphNorm_def (x : WeightedSpace W) : W.graphNorm x = ‖W.inclₗ x‖ + ‖x‖ := rfl

/-- One half of Lemma 2.2: the weighted norm is dominated by the graph norm, trivially. -/
theorem norm_le_graphNorm (x : WeightedSpace W) : ‖x‖ ≤ W.graphNorm x := by
  have h : 0 ≤ ‖W.inclₗ x‖ := norm_nonneg _
  rw [graphNorm_def]
  linarith

/-- The other half of Lemma 2.2: the graph norm is dominated by `(1 + ‖W⁻¹‖) ‖·‖_W`.

This is where invertibility of `W` with *bounded* inverse enters: `‖x‖ = ‖W⁻¹ (W x)‖ ≤
‖W⁻¹‖ ‖x‖_W`. -/
theorem graphNorm_le (x : WeightedSpace W) : W.graphNorm x ≤ (1 + ‖W.inv‖) * ‖x‖ := by
  have h := W.norm_inclₗ_le x
  rw [graphNorm_def, add_mul, one_mul]
  linarith

/-- **Lemma 2.2**, equivalence of the weighted norm and the graph norm, in `∃ C` form. -/
theorem exists_graphNorm_equiv :
    ∃ C : ℝ, 0 < C ∧ ∀ x : WeightedSpace W, ‖x‖ ≤ W.graphNorm x ∧ W.graphNorm x ≤ C * ‖x‖ :=
  ⟨1 + ‖W.inv‖, by positivity, fun x => ⟨W.norm_le_graphNorm x, W.graphNorm_le x⟩⟩

/-! ### Operators on the weighted space

Definition 2.1 also introduces, for an operator `P` preserving `D(W)`, the norm
`‖P‖_{W→W} = sup {‖P x‖_W : ‖x‖_W ≤ 1}`. In Lean this is simply the Mathlib operator norm of the
restriction of `P` to `WeightedSpace W`; the only work is to produce that restriction as a
*bounded* operator, which is a closed graph argument. -/

/-- A linear map `P` on `X` preserving `D(W)`, restricted to the weighted space. No continuity is
claimed yet; see `Weight.continuous_restrictₗ`. -/
def restrictₗ (P : X →ₗ[𝕜] X) (hP : ∀ x ∈ W.domain, P x ∈ W.domain) :
    WeightedSpace W →ₗ[𝕜] WeightedSpace W :=
  LinearMap.codRestrict W.domain (P ∘ₗ W.domain.subtype) fun x : W.domain => hP x.1 x.2

/-- The restriction of `P` to `D(W)` acts as `P` does, read inside `X`. -/
@[simp]
theorem inclₗ_restrictₗ (P : X →ₗ[𝕜] X) (hP : ∀ x ∈ W.domain, P x ∈ W.domain)
    (x : WeightedSpace W) : W.inclₗ (W.restrictₗ P hP x) = P (W.inclₗ x) := rfl

/-- A **bounded** operator on `X` which preserves `D(W)` is automatically bounded for `‖·‖_W`.

The proof is the closed graph theorem, available because both `X` and `X_W` are Banach spaces: if
`xₙ → x` and `P xₙ → y` in `‖·‖_W`, then the same convergences hold in `X` (the inclusion is
bounded), so `y = P x` in `X` by continuity of `P` on `X`, hence in `X_W` since the inclusion is
injective. -/
theorem continuous_restrictₗ [CompleteSpace X] (P : X →L[𝕜] X)
    (hP : ∀ x ∈ W.domain, P x ∈ W.domain) : Continuous (W.restrictₗ (P : X →ₗ[𝕜] X) hP) := by
  refine LinearMap.continuous_of_seq_closed_graph _ fun u x y hu hy => ?_
  -- Push everything into `X` along the bounded inclusion `X_W → X`.
  have h1 : Filter.Tendsto (fun n => P (W.incl (u n))) Filter.atTop (nhds (P (W.incl x))) :=
    ((P.continuous.comp W.incl.continuous).tendsto x).comp hu
  have h2 : Filter.Tendsto (fun n => P (W.incl (u n))) Filter.atTop (nhds (W.incl y)) := by
    have := (W.incl.continuous.tendsto y).comp hy
    simpa [Function.comp_def] using this
  exact W.incl_injective (tendsto_nhds_unique h2 h1)

/-- A bounded operator on `X` preserving `D(W)`, as a bounded operator on the weighted space. -/
noncomputable def restrict [CompleteSpace X] (P : X →L[𝕜] X)
    (hP : ∀ x ∈ W.domain, P x ∈ W.domain) : WeightedSpace W →L[𝕜] WeightedSpace W :=
  ⟨W.restrictₗ (P : X →ₗ[𝕜] X) hP, W.continuous_restrictₗ P hP⟩

/-- The bounded restriction of `P` to `X_W` acts as `P` does, read inside `X`. -/
@[simp]
theorem incl_restrict [CompleteSpace X] (P : X →L[𝕜] X) (hP : ∀ x ∈ W.domain, P x ∈ W.domain)
    (x : WeightedSpace W) : W.incl (W.restrict P hP x) = P (W.incl x) := rfl

/-- The norm `‖P‖_{W→W}` of Definition 2.1, for a bounded operator `P` on `X` preserving `D(W)`.

It is the operator norm of `P` seen as an operator on `X_W`, i.e. the smallest `C ≥ 0` with
`‖P x‖_W ≤ C ‖x‖_W` for all `x ∈ D(W)`; see `norm_restrict_apply_le` and `opNormWW_le`. -/
noncomputable def opNormWW [CompleteSpace X] (P : X →L[𝕜] X)
    (hP : ∀ x ∈ W.domain, P x ∈ W.domain) : ℝ := ‖W.restrict P hP‖

/-- The norm `‖P‖_{W→W}` is nonnegative. -/
theorem opNormWW_nonneg [CompleteSpace X] (P : X →L[𝕜] X)
    (hP : ∀ x ∈ W.domain, P x ∈ W.domain) : 0 ≤ W.opNormWW P hP := norm_nonneg _

/-- `‖P x‖_W ≤ ‖P‖_{W→W} ‖x‖_W`. -/
theorem norm_restrict_apply_le [CompleteSpace X] (P : X →L[𝕜] X)
    (hP : ∀ x ∈ W.domain, P x ∈ W.domain) (x : WeightedSpace W) :
    ‖W.restrict P hP x‖ ≤ W.opNormWW P hP * ‖x‖ :=
  (W.restrict P hP).le_opNorm x

/-- `‖P‖_{W→W}` is the *least* constant in the previous inequality. -/
theorem opNormWW_le [CompleteSpace X] (P : X →L[𝕜] X) (hP : ∀ x ∈ W.domain, P x ∈ W.domain)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : WeightedSpace W, ‖W.restrict P hP x‖ ≤ C * ‖x‖) :
    W.opNormWW P hP ≤ C :=
  (W.restrict P hP).opNorm_le_bound hC h

/-! ### Comparison with the unbounded-operator formulation

Definition 2.1 describes `W` as an invertible unbounded operator. This section spells out the
translation in both directions, which is what justifies taking `W⁻¹` as the data. -/

/-- The weight, packaged as an unbounded operator on `X` in Mathlib's sense: domain `D(W)`, and
`x ↦ W x` on it. -/
noncomputable def toPMap : X →ₗ.[𝕜] X := ⟨W.domain, W.op.toLinearMap⟩

/-- The unbounded operator `W.toPMap` has domain `D(W)`. -/
@[simp]
theorem toPMap_domain : W.toPMap.domain = W.domain := rfl

/-- The unbounded operator `W.toPMap` acts as `W`. -/
@[simp]
theorem toPMap_apply (x : WeightedSpace W) : W.toPMap x = W.op x := rfl

/-- The unbounded operator attached to a weight is **closed**, as the weights of Definition 2.1
are assumed to be.

The reason is that its graph is the flip of the graph of the *continuous* map `W⁻¹`: one has
`(x, y) ∈ graph W ↔ W⁻¹ y = x`, which is a closed condition. -/
theorem toPMap_isClosed : W.toPMap.IsClosed := by
  have hset : (W.toPMap.graph : Set (X × X)) = {p : X × X | W.inv p.2 = p.1} := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff _).mp hp
      have : W.inv (W.op u) = W.inclₗ u := W.inv_op u
      change W.inv p.2 = p.1
      rw [← hu1, ← hu2]
      exact this
    · refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨W.inv p.2, W.inv_mem_domain p.2⟩, hp, ?_⟩
      exact W.op_inv p.2
  change IsClosed (W.toPMap.graph : Set (X × X))
  rw [hset]
  exact isClosed_eq (W.inv.continuous.comp continuous_snd) continuous_fst

/-- The converse translation: an unbounded operator `T` which maps its domain **onto** `X` with a
**bounded inverse** `S` is precisely a weight, namely the one with `inv = S`.

The hypotheses are `S y ∈ D(T)` and `T (S y) = y` for all `y : X`; injectivity of `S` is then
automatic, which is why it need not be assumed. -/
def ofPMap (T : X →ₗ.[𝕜] X) (S : X →L[𝕜] X) (hS : ∀ y, S y ∈ T.domain)
    (hTS : ∀ y, T ⟨S y, hS y⟩ = y) : Weight 𝕜 X where
  inv := S
  inv_injective a b hab := by
    rw [← hTS a, ← hTS b]
    exact congrArg T (Subtype.ext hab)

/-- The weight built from `T` has the same domain as `T`, provided `S` is a two-sided inverse.

The extra hypothesis `hST` is what says that `T` is *injective* on its domain; without it `S`
could invert `T` only on one side and `range S` would be smaller than `D(T)`. -/
theorem ofPMap_domain (T : X →ₗ.[𝕜] X) (S : X →L[𝕜] X) (hS : ∀ y, S y ∈ T.domain)
    (hTS : ∀ y, T ⟨S y, hS y⟩ = y) (hST : ∀ x : T.domain, S (T x) = x) :
    (ofPMap T S hS hTS).domain = T.domain := by
  refine le_antisymm ?_ fun x hx => ⟨T ⟨x, hx⟩, hST ⟨x, hx⟩⟩
  rintro x ⟨y, rfl⟩
  exact hS y

end Weight

end Weighted
