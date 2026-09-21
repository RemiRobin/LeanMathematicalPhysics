/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Weighted.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact embeddings of weighted spaces

This file develops the **compact embeddings** of the weighted spaces of
`MathematicalPhysics.Weighted.Basic`; they are used by the bosonic library.

Numbered references below (Definition 2.3, Lemma 2.4) are to Gondolf, Möbus, Rouzé, *Energy
preserving evolutions over Bosonic systems*, Quantum **8**, 1551 (2024),
[arXiv:2307.13801](https://arxiv.org/abs/2307.13801), cited as **[GMR]**, whose Section 2
collects these standard facts about weighted spaces.

A normed space `X₁` is **compactly embedded** in `X₂`, written
`X₁ ⋐ X₂`, when `X₁ ⊆ X₂`, the inclusion is bounded, and bounded subsets of `X₁` are relatively
compact in `X₂`. We phrase the inclusion as an arbitrary injective linear map `ι : X₁ →ₗ[𝕜] X₂`,
which is the usual way to say "`X₁ ⊆ X₂`" without demanding a literal subset relation.

Lemma 2.4 then says: if `W₁`, `W₂` are weights with `D(W₁) ⊆ D(W₂)`, then
`X_{W₁} ⋐ X_{W₂}` if and only if the (everywhere defined) operator `W₂ W₁⁻¹` is compact on `X`.

## Why the proof is short here

With the formulation of `Weighted.Weight` chosen in `MathematicalPhysics/Weighted/Basic.lean`,
each weight `W` comes with a surjective linear isometry `W.opᵢ : X_W ≃ₗᵢ[𝕜] X`. Under these two
isometries the inclusion `X_{W₁} ↪ X_{W₂}` *is* the operator `W₂ W₁⁻¹`
(`Weighted.Weight.op_embedₗ`), so Lemma 2.4 reduces to the fact that compactness of an operator is
invariant under composing with topological isomorphisms.

## Main definitions

* `Weighted.IsCompactEmbedding ι`: Definition 2.3, for `ι : X₁ →ₗ[𝕜] X₂`.
* `Weighted.Weight.embedₗ W₁ W₂ h`: the inclusion `X_{W₁} → X_{W₂}` given `D(W₁) ⊆ D(W₂)`.
* `Weighted.Weight.bridgeₗ W₁ W₂ h`: the operator `W₂ W₁⁻¹`, defined on all of `X`.
* `Weighted.Weight.bridge W₁ W₂ h`: the same, as a bounded operator (`X` Banach).

## Main results

* `Weighted.isCompactEmbedding_iff`: Definition 2.3 is equivalent to
  `Function.Injective ι ∧ IsCompactOperator ι`; in particular the boundedness clause is redundant.
* `Weighted.Weight.continuous_bridgeₗ`: `W₂ W₁⁻¹` is bounded (closed graph theorem).
* `Weighted.Weight.isCompactEmbedding_iff_isCompactOperator`: **Lemma 2.4**.
-/

namespace Weighted

section Definition

variable {𝕜 : Type*} {X₁ : Type*} {X₂ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]

/-- **Definition 2.3**: the compact embedding relation `X₁ ⋐ X₂`.

The inclusion `X₁ ⊆ X₂` is modelled by an injective linear map `ι`. The three clauses are exactly
those of [GMR]: `ι` realises `X₁` as a subspace of `X₂`, it is bounded, and it carries bounded
sets to relatively compact sets. -/
structure IsCompactEmbedding (ι : X₁ →ₗ[𝕜] X₂) : Prop where
  /-- `X₁` really sits inside `X₂`. -/
  injective : Function.Injective ι
  /-- The inclusion is bounded: `‖x‖_{X₂} ≤ C ‖x‖_{X₁}`. -/
  bounded : ∃ C : ℝ, ∀ x : X₁, ‖ι x‖ ≤ C * ‖x‖
  /-- Bounded subsets of `X₁` are relatively compact in `X₂`. -/
  precompact : ∀ s : Set X₁, Bornology.IsBounded s → IsCompact (closure (ι '' s))

/-- Definition 2.3 says exactly that `ι` is an injective compact operator.

In one direction, applying the precompactness clause to the closed unit ball gives compactness of
the operator. In the other, a compact operator is automatically continuous
(`IsCompactOperator.continuous`), hence bounded, and it maps bounded — equivalently von Neumann
bounded — sets to relatively compact sets. So the boundedness clause of [GMR] is redundant;
we keep it because it is part of the definition being formalised. -/
theorem isCompactEmbedding_iff (ι : X₁ →ₗ[𝕜] X₂) :
    IsCompactEmbedding ι ↔ Function.Injective ι ∧ IsCompactOperator ι := by
  constructor
  · rintro ⟨hinj, -, hpc⟩
    refine ⟨hinj, ?_⟩
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall ι one_pos]
    exact hpc _ Metric.isBounded_closedBall
  · rintro ⟨hinj, hc⟩
    refine ⟨hinj, ⟨‖(⟨ι, hc.continuous⟩ : X₁ →L[𝕜] X₂)‖, fun x => ?_⟩, fun s hs => ?_⟩
    · exact (⟨ι, hc.continuous⟩ : X₁ →L[𝕜] X₂).le_opNorm x
    · exact hc.isCompact_closure_image_of_isVonNBounded ((NormedSpace.isVonNBounded_iff 𝕜).mpr hs)

end Definition

namespace Weight

variable {𝕜 : Type*} {X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] (W₁ W₂ : Weight 𝕜 X) (h : W₁.domain ≤ W₂.domain)

/-- The inclusion `X_{W₁} → X_{W₂}` induced by `D(W₁) ⊆ D(W₂)`. -/
def embedₗ : WeightedSpace W₁ →ₗ[𝕜] WeightedSpace W₂ := Submodule.inclusion h

/-- The inclusion `X_{W₁} → X_{W₂}` is injective, so it does realise `X_{W₁}` as a subspace. -/
theorem embedₗ_injective : Function.Injective (embedₗ W₁ W₂ h) := Submodule.inclusion_injective h

/-- The inclusion does not move points: it only changes which norm they are measured with. -/
@[simp]
theorem inclₗ_embedₗ (x : WeightedSpace W₁) : W₂.inclₗ (embedₗ W₁ W₂ h x) = W₁.inclₗ x :=
  Submodule.coe_inclusion h x

/-- The operator `W₂ W₁⁻¹`, as a linear map defined on all of `X`.

It is well defined precisely because `W₁⁻¹ y ∈ D(W₁) ⊆ D(W₂)` for every `y`. Boundedness is not
part of the definition; it is proved in `Weight.continuous_bridgeₗ`. -/
noncomputable def bridgeₗ : X →ₗ[𝕜] X :=
  W₂.op.toLinearMap ∘ₗ
    LinearMap.codRestrict W₂.domain (W₁.inv : X →ₗ[𝕜] X) fun y => h (W₁.inv_mem_domain y)

/-- The characterising property of `W₂ W₁⁻¹`: applying `W₂⁻¹` to it gives back `W₁⁻¹`. -/
@[simp]
theorem inv_bridgeₗ (y : X) : W₂.inv (bridgeₗ W₁ W₂ h y) = W₁.inv y := by
  rw [bridgeₗ]
  exact W₂.inv_op _

/-- The key commutation: under the isometries `W₁.op` and `W₂.op`, the inclusion
`X_{W₁} ↪ X_{W₂}` becomes the operator `W₂ W₁⁻¹`. Everything in this file follows from it. -/
theorem op_embedₗ (x : WeightedSpace W₁) :
    W₂.op (embedₗ W₁ W₂ h x) = bridgeₗ W₁ W₂ h (W₁.op x) := by
  refine W₂.inv_injective ?_
  rw [W₂.inv_op, inv_bridgeₗ, W₁.inv_op, inclₗ_embedₗ]

/-- **`W₂ W₁⁻¹` is bounded** when `X` is a Banach space.

This is the closed graph theorem: if `yₙ → y` and `W₂ W₁⁻¹ yₙ → z`, apply the bounded operator
`W₂⁻¹` to get `W₁⁻¹ yₙ → W₂⁻¹ z` and `W₁⁻¹ yₙ → W₁⁻¹ y`, so `W₂⁻¹ z = W₁⁻¹ y = W₂⁻¹ (W₂ W₁⁻¹ y)`
and injectivity of `W₂⁻¹` finishes the proof. -/
theorem continuous_bridgeₗ [CompleteSpace X] : Continuous (bridgeₗ W₁ W₂ h) := by
  refine LinearMap.continuous_of_seq_closed_graph _ fun u y z hu hz => ?_
  have h1 : Filter.Tendsto (fun n => W₂.inv (bridgeₗ W₁ W₂ h (u n))) Filter.atTop
      (nhds (W₂.inv z)) := (W₂.inv.continuous.tendsto z).comp hz
  have h2 : Filter.Tendsto (fun n => W₂.inv (bridgeₗ W₁ W₂ h (u n))) Filter.atTop
      (nhds (W₁.inv y)) := by
    simp only [inv_bridgeₗ]
    exact (W₁.inv.continuous.tendsto y).comp hu
  refine W₂.inv_injective ?_
  rw [inv_bridgeₗ]
  exact tendsto_nhds_unique h1 h2

/-- The operator `W₂ W₁⁻¹` on a Banach space `X`, as a bounded operator. -/
noncomputable def bridge [CompleteSpace X] : X →L[𝕜] X :=
  ⟨bridgeₗ W₁ W₂ h, continuous_bridgeₗ W₁ W₂ h⟩

/-- The bounded operator `bridge` is `bridgeₗ` as a function. -/
@[simp]
theorem coe_bridge [CompleteSpace X] : ⇑(bridge W₁ W₂ h) = ⇑(bridgeₗ W₁ W₂ h) := rfl

/-- The inclusion `X_{W₁} ↪ X_{W₂}` is bounded, with `‖x‖_{W₂} ≤ ‖W₂ W₁⁻¹‖ ‖x‖_{W₁}`.

This is the "bounded inclusion" clause of Definition 2.3, and it holds for free here: by
`op_embedₗ` the inclusion is `W₂ W₁⁻¹` read through isometries. -/
theorem norm_embedₗ_le [CompleteSpace X] (x : WeightedSpace W₁) :
    ‖embedₗ W₁ W₂ h x‖ ≤ ‖bridge W₁ W₂ h‖ * ‖x‖ := by
  rw [W₂.norm_op_eq, W₁.norm_op_eq, op_embedₗ]
  exact (bridge W₁ W₂ h).le_opNorm _

/-- The inclusion `X_{W₁} ↪ X_{W₂}`, as a bounded operator. -/
noncomputable def embed [CompleteSpace X] : WeightedSpace W₁ →L[𝕜] WeightedSpace W₂ :=
  LinearMap.mkContinuous (embedₗ W₁ W₂ h) ‖bridge W₁ W₂ h‖ (norm_embedₗ_le W₁ W₂ h)

/-- The bounded operator `embed` is `embedₗ` as a function. -/
@[simp]
theorem coe_embed [CompleteSpace X] : ⇑(embed W₁ W₂ h) = ⇑(embedₗ W₁ W₂ h) := rfl

/-- **Lemma 2.4.** For weights `W₁`, `W₂` on a Banach space `X` with `D(W₁) ⊆ D(W₂)`, the weighted
space `X_{W₁}` is compactly embedded in `X_{W₂}` if and only if `W₂ W₁⁻¹` is a compact operator
on `X`.

By `op_embedₗ` the inclusion and `W₂ W₁⁻¹` differ by composition with the topological isomorphisms
`W₁.op` and `W₂.op`, and compactness of an operator is stable under such compositions
(`IsCompactOperator.comp_clm` and `IsCompactOperator.clm_comp`). -/
theorem isCompactEmbedding_iff_isCompactOperator [CompleteSpace X] :
    IsCompactEmbedding (embedₗ W₁ W₂ h) ↔ IsCompactOperator (bridgeₗ W₁ W₂ h) := by
  rw [isCompactEmbedding_iff]
  refine ⟨fun hc => ?_, fun hc => ⟨embedₗ_injective W₁ W₂ h, ?_⟩⟩
  · -- `W₂ W₁⁻¹ = W₂.op ∘ embed ∘ W₁.op⁻¹`
    have key := (hc.2.clm_comp (W₂.opᵢ.toContinuousLinearEquiv : WeightedSpace W₂ →L[𝕜] X)).comp_clm
      (W₁.opᵢ.toContinuousLinearEquiv.symm : X →L[𝕜] WeightedSpace W₁)
    refine (funext fun y => ?_ : _ = ⇑(bridgeₗ W₁ W₂ h)) ▸ key
    have e : W₁.op (W₁.opᵢ.toContinuousLinearEquiv.symm y) = y :=
      W₁.op.apply_symm_apply y
    simpa [Function.comp_def, op_embedₗ W₁ W₂ h] using congrArg (bridgeₗ W₁ W₂ h) e
  · -- and conversely `embed = W₂.op⁻¹ ∘ (W₂ W₁⁻¹) ∘ W₁.op`
    have key := (hc.comp_clm (W₁.opᵢ.toContinuousLinearEquiv : WeightedSpace W₁ →L[𝕜] X)).clm_comp
      (W₂.opᵢ.toContinuousLinearEquiv.symm : X →L[𝕜] WeightedSpace W₂)
    refine (funext fun x => ?_ : _ = ⇑(embedₗ W₁ W₂ h)) ▸ key
    change W₂.opᵢ.toContinuousLinearEquiv.symm (bridgeₗ W₁ W₂ h (W₁.op x)) = embedₗ W₁ W₂ h x
    rw [← op_embedₗ W₁ W₂ h]
    exact W₂.op.symm_apply_apply _

/-- **Lemma 2.4**, stated with the bounded operator `W₂ W₁⁻¹` and the bounded inclusion. -/
theorem isCompactEmbedding_iff_isCompactOperator_bridge [CompleteSpace X] :
    IsCompactEmbedding (embedₗ W₁ W₂ h) ↔ IsCompactOperator (bridge W₁ W₂ h) :=
  isCompactEmbedding_iff_isCompactOperator W₁ W₂ h

end Weight

end Weighted
