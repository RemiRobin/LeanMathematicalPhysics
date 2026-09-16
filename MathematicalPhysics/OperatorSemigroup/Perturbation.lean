/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Core
import MathematicalPhysics.OperatorSemigroup.Dissipative
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A small perturbation of an invertible operator

Let `X` be a Banach space, `D ⊆ X` a dense subspace, and `C B : D →ₗ[𝕜] X` two operators with

1. `C` maps `D` into and onto `D` and is **bounded below**, `m ‖x‖ ≤ ‖C x‖` with `m > 0`;
2. `B` is **small relative to `C`**, `‖B x‖ ≤ q ‖C x‖` with `0 ≤ q < 1`.

Then `T := C - B` is again bounded below, `m(1-q) ‖x‖ ≤ ‖T x‖`, and — this is the point — it
**still has dense range**.  This is the abstract content of "Proof of step 1" of Lemma 3.3 of
Gondolf–Möbus–Rouzé, *Energy preserving evolutions over Bosonic systems*
(Quantum **8**, 1551 (2024), arXiv:2307.13801), where `C = λ - 𝓘_{d,ε}` is the regularised
resolvent of Lemma E.1 and `B = 𝓖₀` is the drift.

## The mechanism

`C⁻¹ : D → D` is a linear two-sided inverse, so `Φ := B ∘ C⁻¹ : D → X` obeys
`‖Φ y‖ ≤ q ‖y‖`.  As `D` is dense and `X` complete, `Φ` extends to `B̄ : X →L[𝕜] X` with
`‖B̄‖ ≤ q < 1`, so `1 - B̄` is invertible by the Neumann series (`Units.oneSub`).  On `D`,

`T x = C x - B x = (1 - B̄) (C x)`,

so the range of `T` is `(1 - B̄) '' D`, the image of a dense set under a linear homeomorphism,
hence dense.

## Closability

**A densely defined operator that is bounded below need not be closable.**  Counterexample on
`ℓ²`: let `U` be the forward shift and `f` the (discontinuous) linear functional on `c₀₀` with
`f (e n) = n`; the operator `T v := U v + f (U v) • e 0` on `c₀₀` satisfies `‖v‖ ≤ ‖T v‖` and
has dense range, yet `T (e (n-1) / n) = e n / n + e 0 → e 0` while `e (n-1) / n → 0`.  So
closability has to come from somewhere else.  What *is* true, and is proved here, is that
closability transfers across the perturbation: since `1 - B̄` is a *bounded* operator with a
*bounded* inverse, `T = (1 - B̄) ∘ C` is closable exactly when `C` is.  In the application
`C = λ - 𝓘_{d,ε}` is dissipative, so `LinearPMap.IsQuasiDissipative.isClosable` supplies its
closability.

## Main results

* `Perturbation.mul_norm_le_norm_sub` — `(1-q) ‖C x‖ ≤ ‖T x‖`.
* `Perturbation.norm_le_norm_sub` — `m(1-q) ‖x‖ ≤ ‖T x‖`.
* `Perturbation.dense_range_sub` — **`T` has dense range**.
* `Perturbation.isClosable_sub` — `T` is closable as soon as `C` is.
* `Perturbation.isClosable_smul_sub` — closability is unchanged by `A ↦ lam - A`.
* `LinearPMap.mem_closure_domain_of_smul_sub` — the closure of `lam - A` is `lam - A.closure`.
* `LinearPMap.mem_closure_domain_of_norm_le` — if `‖B y‖ ≤ c₁ ‖y‖ + c₂ ‖A y‖` on the common
  domain then `D(Ā) ⊆ D(B̄)`: a relatively bounded operator has the larger closure domain.
* `LinearPMap.norm_le_norm_closure` / `LinearPMap.injective_closure_of_norm_le` — a *closable*
  operator bounded below has a closure that is bounded below by the same constant, hence
  injective.  **Mathlib gap**: `Mathlib/Topology/Algebra/Module/LinearPMap.lean` has no
  quantitative statement about `LinearPMap.closure` at all.
* `LinearPMap.range_closure_eq_univ`, `LinearPMap.existsUnique_of_dense_range` — a closable
  operator bounded below with dense range has a closure that is a **bijection onto `X`**, with
  `‖u‖ ≤ m⁻¹ ‖A u‖`.  This is where "dense range" becomes "resolvent".
* `LinearPMap.inverseCLM` — and this is where "resolvent" becomes a **bounded operator**: a
  bijective, bounded below `f : X →ₗ.[𝕜] X` has an inverse `f⁻¹ : X →L[𝕜] X` with
  `‖f⁻¹‖ ≤ c⁻¹`, characterised by `LinearPMap.apply_inverseCLM` and
  `LinearPMap.inverseCLM_apply_apply`.  Linearity of `f⁻¹` is not assumed: it follows from the
  uniqueness half of the bijectivity hypothesis.
-/

open Filter Topology Set

/-! ### Bounded below passes to the closure -/

namespace LinearPMap

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **A lower bound on a closable operator passes to its closure.**  The graph of the closure is
the closure of the graph, and `m ‖x‖ ≤ ‖y‖` is a closed condition on `(x, y)`. -/
theorem norm_le_norm_closure {A : X →ₗ.[𝕜] X} {m : ℝ} (hA : A.IsClosable)
    (h : ∀ x : A.domain, m * ‖(x : X)‖ ≤ ‖A x‖) (x : A.closure.domain) :
    m * ‖(x : X)‖ ≤ ‖A.closure x‖ := by
  have hmem : ((x : X), A.closure x) ∈ A.graph.topologicalClosure := by
    rw [hA.graph_closure_eq_closure_graph]
    exact A.closure.mem_graph x
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hfst : Tendsto (fun n => (p n).1) atTop (𝓝 (x : X)) := (continuous_fst.tendsto _).comp hlim
  have hsnd : Tendsto (fun n => (p n).2) atTop (𝓝 (A.closure x)) :=
    (continuous_snd.tendsto _).comp hlim
  refine le_of_tendsto_of_tendsto' (hfst.norm.const_mul m) hsnd.norm fun n => ?_
  obtain ⟨v, hv1, hv2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
  have := h v
  rwa [hv1, hv2] at this

/-- **A closable operator bounded below by `m > 0` has injective closure.** -/
theorem injective_closure_of_norm_le {A : X →ₗ.[𝕜] X} {m : ℝ} (hm : 0 < m) (hA : A.IsClosable)
    (h : ∀ x : A.domain, m * ‖(x : X)‖ ≤ ‖A x‖) {x y : A.closure.domain}
    (hxy : A.closure x = A.closure y) : (x : X) = (y : X) := by
  have hz : A.closure (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hb := norm_le_norm_closure hA h (x - y)
  rw [hz, norm_zero] at hb
  have hzero : ‖((x - y : A.closure.domain) : X)‖ = 0 := by
    nlinarith [norm_nonneg ((x - y : A.closure.domain) : X)]
  rw [norm_eq_zero] at hzero
  rwa [Submodule.coe_sub, sub_eq_zero] at hzero

/-- **A closed operator bounded below has closed range.**  Boundedness below makes the
preimages of a convergent sequence Cauchy, and closedness puts the limit back in the domain.
This is `LinearPMap.isClosed_quasiRange` with dissipativity replaced by a bare lower bound. -/
theorem isClosed_range_of_norm_le [CompleteSpace X] {A : X →ₗ.[𝕜] X} {m : ℝ} (hm : 0 < m)
    (hcl : A.IsClosed) (h : ∀ x : A.domain, m * ‖(x : X)‖ ≤ ‖A x‖) :
    _root_.IsClosed (Set.range fun x : A.domain => A x) := by
  refine IsSeqClosed.isClosed ?_
  intro y z hy hz
  simp only [Set.mem_range] at hy
  choose x hx using hy
  have hkey : ∀ i j : ℕ, m * ‖(x i : X) - (x j : X)‖ ≤ ‖y i - y j‖ := by
    intro i j
    have hb := h (x i - x j)
    have e : A (x i - x j) = y i - y j := by rw [A.map_sub, hx i, hx j]
    rw [show ((x i - x j : A.domain) : X) = (x i : X) - (x j : X) from rfl, e] at hb
    exact hb
  have hcau : CauchySeq (fun n => (x n : X)) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (m * δ) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 := hkey i j
    have h2 := hN i hi j hj
    rw [dist_eq_norm] at h2 ⊢
    nlinarith [h1, h2, hm]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hAx : Tendsto (fun n => A (x n)) atTop (𝓝 z) :=
    Tendsto.congr (fun n => (hx n).symm) hz
  have hgraph : ∀ n, ((x n : X), A (x n)) ∈ A.graph :=
    fun n => (LinearPMap.mem_graph_iff _).mpr ⟨x n, rfl, rfl⟩
  have hlim : ((w, z) : X × X) ∈ A.graph :=
    _root_.IsClosed.isSeqClosed hcl hgraph (hw.prodMk_nhds hAx)
  obtain ⟨u, _, hu2⟩ := (LinearPMap.mem_graph_iff _).mp hlim
  exact ⟨u, hu2⟩

/-- The range of a `LinearPMap` is contained in the range of its closure. -/
theorem range_subset_range_closure (A : X →ₗ.[𝕜] X) :
    (Set.range fun x : A.domain => A x)
      ⊆ Set.range fun x : A.closure.domain => A.closure x := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨(x : X), (A.le_closure).1 x.2⟩, ((A.le_closure).2 rfl).symm⟩

/-- **A closable operator that is bounded below and has dense range has a *surjective*
closure.**  The closure is bounded below by the same constant and is closed, so its range is
closed; it contains the dense range of `A`, hence is everything. -/
theorem range_closure_eq_univ [CompleteSpace X] {A : X →ₗ.[𝕜] X} {m : ℝ} (hm : 0 < m)
    (hA : A.IsClosable) (h : ∀ x : A.domain, m * ‖(x : X)‖ ≤ ‖A x‖)
    (hdense : Dense (Set.range fun x : A.domain => A x)) :
    (Set.range fun x : A.closure.domain => A.closure x) = Set.univ := by
  have hclosed := isClosed_range_of_norm_le hm hA.closure_isClosed (norm_le_norm_closure hA h)
  exact hclosed.closure_eq.symm.trans (hdense.mono (range_subset_range_closure A)).closure_eq

/-- **The closure is a bijection onto `X`, with `‖u‖ ≤ m⁻¹ ‖A u‖`.**  This is the resolvent
statement: `A.closure` is injective by `injective_closure_of_norm_le`, surjective by
`range_closure_eq_univ`. -/
theorem existsUnique_of_dense_range [CompleteSpace X] {A : X →ₗ.[𝕜] X} {m : ℝ} (hm : 0 < m)
    (hA : A.IsClosable) (h : ∀ x : A.domain, m * ‖(x : X)‖ ≤ ‖A x‖)
    (hdense : Dense (Set.range fun x : A.domain => A x)) (z : X) :
    ∃! u : A.closure.domain, A.closure u = z := by
  have hmem : z ∈ (Set.range fun x : A.closure.domain => A.closure x) := by
    rw [range_closure_eq_univ hm hA h hdense]; trivial
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, hu, fun v hv =>
    Subtype.ext (injective_closure_of_norm_le hm hA h (hv.trans hu.symm))⟩


/-! ### The inverse of a bijective, bounded below operator, as a bounded operator -/

section Inverse

variable {f : X →ₗ.[𝕜] X}

/-- The unique solution of `f u = z`, as an element of the domain. -/
noncomputable def invDom (hbij : ∀ z : X, ∃! u : f.domain, f u = z) (z : X) : f.domain :=
  (hbij z).exists.choose

theorem apply_invDom (hbij : ∀ z : X, ∃! u : f.domain, f u = z) (z : X) :
    f (invDom hbij z) = z := (hbij z).exists.choose_spec

/-- Anything solving `f u = z` **is** the solution: this is where uniqueness is used, and it is
what makes `invDom` additive and homogeneous. -/
theorem invDom_eq (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {z : X} {u : f.domain}
    (hu : f u = z) : u = invDom hbij z :=
  (hbij z).unique hu (apply_invDom hbij z)

theorem invDom_add (hbij : ∀ z : X, ∃! u : f.domain, f u = z) (z w : X) :
    invDom hbij (z + w) = invDom hbij z + invDom hbij w := by
  refine (invDom_eq hbij ?_).symm
  rw [f.map_add, apply_invDom, apply_invDom]

theorem invDom_smul (hbij : ∀ z : X, ∃! u : f.domain, f u = z) (c : 𝕜) (z : X) :
    invDom hbij (c • z) = c • invDom hbij z := by
  refine (invDom_eq hbij ?_).symm
  rw [f.map_smul, apply_invDom]

/-- **`f⁻¹` as a bounded operator `X →L[𝕜] X`.**

`f` is only assumed to be a bijection of `f.domain` onto `X` (`hbij`) and bounded below
(`hbelow`); the inverse is then automatically linear — by uniqueness in `hbij` — and bounded,
with `‖f⁻¹‖ ≤ c⁻¹`.  This is the step that turns the `∃!` statements produced by
`LinearPMap.existsUnique_of_dense_range` into an honest resolvent operator. -/
noncomputable def inverseCLM (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u : f.domain, c * ‖(u : X)‖ ≤ ‖f u‖) : X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun z => (invDom hbij z : X)
      map_add' := fun z w => by rw [invDom_add hbij]; rfl
      map_smul' := fun a z => by rw [invDom_smul hbij]; rfl }
    c⁻¹ (fun z => by
      have hb := hbelow (invDom hbij z)
      rw [apply_invDom] at hb
      change ‖(invDom hbij z : X)‖ ≤ c⁻¹ * ‖z‖
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hb)

@[simp] theorem inverseCLM_apply (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u : f.domain, c * ‖(u : X)‖ ≤ ‖f u‖) (z : X) :
    inverseCLM hbij hc hbelow z = (invDom hbij z : X) := rfl

/-- The inverse lands in the domain of `f`. -/
theorem inverseCLM_mem_domain (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u : f.domain, c * ‖(u : X)‖ ≤ ‖f u‖) (z : X) :
    inverseCLM hbij hc hbelow z ∈ f.domain := (invDom hbij z).2

/-- **`f (f⁻¹ z) = z`**, with the membership of `f⁻¹ z` in the domain supplied. -/
theorem apply_inverseCLM (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u : f.domain, c * ‖(u : X)‖ ≤ ‖f u‖) (z : X) :
    f ⟨inverseCLM hbij hc hbelow z, inverseCLM_mem_domain hbij hc hbelow z⟩ = z :=
  apply_invDom hbij z

/-- **`f⁻¹ (f u) = u`**. -/
theorem inverseCLM_apply_apply (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u : f.domain, c * ‖(u : X)‖ ≤ ‖f u‖) (u : f.domain) :
    inverseCLM hbij hc hbelow (f u) = (u : X) :=
  congrArg (fun v : f.domain => (v : X)) (invDom_eq hbij (z := f u) rfl).symm

/-- **`‖f⁻¹‖ ≤ c⁻¹`.** -/
theorem norm_inverseCLM_le (hbij : ∀ z : X, ∃! u : f.domain, f u = z) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u : f.domain, c * ‖(u : X)‖ ≤ ‖f u‖) :
    ‖inverseCLM hbij hc hbelow‖ ≤ c⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end Inverse

end LinearPMap

/-! ### The perturbation -/

namespace Perturbation

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {D : Submodule 𝕜 X} {C B : D →ₗ[𝕜] X} {m q : ℝ}

/-! #### The two lower bounds -/

/-- `‖T x‖ ≥ (1-q) ‖C x‖` for `T = C - B`: the triangle inequality and nothing else. -/
theorem mul_norm_le_norm_sub (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖) (x : D) :
    (1 - q) * ‖C x‖ ≤ ‖C x - B x‖ := by
  have h := hsmall x
  have h2 : ‖C x‖ - ‖B x‖ ≤ ‖C x - B x‖ := norm_sub_norm_le _ _
  nlinarith

/-- **`T = C - B` is bounded below by `m (1-q)`.** -/
theorem norm_le_norm_sub (hq1 : q ≤ 1) (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖)
    (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖) (x : D) :
    m * (1 - q) * ‖(x : X)‖ ≤ ‖C x - B x‖ := by
  have h1 := mul_norm_le_norm_sub hsmall x
  have h2 := hbelow x
  nlinarith [norm_nonneg ((x : X))]

/-! #### The inverse of `C` and the bounded extension of `B ∘ C⁻¹` -/

section Inverse

variable (hCD : ∀ x : D, C x ∈ D)

/-- `C` seen as an endomorphism of `D`. -/
noncomputable def toEnd (C : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) : D →ₗ[𝕜] D :=
  LinearMap.codRestrict D C hCD

@[simp] theorem coe_toEnd (C : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) (x : D) :
    ((toEnd C hCD x : D) : X) = C x := rfl

variable (hm : 0 < m) (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖)

include hm hbelow in
theorem injective_toEnd : Function.Injective (toEnd C hCD) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : C x = 0 := by
    have hc : ((toEnd C hCD x : D) : X) = 0 := by rw [hx]; rfl
    rwa [coe_toEnd] at hc
  have hb := hbelow x
  rw [h, norm_zero] at hb
  have hx0 : ‖(x : X)‖ = 0 := by nlinarith [norm_nonneg ((x : X))]
  exact Subtype.ext (norm_eq_zero.mp hx0)

variable (hsurj : ∀ y : D, ∃ x : D, C x = (y : X))

include hm hbelow hsurj in
theorem bijective_toEnd : Function.Bijective (toEnd C hCD) :=
  ⟨injective_toEnd hCD hm hbelow, fun y => by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, Subtype.ext (by rw [coe_toEnd, hx])⟩⟩

/-- `C⁻¹ : D → D`, well defined because `C` is injective (being bounded below) and onto `D`. -/
noncomputable def rightInvEquiv (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
    (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X)) :
    D ≃ₗ[𝕜] D :=
  LinearEquiv.ofBijective (toEnd C hCD) (bijective_toEnd hCD hm hbelow hsurj)

include hm hbelow hsurj in
theorem apply_invEquiv_symm (y : D) :
    C ((rightInvEquiv hCD hm hbelow hsurj).symm y) = (y : X) := by
  have h : rightInvEquiv hCD hm hbelow hsurj ((rightInvEquiv hCD hm hbelow hsurj).symm y) = y :=
    LinearEquiv.apply_symm_apply _ _
  have h2 : ((rightInvEquiv hCD hm hbelow hsurj
      ((rightInvEquiv hCD hm hbelow hsurj).symm y) : D) : X) = (y : X) := by rw [h]
  rwa [rightInvEquiv, LinearEquiv.ofBijective_apply, coe_toEnd] at h2

/-- `Φ = B ∘ C⁻¹ : D → X`, the composite whose bounded extension drives the whole argument. -/
noncomputable def compInv (B : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
    (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X)) :
    D →ₗ[𝕜] X :=
  B ∘ₗ (rightInvEquiv hCD hm hbelow hsurj).symm.toLinearMap

include hm hbelow hsurj in
/-- `Φ` is bounded by `q`, because `C (C⁻¹ y) = y`. -/
theorem norm_compInv_le (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖) (y : D) :
    ‖compInv B hCD hm hbelow hsurj y‖ ≤ q * ‖(y : X)‖ := by
  have h := hsmall ((rightInvEquiv hCD hm hbelow hsurj).symm y)
  rwa [apply_invEquiv_symm hCD hm hbelow hsurj y] at h

theorem denseRange_subtypeL (hD : Dense (D : Set X)) :
    DenseRange (D.subtypeL : D →L[𝕜] X) := by
  have hr : Set.range (D.subtypeL : D →L[𝕜] X) = (D : Set X) := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  rw [DenseRange, hr]
  exact hD

theorem isUniformInducing_subtypeL :
    IsUniformInducing (D.subtypeL : D →L[𝕜] X) :=
  isUniformEmbedding_subtype_val.isUniformInducing

variable [CompleteSpace X]

/-- `Φ = B ∘ C⁻¹` as a bounded operator `D →L[𝕜] X` of norm at most `q`. -/
noncomputable def compInvCLM (B : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
    (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X))
    (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖) : D →L[𝕜] X :=
  (compInv B hCD hm hbelow hsurj).mkContinuous q (norm_compInv_le hCD hm hbelow hsurj hsmall)

/-- The bounded extension `B̄ : X →L[𝕜] X` of `Φ = B ∘ C⁻¹`. -/
noncomputable def extendCompInv (B : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
    (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X))
    (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖) : X →L[𝕜] X :=
  ContinuousLinearMap.extend (compInvCLM B hCD hm hbelow hsurj hsmall) D.subtypeL

include hm hbelow hsurj in
theorem extendCompInv_apply (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖)
    (hD : Dense (D : Set X)) (y : D) :
    extendCompInv B hCD hm hbelow hsurj hsmall (y : X)
      = compInv B hCD hm hbelow hsurj y :=
  ContinuousLinearMap.extend_eq (compInvCLM B hCD hm hbelow hsurj hsmall)
    (denseRange_subtypeL hD) isUniformInducing_subtypeL y

include hm hbelow hsurj in
theorem norm_extendCompInv_le (hq0 : 0 ≤ q) (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖)
    (hD : Dense (D : Set X)) :
    ‖extendCompInv B hCD hm hbelow hsurj hsmall‖ ≤ q := by
  have hbd : ∀ x : D, ‖x‖ ≤ (1 : NNReal) * ‖(D.subtypeL : D →L[𝕜] X) x‖ := by
    intro x; simp
  have h := ContinuousLinearMap.opNorm_extend_le
    (compInvCLM B hCD hm hbelow hsurj hsmall) (N := 1) (denseRange_subtypeL hD) hbd
  have h2 := LinearMap.mkContinuous_norm_le (compInv B hCD hm hbelow hsurj) hq0
    (norm_compInv_le hCD hm hbelow hsurj hsmall)
  rw [show ((1 : NNReal) : ℝ) = 1 from rfl, one_mul] at h
  exact h.trans h2

end Inverse


/-! #### The factorisation `T = (1 - B̄) ∘ C`, dense range and closability -/

section Main

variable [CompleteSpace X] (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
  (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X))
  (hq0 : 0 ≤ q) (hq1 : q < 1) (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖) (hD : Dense (D : Set X))

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
theorem norm_extendCompInv_lt_one :
    ‖extendCompInv B hCD hm hbelow hsurj hsmall‖ < 1 :=
  lt_of_le_of_lt (norm_extendCompInv_le hCD hm hbelow hsurj hq0 hsmall hD) hq1

/-- **`1 - B̄` as a unit of `X →L[𝕜] X`**, invertible by the Neumann series since `‖B̄‖ ≤ q < 1`
(Mathlib's `Units.oneSub`). -/
noncomputable def oneSubUnit (B : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
    (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X))
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖)
    (hD : Dense (D : Set X)) : (X →L[𝕜] X)ˣ :=
  Units.oneSub (extendCompInv B hCD hm hbelow hsurj hsmall)
    (norm_extendCompInv_lt_one hCD hm hbelow hsurj hq0 hq1 hsmall hD)

/-- `(1 - B̄)⁻¹`, bounded by `(1-q)⁻¹`. -/
noncomputable def oneSubInv (B : D →ₗ[𝕜] X) (hCD : ∀ x : D, C x ∈ D) (hm : 0 < m)
    (hbelow : ∀ x : D, m * ‖(x : X)‖ ≤ ‖C x‖) (hsurj : ∀ y : D, ∃ x : D, C x = (y : X))
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hsmall : ∀ x : D, ‖B x‖ ≤ q * ‖C x‖)
    (hD : Dense (D : Set X)) : X →L[𝕜] X :=
  ((oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD)⁻¹ : (X →L[𝕜] X)ˣ)

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
theorem oneSubUnit_oneSubInv (z : X) :
    (oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X)
      (oneSubInv B hCD hm hbelow hsurj hq0 hq1 hsmall hD z) = z := by
  have h : ((oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X)
      * ((oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD)⁻¹ : (X →L[𝕜] X)ˣ)) z = z := by
    rw [Units.mul_inv]; rfl
  exact h

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
theorem oneSubInv_oneSubUnit (z : X) :
    oneSubInv B hCD hm hbelow hsurj hq0 hq1 hsmall hD
      ((oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X) z) = z := by
  have h : (((oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD)⁻¹ : (X →L[𝕜] X)ˣ)
      * (oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X)) z = z := by
    rw [Units.inv_mul]; rfl
  exact h

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
/-- **The factorisation `T x = (1 - B̄) (C x)`** on `D`, which is the whole point of `B̄`. -/
theorem sub_eq_oneSubUnit_apply (x : D) :
    C x - B x = (oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X) (C x) := by
  have hB : extendCompInv B hCD hm hbelow hsurj hsmall (C x) = B x := by
    have hy : C x = ((toEnd C hCD x : D) : X) := rfl
    rw [hy, extendCompInv_apply hCD hm hbelow hsurj hsmall hD]
    have hsymm : (rightInvEquiv hCD hm hbelow hsurj).symm (toEnd C hCD x) = x := by
      have hid : rightInvEquiv hCD hm hbelow hsurj x = toEnd C hCD x := rfl
      rw [← hid, LinearEquiv.symm_apply_apply]
    change B ((rightInvEquiv hCD hm hbelow hsurj).symm (toEnd C hCD x)) = B x
    rw [hsymm]
  have hval : (oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X)
      = 1 - extendCompInv B hCD hm hbelow hsurj hsmall := Units.val_oneSub _ _
  rw [hval]
  have he : (1 - extendCompInv B hCD hm hbelow hsurj hsmall) (C x)
      = C x - extendCompInv B hCD hm hbelow hsurj hsmall (C x) := by simp
  rw [he, hB]

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
/-- **`T = C - B` has dense range.**  Its range is `(1 - B̄) '' D`, and `1 - B̄` is a linear
homeomorphism of `X`, so it carries the dense set `D` to a dense set. -/
theorem dense_range_sub : Dense (Set.range fun x : D => C x - B x) := by
  refine Metric.denseRange_iff.mpr fun z r hr => ?_
  set u : X →L[𝕜] X := (oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X) with hu
  set w : X := oneSubInv B hCD hm hbelow hsurj hq0 hq1 hsmall hD z with hw
  have huw : u w = z := oneSubUnit_oneSubInv hCD hm hbelow hsurj hq0 hq1 hsmall hD z
  have hpos : (0 : ℝ) < ‖u‖ + 1 := by positivity
  obtain ⟨y, hyD, hy⟩ := hD.exists_dist_lt w (ε := r / (‖u‖ + 1)) (by positivity)
  refine ⟨(rightInvEquiv hCD hm hbelow hsurj).symm ⟨y, hyD⟩, ?_⟩
  have hCy : C ((rightInvEquiv hCD hm hbelow hsurj).symm ⟨y, hyD⟩) = y :=
    apply_invEquiv_symm hCD hm hbelow hsurj ⟨y, hyD⟩
  rw [dist_eq_norm, sub_eq_oneSubUnit_apply hCD hm hbelow hsurj hq0 hq1 hsmall hD, hCy, ← hu]
  have hdiff : z - u y = u (w - y) := by rw [map_sub, huw]
  rw [hdiff]
  have hle : ‖u (w - y)‖ ≤ ‖u‖ * ‖w - y‖ := u.le_opNorm _
  have hdy : ‖w - y‖ < r / (‖u‖ + 1) := by rwa [dist_eq_norm] at hy
  have hkey : ‖u‖ * ‖w - y‖ < r := by
    calc ‖u‖ * ‖w - y‖ ≤ (‖u‖ + 1) * ‖w - y‖ := by nlinarith [norm_nonneg (w - y)]
      _ < (‖u‖ + 1) * (r / (‖u‖ + 1)) := mul_lt_mul_of_pos_left hdy hpos
      _ = r := by field_simp
  linarith

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
/-- **Closability transfers across the perturbation.**  If `C`, as an unbounded operator with
domain `D`, is closable, then so is `T = C - B`: the two differ by the *invertible bounded*
factor `1 - B̄`, so a sequence `xₙ → 0` with `T xₙ → y` has `C xₙ → (1 - B̄)⁻¹ y`. -/
theorem isClosable_sub (hCcl : (⟨D, C⟩ : X →ₗ.[𝕜] X).IsClosable) :
    (⟨D, C - B⟩ : X →ₗ.[𝕜] X).IsClosable := by
  obtain ⟨g, hg⟩ := hCcl
  refine ⟨(LinearPMap.graph (⟨D, C - B⟩ : X →ₗ.[𝕜] X)).topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
  rintro ⟨x, y⟩ hmem (hx : x = 0)
  subst hx
  change y = 0
  set v : X →L[𝕜] X := oneSubInv B hCD hm hbelow hsurj hq0 hq1 hsmall hD with hv
  have hmem' : ((0 : X), y) ∈ _root_.closure
      ((LinearPMap.graph (⟨D, C - B⟩ : X →ₗ.[𝕜] X)) : Set (X × X)) := hmem
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hmem'
  have hfst : Tendsto (fun n => (p n).1) atTop (𝓝 (0 : X)) := (continuous_fst.tendsto _).comp hlim
  have hsnd : Tendsto (fun n => (p n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
  have hinv : Tendsto (fun n => v ((p n).2)) atTop (𝓝 (v y)) := (v.continuous.tendsto y).comp hsnd
  have hgraph : ∀ n, ((p n).1, v ((p n).2))
      ∈ (LinearPMap.graph (⟨D, C⟩ : X →ₗ.[𝕜] X) : Set (X × X)) := by
    intro n
    obtain ⟨t, ht1, ht2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
    have ht2' : C t - B t = (p n).2 := ht2
    have hfac : v ((p n).2) = C t := by
      rw [← ht2', sub_eq_oneSubUnit_apply hCD hm hbelow hsurj hq0 hq1 hsmall hD t, hv,
        oneSubInv_oneSubUnit hCD hm hbelow hsurj hq0 hq1 hsmall hD]
    rw [hfac, ← ht1]
    exact (⟨D, C⟩ : X →ₗ.[𝕜] X).mem_graph t
  have hmemg : ((0 : X), v y) ∈ g.graph := by
    rw [← hg]
    exact mem_closure_of_tendsto (hfst.prodMk_nhds hinv) (Eventually.of_forall hgraph)
  have hzero : v y = 0 := g.graph_fst_eq_zero_snd hmemg rfl
  have hback : (oneSubUnit B hCD hm hbelow hsurj hq0 hq1 hsmall hD : X →L[𝕜] X) (v y) = y :=
    oneSubUnit_oneSubInv hCD hm hbelow hsurj hq0 hq1 hsmall hD y
  rw [hzero, map_zero] at hback
  exact hback.symm

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
/-- **The deliverable of this file.**  Under the two hypotheses of the perturbation lemma, plus
closability of `C`, the operator `T = C - B` with domain `D`

* is closable,
* has dense range,
* has a closure bounded below by `m (1-q)`, hence injective;

equivalently `‖x‖ ≤ (m(1-q))⁻¹ ‖T̄ x‖` on the domain of the closure. -/
theorem isClosable_dense_range_and_norm_le (hCcl : (⟨D, C⟩ : X →ₗ.[𝕜] X).IsClosable) :
    (⟨D, C - B⟩ : X →ₗ.[𝕜] X).IsClosable
      ∧ Dense (Set.range fun x : D => C x - B x)
      ∧ ∀ x : (⟨D, C - B⟩ : X →ₗ.[𝕜] X).closure.domain,
          m * (1 - q) * ‖(x : X)‖ ≤ ‖(⟨D, C - B⟩ : X →ₗ.[𝕜] X).closure x‖ := by
  have hcl := isClosable_sub hCD hm hbelow hsurj hq0 hq1 hsmall hD hCcl
  refine ⟨hcl, dense_range_sub hCD hm hbelow hsurj hq0 hq1 hsmall hD, ?_⟩
  refine LinearPMap.norm_le_norm_closure hcl ?_
  intro x
  exact norm_le_norm_sub hq1.le hbelow hsmall x

include hCD hm hbelow hsurj hq0 hq1 hsmall hD in
/-- The closure of `T = C - B` is injective. -/
theorem injective_closure_sub (hCcl : (⟨D, C⟩ : X →ₗ.[𝕜] X).IsClosable)
    {x y : (⟨D, C - B⟩ : X →ₗ.[𝕜] X).closure.domain}
    (hxy : (⟨D, C - B⟩ : X →ₗ.[𝕜] X).closure x = (⟨D, C - B⟩ : X →ₗ.[𝕜] X).closure y) :
    (x : X) = (y : X) := by
  have hcl := isClosable_sub hCD hm hbelow hsurj hq0 hq1 hsmall hD hCcl
  refine LinearPMap.injective_closure_of_norm_le (m := m * (1 - q)) (by nlinarith) hcl ?_ hxy
  intro z
  exact norm_le_norm_sub hq1.le hbelow hsmall z

end Main

/-- **Closability is unchanged by subtracting the operator from a multiple of the identity**:
if `A` with domain `D` is closable then so is `lam - A`.  This is what turns dissipativity of
`𝓘` into closability of `λ - 𝓘` in the application. -/
theorem isClosable_smul_sub {A : D →ₗ[𝕜] X} (lam : 𝕜)
    (hA : (⟨D, A⟩ : X →ₗ.[𝕜] X).IsClosable) :
    (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X).IsClosable := by
  obtain ⟨g, hg⟩ := hA
  refine ⟨(LinearPMap.graph
      (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X)).topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
  rintro ⟨x, y⟩ hmem (hx : x = 0)
  subst hx
  change y = 0
  have hmem' : ((0 : X), y) ∈ _root_.closure
      ((LinearPMap.graph (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X)) : Set (X × X)) := hmem
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hmem'
  have hfst : Tendsto (fun n => (p n).1) atTop (𝓝 (0 : X)) := (continuous_fst.tendsto _).comp hlim
  have hsnd : Tendsto (fun n => (p n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
  have hcomb : Tendsto (fun n => lam • (p n).1 - (p n).2) atTop (𝓝 (lam • (0 : X) - y)) :=
    (hfst.const_smul lam).sub hsnd
  have hgraph : ∀ n, ((p n).1, lam • (p n).1 - (p n).2)
      ∈ (LinearPMap.graph (⟨D, A⟩ : X →ₗ.[𝕜] X) : Set (X × X)) := by
    intro n
    obtain ⟨t, ht1, ht2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
    have ht2' : lam • (t : X) - A t = (p n).2 := ht2
    have hrw : lam • (p n).1 - (p n).2 = A t := by rw [← ht1, ← ht2']; abel
    rw [hrw, ← ht1]
    exact (⟨D, A⟩ : X →ₗ.[𝕜] X).mem_graph t
  have hmemg : ((0 : X), lam • (0 : X) - y) ∈ g.graph := by
    rw [← hg]
    exact mem_closure_of_tendsto (hfst.prodMk_nhds hcomb) (Eventually.of_forall hgraph)
  have hzero : lam • (0 : X) - y = 0 := g.graph_fst_eq_zero_snd hmemg rfl
  rw [smul_zero, zero_sub, neg_eq_zero] at hzero
  exact hzero

end Perturbation

/-! ### Domains of closures -/

namespace LinearPMap

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **The closure of `lam - A` is `lam - A.closure`**, in the form used downstream: every
element of the domain of the closure of `lam - A` lies in the domain of the closure of `A`,
with the expected value. -/
theorem mem_closure_domain_of_smul_sub {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X} (lam : 𝕜)
    (hB : B = lam • D.subtype - A)
    (hA : (⟨D, A⟩ : X →ₗ.[𝕜] X).IsClosable)
    (u : (⟨D, B⟩ : X →ₗ.[𝕜] X).closure.domain) :
    ∃ h : (u : X) ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).closure.domain,
      (⟨D, A⟩ : X →ₗ.[𝕜] X).closure ⟨(u : X), h⟩
        = lam • (u : X) - (⟨D, B⟩ : X →ₗ.[𝕜] X).closure u := by
  subst hB
  have hS : (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X).IsClosable :=
    Perturbation.isClosable_smul_sub lam hA
  have hp : ((u : X), (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X).closure u)
      ∈ (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X).closure.graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨u, rfl, rfl⟩
  have hcont : Continuous (fun q : X × X => (q.1, lam • q.1 - q.2)) :=
    continuous_fst.prodMk ((continuous_const.smul continuous_fst).sub continuous_snd)
  have hmap : ∀ p ∈ (⟨D, lam • D.subtype - A⟩ : X →ₗ.[𝕜] X).graph,
      (fun q : X × X => (q.1, lam • q.1 - q.2)) p ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).closure.graph := by
    rintro q hq
    obtain ⟨t, ht1, ht2⟩ := (LinearPMap.mem_graph_iff _).mp hq
    have ht2' : lam • (t : X) - A t = q.2 := ht2
    have he : (fun q : X × X => (q.1, lam • q.1 - q.2)) q = ((t : X), A t) := by
      refine Prod.ext ht1.symm ?_
      change lam • q.1 - q.2 = A t
      rw [← ht1, ← ht2']
      abel
    rw [he]
    exact LinearPMap.le_graph_of_le (⟨D, A⟩ : X →ₗ.[𝕜] X).le_closure
      ((⟨D, A⟩ : X →ₗ.[𝕜] X).mem_graph t)
  have hmem := mem_graph_of_mem_graph_closure
    (fun q : X × X => (q.1, lam • q.1 - q.2)) hcont hS hA.closure_isClosed hmap hp
  obtain ⟨v, hv1, hv2⟩ := (LinearPMap.mem_graph_iff _).mp hmem
  have hv1' : (v : X) = (u : X) := hv1
  refine ⟨hv1' ▸ v.2, ?_⟩
  have hsub : (⟨(u : X), hv1' ▸ v.2⟩ : (⟨D, A⟩ : X →ₗ.[𝕜] X).closure.domain) = v :=
    Subtype.ext hv1'.symm
  rw [hsub]
  exact hv2

/-- **If `B` is bounded by `A` in the graph norm, then `D(Ā) ⊆ D(B̄)`.**

A point of `D(Ā)` is a graph limit of points of the common domain `D`; along such a sequence
`‖B(yₙ - yₘ)‖ ≤ c₁ ‖yₙ - yₘ‖ + c₂ ‖A(yₙ - yₘ)‖` forces `B yₙ` to be Cauchy, and its limit
witnesses membership in `D(B̄)`. -/
theorem mem_closure_domain_of_norm_le [CompleteSpace X] {D : Submodule 𝕜 X} {A B : D →ₗ[𝕜] X}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hbd : ∀ y : D, ‖B y‖ ≤ c₁ * ‖(y : X)‖ + c₂ * ‖A y‖)
    (hA : (⟨D, A⟩ : X →ₗ.[𝕜] X).IsClosable)
    (hB : (⟨D, B⟩ : X →ₗ.[𝕜] X).IsClosable)
    (u : (⟨D, A⟩ : X →ₗ.[𝕜] X).closure.domain) :
    (u : X) ∈ (⟨D, B⟩ : X →ₗ.[𝕜] X).closure.domain := by
  have hp : ((u : X), (⟨D, A⟩ : X →ₗ.[𝕜] X).closure u)
      ∈ (⟨D, A⟩ : X →ₗ.[𝕜] X).closure.graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨u, rfl, rfl⟩
  rw [← hA.graph_closure_eq_closure_graph] at hp
  have hp' : ((u : X), (⟨D, A⟩ : X →ₗ.[𝕜] X).closure u)
      ∈ _root_.closure ((⟨D, A⟩ : X →ₗ.[𝕜] X).graph : Set (X × X)) := hp
  obtain ⟨q, hq, hqt⟩ := mem_closure_iff_seq_limit.mp hp'
  have hex : ∀ n, ∃ z : D, (z : X) = (q n).1 ∧ A z = (q n).2 := fun n =>
    (LinearPMap.mem_graph_iff (⟨D, A⟩ : X →ₗ.[𝕜] X)).mp (hq n)
  choose y hy1 hy2 using hex
  have hfst : Tendsto (fun n => ((y n : X))) atTop (𝓝 (u : X)) :=
    ((continuous_fst.tendsto _).comp hqt).congr fun n => (hy1 n).symm
  have hsnd : Tendsto (fun n => A (y n)) atTop
      (𝓝 ((⟨D, A⟩ : X →ₗ.[𝕜] X).closure u)) :=
    ((continuous_snd.tendsto _).comp hqt).congr fun n => (hy2 n).symm
  have h1 := hfst.cauchySeq
  have h2 := hsnd.cauchySeq
  have hBcauchy : CauchySeq fun n => B (y n) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp h1 (δ / (2 * (c₁ + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp h2 (δ / (2 * (c₂ + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have e1 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have e2 := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [dist_eq_norm] at e1 e2 ⊢
    have hkey : ‖B (y m) - B (y n)‖
        ≤ c₁ * ‖((y m : X)) - ((y n : X))‖ + c₂ * ‖A (y m) - A (y n)‖ := by
      have h := hbd (y m - y n)
      have eB : B (y m - y n) = B (y m) - B (y n) := B.map_sub _ _
      have eA : A (y m - y n) = A (y m) - A (y n) := A.map_sub _ _
      have eC : ((y m - y n : D) : X) = ((y m : X)) - ((y n : X)) := rfl
      rw [eB, eA, eC] at h
      exact h
    have hp1 : (0 : ℝ) < 2 * (c₁ + 1) := by positivity
    have hp2 : (0 : ℝ) < 2 * (c₂ + 1) := by positivity
    have h3 := mul_lt_mul_of_pos_right e1 hp1
    have h4 := mul_lt_mul_of_pos_right e2 hp2
    rw [div_mul_cancel₀ _ (ne_of_gt hp1)] at h3
    rw [div_mul_cancel₀ _ (ne_of_gt hp2)] at h4
    nlinarith [norm_nonneg (((y m : X)) - ((y n : X))), norm_nonneg (A (y m) - A (y n))]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hBcauchy
  have hmem : ((u : X), v) ∈ (⟨D, B⟩ : X →ₗ.[𝕜] X).graph.topologicalClosure := by
    refine mem_closure_of_tendsto (hfst.prodMk_nhds hv) (Eventually.of_forall fun n => ?_)
    exact (LinearPMap.mem_graph_iff (⟨D, B⟩ : X →ₗ.[𝕜] X)).mpr ⟨y n, rfl, rfl⟩
  rw [hB.graph_closure_eq_closure_graph] at hmem
  exact LinearPMap.mem_domain_iff.mpr ⟨v, hmem⟩

end LinearPMap
