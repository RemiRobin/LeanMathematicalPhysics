/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Implemented
import MathematicalPhysics.OperatorSemigroup.Core

/-!
# A core for the generator of the implemented semigroup

Let `P` be a `C₀`-semigroup on a Hilbert space `H`, with generator `A`, and let
`Φ t : x ↦ P t x (P t)⋆` be the implemented semigroup on the trace class `𝓢¹(H)`
(`C0Semigroup.implemented`).  Nothing identifies the domain of the generator of `Φ`
explicitly.  What one can identify is a **core**:

`D₀ = span { |u⟩⟨v| : u, v ∈ D(A) }`,

on which the generator acts by the product rule `|u⟩⟨v| ↦ |A u⟩⟨v| + |u⟩⟨A v|`, i.e. formally
`x ↦ A x + x A⋆`.  This is the general-semigroup fact behind step 2 of Lemma 3.2 of
Gondolf–Möbus–Rouzé, *Energy preserving evolutions over Bosonic systems* (arXiv:2307.13801),
where it is quoted from Davies.  There is nothing bosonic about it.

## Main definitions

* `C0Semigroup.genRankOneSet` — the matrix units `|u⟩⟨v|` with `u, v ∈ D(A)`.
* `C0Semigroup.genRankOneSpan` — their span, the subspace `D₀` above.

## Main results

* `C0Semigroup.genRankOneSpan_le_genDomain` — `D₀ ⊆ D(generator of Φ)`, from the product rule
  `C0Semigroup.hasGeneratorAt_implemented`.
* `C0Semigroup.dense_genRankOneSpan` — `D₀` is dense in `𝓢¹(H)`.
* `C0Semigroup.implemented_apply_mem_genRankOneSpan` — `D₀` is invariant under `Φ`.
* `C0Semigroup.hasCore_generator_implemented` — **`D₀` is a core for the generator of `Φ`**.
* `C0Semigroup.generator_implemented_mkRankOne` — the generator acts on a matrix unit by
  `|u⟩⟨v| ↦ |A u⟩⟨v| + |u⟩⟨A v|`.
* `C0Semigroup.exists_seq_tendsto_generator_implemented` — the sequential form.

## Implementation notes

Density of `D₀` is the only step with content.  The matrix units of a *Hilbert basis* span a
dense subspace (`dense_of_forall_rankOne_mem`), but the basis vectors need not lie in `D(A)`;
one goes through the closure of `D₀`, which contains every `|x⟩⟨y|` because `D(A)` is dense in
`H` (`C0Semigroup.dense_genDomain`) and `(y, x) ↦ |x⟩⟨y|` is jointly trace-norm continuous
(`TraceClassOp.tendsto_mkRankOne`).

The three hypotheses of `C0Semigroup.hasCore_of_invariant` are then in place, and the
invariance is the one-line computation `Φ t |u⟩⟨v| = |P t u⟩⟨P t v|` together with
`C0Semigroup.apply_mem_genDomain`.
-/

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace C0Semigroup

variable (P : C0Semigroup ℂ H)

/-- The matrix units `|u⟩⟨v|` whose ket and bra vectors both lie in the domain of the
generator of `P`. -/
def genRankOneSet : Set (TraceClassOp H) :=
  {x | ∃ u ∈ P.genDomain, ∃ v ∈ P.genDomain, x = TraceClassOp.mkRankOne v u}

/-- The subspace `D₀ = span { |u⟩⟨v| : u, v ∈ D(A) }` of `𝓢¹(H)`, the core of the generator of
the implemented semigroup. -/
noncomputable def genRankOneSpan : Submodule ℂ (TraceClassOp H) :=
  Submodule.span ℂ P.genRankOneSet

variable {P}

lemma mkRankOne_mem_genRankOneSpan {u v : H} (hu : u ∈ P.genDomain) (hv : v ∈ P.genDomain) :
    TraceClassOp.mkRankOne v u ∈ P.genRankOneSpan :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- **`D₀` lies in the domain of the generator of the implemented semigroup**, by the product
rule `hasGeneratorAt_implemented` and linearity. -/
theorem genRankOneSpan_le_genDomain (b : HilbertBasis ℕ ℂ H) :
    P.genRankOneSpan ≤ (P.implemented b).genDomain := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨u, ⟨a, hu⟩, v, ⟨c, hv⟩, rfl⟩
  exact ⟨_, P.hasGeneratorAt_implemented b hu hv⟩

/-- **`D₀` is dense in `𝓢¹(H)`.**

The closure of `D₀` contains *every* matrix unit `|x⟩⟨y|`, because `D(A)` is dense in `H` and
`(y, x) ↦ |x⟩⟨y|` is jointly continuous for the trace norm; in particular it contains the
matrix units of a Hilbert basis, so it is dense by `dense_of_forall_rankOne_mem`. -/
theorem dense_genRankOneSpan (b : HilbertBasis ℕ ℂ H) :
    Dense (P.genRankOneSpan : Set (TraceClassOp H)) := by
  have hall : ∀ y x : H,
      TraceClassOp.mkRankOne y x ∈ P.genRankOneSpan.topologicalClosure := by
    intro y x
    obtain ⟨f, hf, hfy⟩ := mem_closure_iff_seq_limit.mp (P.dense_genDomain y)
    obtain ⟨g, hg, hgx⟩ := mem_closure_iff_seq_limit.mp (P.dense_genDomain x)
    refine mem_closure_of_tendsto (TraceClassOp.tendsto_mkRankOne hfy hgx)
      (Eventually.of_forall fun k => ?_)
    exact mkRankOne_mem_genRankOneSpan (hg k) (hf k)
  have hdense : Dense ((P.genRankOneSpan.topologicalClosure : Submodule ℂ (TraceClassOp H)) :
      Set (TraceClassOp H)) := by
    refine dense_of_forall_rankOne_mem b fun m n x hx => ?_
    have hxe : x = TraceClassOp.mkRankOne (b n) (b m) :=
      TraceClassOp.toCLM_injective (by rw [hx, TraceClassOp.toCLM_mkRankOne])
    rw [hxe]
    exact hall _ _
  rw [Submodule.topologicalClosure_coe] at hdense
  exact dense_closure.mp hdense

/-- **`D₀` is invariant under the implemented semigroup**: `Φ t |u⟩⟨v| = |P t u⟩⟨P t v|`, and the
flow of `P` preserves `D(A)`. -/
theorem implemented_apply_mem_genRankOneSpan (b : HilbertBasis ℕ ℂ H) {t : ℝ} (ht : 0 ≤ t)
    {x : TraceClassOp H} (hx : x ∈ P.genRankOneSpan) :
    P.implemented b t x ∈ P.genRankOneSpan := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hz
      rw [P.implemented_apply_mkRankOne b t v u]
      exact mkRankOne_mem_genRankOneSpan (P.apply_mem_genDomain hu ht)
        (P.apply_mem_genDomain hv ht)
  | zero =>
      have e : P.implemented b t 0 = 0 := by simp
      rw [e]
      exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
      have e : P.implemented b t (y + z) = P.implemented b t y + P.implemented b t z := by simp
      rw [e]
      exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
      have e : P.implemented b t (c • y) = c • P.implemented b t y := by simp
      rw [e]
      exact Submodule.smul_mem _ c hy

/-- **The span of the matrix units with entries in `D(A)` is a core for the generator of the
implemented semigroup.**

This is Engel–Nagel II.1.7 (`C0Semigroup.hasCore_of_invariant`) applied to `Φ`: `D₀` sits in the
domain, is dense, and is invariant.  It is the statement quoted from Davies in step 2 of Lemma
3.2 of Gondolf–Möbus–Rouzé. -/
theorem hasCore_generator_implemented (b : HilbertBasis ℕ ℂ H) :
    (P.implemented b).generator.HasCore P.genRankOneSpan :=
  hasCore_of_invariant (genRankOneSpan_le_genDomain b) (dense_genRankOneSpan b)
    fun _t ht _x hx => implemented_apply_mem_genRankOneSpan b ht hx

/-- **The generator of the implemented semigroup on a matrix unit**: `|u⟩⟨v| ↦ |A u⟩⟨v| +
|u⟩⟨A v|`, formally `x ↦ A x + x A⋆`.

Beware the bra slot: the value is `|u⟩⟨A v|`, not `|u⟩⟨A⋆ v|`.  The rank-one map is
conjugate-linear in the bra vector, and the orbit `t ↦ P t v` sits there unconjugated. -/
theorem generator_implemented_mkRankOne (b : HilbertBasis ℕ ℂ H) {u a v c : H}
    (hu : P.HasGeneratorAt u a) (hv : P.HasGeneratorAt v c)
    (hmem : TraceClassOp.mkRankOne v u ∈ (P.implemented b).genDomain) :
    (P.implemented b).generator ⟨TraceClassOp.mkRankOne v u, hmem⟩
      = TraceClassOp.mkRankOne v a + TraceClassOp.mkRankOne c u :=
  generator_eq _ (P.hasGeneratorAt_implemented b hu hv)

/-- **The sequential form of the core property for the implemented semigroup.**  Every `x` in
the domain of the generator of `Φ` is a trace-norm limit of finite sums of matrix units with
entries in `D(A)`, along which the generator converges as well. -/
theorem exists_seq_tendsto_generator_implemented (b : HilbertBasis ℕ ℂ H)
    (x : (P.implemented b).genDomain) :
    ∃ u : ℕ → TraceClassOp H, ∃ v : ℕ → TraceClassOp H, (∀ n, u n ∈ P.genRankOneSpan) ∧
      (∀ n, (P.implemented b).HasGeneratorAt (u n) (v n)) ∧
      Tendsto u atTop (𝓝 (x : TraceClassOp H)) ∧
        Tendsto v atTop (𝓝 ((P.implemented b).generator x)) :=
  exists_seq_tendsto_generator (genRankOneSpan_le_genDomain b) (dense_genRankOneSpan b)
    (fun _t ht _y hy => implemented_apply_mem_genRankOneSpan b ht hy) x

end C0Semigroup
