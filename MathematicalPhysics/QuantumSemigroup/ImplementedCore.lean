/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Implemented
import MathematicalPhysics.OperatorSemigroup.Core
import MathematicalPhysics.OperatorSemigroup.Laplace
import MathematicalPhysics.OperatorSemigroup.TrotterKato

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
* `TraceClassOp.dense_span_mkRankOne` — the span of the matrix units `|x⟩⟨y|` with `x, y` in
  any dense subset of `H` is dense in `𝓢¹(H)`.
* `C0Semigroup.dense_genRankOneSpan` — `D₀` is dense in `𝓢¹(H)`, the case `O = D(A)`.
* `C0Semigroup.implemented_apply_mem_genRankOneSpan` — `D₀` is invariant under `Φ`.
* `C0Semigroup.hasCore_generator_implemented` — **`D₀` is a core for the generator of `Φ`**.
* `C0Semigroup.generator_implemented_mkRankOne` — the generator acts on a matrix unit by
  `|u⟩⟨v| ↦ |A u⟩⟨v| + |u⟩⟨A v|`.
* `C0Semigroup.exists_seq_tendsto_generator_implemented` — the sequential form.

The paper's own form of the core uses the resolvent `R = R(lam, A)` (here the Laplace transform
`C0Semigroup.laplace`) instead of `D(A)`:

* `C0Semigroup.sandwichLaplaceRange` — the subspace `D₁ = { R x R⋆ : x ∈ 𝓢¹(H) }`.
* `C0Semigroup.hasGeneratorAt_implemented_sandwichLaplace` — on `D₁` the generator is the
  **bounded** expression `R x R⋆ ↦ (lam R - 1) x R⋆ + R x (lam R - 1)⋆`.
* `C0Semigroup.hasCore_sandwichLaplaceRange` — **`D₁` is a core** as well.

Finally, this is the first file that sees both `C0Semigroup.laplace` and the positive cone of
`𝓢¹(H)`, so it is also where `C0Semigroup.isPositivityPreserving_laplace` lives — the resolvent
of a positivity-preserving semigroup on `𝓢¹(H)` preserves positivity, Equation (32) of the
paper.  (`QuantumSemigroup/Basic.lean`, the natural home, does not reach
`OperatorSemigroup/Laplace.lean`, and importing the whole generation theory there would make
`Bosonic/Fock/Embed.lean` and everything above it depend on it.)

## Implementation notes

Density of `D₀` is the only step with content, and it is proved for an arbitrary dense set `O`
in place of `D(A)` (`TraceClassOp.dense_span_mkRankOne`).  The matrix units of a *Hilbert basis*
span a dense subspace (`dense_of_forall_rankOne_mem`), but the basis vectors need not lie in
`O`; one goes through the closure of the span, which contains every `|x⟩⟨y|` because `O` is
dense in `H` and `(y, x) ↦ |x⟩⟨y|` is jointly trace-norm continuous
(`TraceClassOp.tendsto_mkRankOne`).

The three hypotheses of `C0Semigroup.hasCore_of_invariant` are then in place, and the
invariance is the one-line computation `Φ t |u⟩⟨v| = |P t u⟩⟨P t v|` together with
`C0Semigroup.apply_mem_genDomain`.

For `D₁` the same three hypotheses are checked differently.  That `D₁` sits in the domain, with
the bounded formula above, is proved on matrix units and then extended to all of `𝓢¹(H)` by
`C0Semigroup.hasGeneratorAt_of_forall_mkRankOne`: the set where a pair of bounded operators
satisfies the generator relation is a closed subspace, being the preimage of the (closed) graph
of the generator.  Density comes from `D(A)` being the range of `R`, and invariance from
`C0Semigroup.apply_laplace`, which says the semigroup commutes with its resolvent.
-/

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### Density of the span of the matrix units over a dense set -/

namespace TraceClassOp

/-- **The span of the matrix units `|x⟩⟨y|` with `x, y` in a dense set `O` is dense in
`𝓢¹(H)`.**

The closure of the span contains *every* `|x⟩⟨y|`, because `(y, x) ↦ |x⟩⟨y|` is jointly
trace-norm continuous, and in particular the matrix units of a Hilbert basis.
`C0Semigroup.dense_genRankOneSpan` below is the special case `O = D(A)`. -/
theorem dense_span_mkRankOne (b : HilbertBasis ι ℂ H) {O : Set H} (hO : Dense O) :
    Dense ((Submodule.span ℂ {z : TraceClassOp H | ∃ y ∈ O, ∃ x ∈ O, z = mkRankOne y x} :
      Submodule ℂ (TraceClassOp H)) : Set (TraceClassOp H)) := by
  set D : Submodule ℂ (TraceClassOp H) :=
    Submodule.span ℂ {z : TraceClassOp H | ∃ y ∈ O, ∃ x ∈ O, z = mkRankOne y x} with hD
  have hmem : ∀ y ∈ O, ∀ x ∈ O, mkRankOne y x ∈ D := fun y hy x hx =>
    Submodule.subset_span ⟨y, hy, x, hx, rfl⟩
  have hall : ∀ y x : H, mkRankOne y x ∈ D.topologicalClosure := by
    intro y x
    obtain ⟨f, hf, hfy⟩ := mem_closure_iff_seq_limit.mp (hO y)
    obtain ⟨g, hg, hgx⟩ := mem_closure_iff_seq_limit.mp (hO x)
    exact mem_closure_of_tendsto (tendsto_mkRankOne hfy hgx)
      (Eventually.of_forall fun k => hmem _ (hf k) _ (hg k))
  have hdense : Dense ((D.topologicalClosure : Submodule ℂ (TraceClassOp H)) :
      Set (TraceClassOp H)) := by
    refine dense_of_forall_rankOne_mem b fun m n y hy => ?_
    have hye : y = mkRankOne (b n) (b m) := toCLM_injective (by rw [hy, toCLM_mkRankOne])
    rw [hye]
    exact hall _ _
  rw [Submodule.topologicalClosure_coe] at hdense
  exact dense_closure.mp hdense

end TraceClassOp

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
theorem genRankOneSpan_le_genDomain (b : HilbertBasis ι ℂ H) :
    P.genRankOneSpan ≤ (P.implemented b).genDomain := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨u, ⟨a, hu⟩, v, ⟨c, hv⟩, rfl⟩
  exact ⟨_, P.hasGeneratorAt_implemented b hu hv⟩

/-- **`D₀` is dense in `𝓢¹(H)`.**

The case `O = D(A)` of `TraceClassOp.dense_span_mkRankOne`, using that the domain of the
generator is dense (`C0Semigroup.dense_genDomain`). -/
theorem dense_genRankOneSpan (b : HilbertBasis ι ℂ H) :
    Dense (P.genRankOneSpan : Set (TraceClassOp H)) := by
  have hset : {z : TraceClassOp H | ∃ y ∈ (P.genDomain : Set H), ∃ x ∈ (P.genDomain : Set H),
      z = TraceClassOp.mkRankOne y x} = P.genRankOneSet :=
    Set.ext fun _ => ⟨fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, h⟩,
      fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h⟩⟩
  have h := TraceClassOp.dense_span_mkRankOne b P.dense_genDomain
  rw [hset] at h
  exact h

/-- **`D₀` is invariant under the implemented semigroup**: `Φ t |u⟩⟨v| = |P t u⟩⟨P t v|`, and the
flow of `P` preserves `D(A)`. -/
theorem implemented_apply_mem_genRankOneSpan (b : HilbertBasis ι ℂ H) {t : ℝ} (ht : 0 ≤ t)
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
theorem hasCore_generator_implemented (b : HilbertBasis ι ℂ H) :
    (P.implemented b).generator.HasCore P.genRankOneSpan :=
  hasCore_of_invariant (genRankOneSpan_le_genDomain b) (dense_genRankOneSpan b)
    fun _t ht _x hx => implemented_apply_mem_genRankOneSpan b ht hx

/-- **The generator of the implemented semigroup on a matrix unit**: `|u⟩⟨v| ↦ |A u⟩⟨v| +
|u⟩⟨A v|`, formally `x ↦ A x + x A⋆`.

Beware the bra slot: the value is `|u⟩⟨A v|`, not `|u⟩⟨A⋆ v|`.  The rank-one map is
conjugate-linear in the bra vector, and the orbit `t ↦ P t v` sits there unconjugated. -/
theorem generator_implemented_mkRankOne (b : HilbertBasis ι ℂ H) {u a v c : H}
    (hu : P.HasGeneratorAt u a) (hv : P.HasGeneratorAt v c)
    (hmem : TraceClassOp.mkRankOne v u ∈ (P.implemented b).genDomain) :
    (P.implemented b).generator ⟨TraceClassOp.mkRankOne v u, hmem⟩
      = TraceClassOp.mkRankOne v a + TraceClassOp.mkRankOne c u :=
  generator_eq _ (P.hasGeneratorAt_implemented b hu hv)

/-- **The sequential form of the core property for the implemented semigroup.**  Every `x` in
the domain of the generator of `Φ` is a trace-norm limit of finite sums of matrix units with
entries in `D(A)`, along which the generator converges as well. -/
theorem exists_seq_tendsto_generator_implemented (b : HilbertBasis ι ℂ H)
    (x : (P.implemented b).genDomain) :
    ∃ u : ℕ → TraceClassOp H, ∃ v : ℕ → TraceClassOp H, (∀ n, u n ∈ P.genRankOneSpan) ∧
      (∀ n, (P.implemented b).HasGeneratorAt (u n) (v n)) ∧
      Tendsto u atTop (𝓝 (x : TraceClassOp H)) ∧
        Tendsto v atTop (𝓝 ((P.implemented b).generator x)) :=
  exists_seq_tendsto_generator (genRankOneSpan_le_genDomain b) (dense_genRankOneSpan b)
    (fun _t ht _y hy => implemented_apply_mem_genRankOneSpan b ht hy) x

/-! ### A closed linear condition is decided on the matrix units -/

/-- **A pair of bounded operators that satisfies the generator relation on every matrix unit
satisfies it everywhere.**

The set where `Φ.HasGeneratorAt (S x) (B x)` holds is a submodule (both maps are linear, and the
relation is linear in the pair), and it is closed, because it is the preimage of the graph of the
generator — a closed set (`C0Semigroup.isClosed_generator`) — under the continuous map
`x ↦ (S x, B x)`.  The matrix units span a dense subspace, so it is everything. -/
theorem hasGeneratorAt_of_forall_mkRankOne (b : HilbertBasis ι ℂ H)
    {Φ : C0Semigroup ℂ (TraceClassOp H)} (S B : TraceClassOp H →L[ℂ] TraceClassOp H)
    (h : ∀ v u : H, Φ.HasGeneratorAt (S (TraceClassOp.mkRankOne v u))
      (B (TraceClassOp.mkRankOne v u))) (x : TraceClassOp H) :
    Φ.HasGeneratorAt (S x) (B x) := by
  let good : Submodule ℂ (TraceClassOp H) :=
    { carrier := {z | Φ.HasGeneratorAt (S z) (B z)}
      zero_mem' := by
        have e : S 0 = 0 := by simp
        have e' : B 0 = 0 := by simp
        change Φ.HasGeneratorAt (S 0) (B 0)
        rw [e, e']
        exact Φ.hasGeneratorAt_zero
      add_mem' := fun {a c} ha hc => by
        have e : S (a + c) = S a + S c := by simp
        have e' : B (a + c) = B a + B c := by simp
        change Φ.HasGeneratorAt (S (a + c)) (B (a + c))
        rw [e, e']
        exact HasGeneratorAt.add ha hc
      smul_mem' := fun r a ha => by
        have e : S (r • a) = r • S a := by simp
        have e' : B (r • a) = r • B a := by simp
        change Φ.HasGeneratorAt (S (r • a)) (B (r • a))
        rw [e, e']
        exact HasGeneratorAt.const_smul ha r }
  have hclosed : IsClosed ((good : Submodule ℂ (TraceClassOp H)) : Set (TraceClassOp H)) := by
    have he : ((good : Submodule ℂ (TraceClassOp H)) : Set (TraceClassOp H))
        = (fun z => (S z, B z)) ⁻¹'
          (Φ.generator.graph : Set (TraceClassOp H × TraceClassOp H)) := by
      ext z
      exact Φ.hasGeneratorAt_iff_mem_graph
    rw [he]
    exact IsClosed.preimage (S.continuous.prodMk B.continuous) Φ.isClosed_generator
  have hdense : Dense ((good : Submodule ℂ (TraceClassOp H)) : Set (TraceClassOp H)) := by
    refine dense_of_forall_rankOne_mem b fun m n y hy => ?_
    have hye : y = TraceClassOp.mkRankOne (b n) (b m) :=
      TraceClassOp.toCLM_injective (by rw [hy, TraceClassOp.toCLM_mkRankOne])
    rw [hye]
    exact h _ _
  have huniv : ((good : Submodule ℂ (TraceClassOp H)) : Set (TraceClassOp H)) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  exact Set.eq_univ_iff_forall.mp huniv x

/-! ### The paper's form of the core: the range of `x ↦ R x R⋆` -/

variable (P : C0Semigroup ℂ H)
variable {Mb wb lam : ℝ}

/-- The bounded operator `A R(lam) = lam R(lam) - 1`: the generator applied to the resolvent.
It is bounded even though `A` is not, because `R(lam)` maps into `D(A)`. -/
noncomputable def laplaceGen (hT : P.HasExpBound Mb wb) (hlam : wb < lam) : H →L[ℂ] H :=
  (lam : ℂ) • laplace hT hlam - 1

variable {P}

lemma laplaceGen_apply (hT : P.HasExpBound Mb wb) (hlam : wb < lam) (y : H) :
    P.laplaceGen hT hlam y = lam • laplace hT hlam y - y := by
  have e : P.laplaceGen hT hlam y = (lam : ℂ) • laplace hT hlam y - y := rfl
  rw [e, RCLike.real_smul_eq_coe_smul (K := ℂ) lam (laplace hT hlam y)]
  rfl

/-- **`A R(lam) y = (lam R(lam) - 1) y`**, in the form of the generator relation. -/
theorem hasGeneratorAt_laplaceGen (hT : P.HasExpBound Mb wb) (hlam : wb < lam) (y : H) :
    P.HasGeneratorAt (laplace hT hlam y) (P.laplaceGen hT hlam y) := by
  rw [laplaceGen_apply, laplace_apply]
  exact hT.hasGeneratorAt_laplaceFun hlam y

variable (P)

/-- The bounded operator `x ↦ R(lam) x R(lam)⋆` on `𝓢¹(H)`; its range is the subspace `D₁` of
step 2 of Lemma 3.2 of Gondolf–Möbus–Rouzé. -/
noncomputable def sandwichLaplace (hT : P.HasExpBound Mb wb) (hlam : wb < lam) :
    TraceClassOp H →L[ℂ] TraceClassOp H :=
  TraceClassOp.sandwich (laplace hT hlam) (star (laplace hT hlam))

/-- The **bounded** expression for the generator of the implemented semigroup on `D₁`:
`x ↦ (lam R - 1) x R⋆ + R x (lam R - 1)⋆`, i.e. `(A R) x R⋆ + R x (A R)⋆`. -/
noncomputable def sandwichLaplaceGen (hT : P.HasExpBound Mb wb) (hlam : wb < lam) :
    TraceClassOp H →L[ℂ] TraceClassOp H :=
  TraceClassOp.sandwich (P.laplaceGen hT hlam) (star (laplace hT hlam))
    + TraceClassOp.sandwich (laplace hT hlam) (star (P.laplaceGen hT hlam))

/-- The subspace `D₁ = { R x R⋆ : x ∈ 𝓢¹(H) }`. -/
noncomputable def sandwichLaplaceRange (hT : P.HasExpBound Mb wb) (hlam : wb < lam) :
    Submodule ℂ (TraceClassOp H) :=
  LinearMap.range (P.sandwichLaplace hT hlam).toLinearMap

variable {P}

lemma mem_sandwichLaplaceRange (hT : P.HasExpBound Mb wb) (hlam : wb < lam)
    (x : TraceClassOp H) :
    P.sandwichLaplace hT hlam x ∈ P.sandwichLaplaceRange hT hlam := ⟨x, rfl⟩

/-- **The generator of the implemented semigroup on `D₁` is the bounded expression
`x ↦ (lam R - 1) x R⋆ + R x (lam R - 1)⋆`.**

On a matrix unit this is the product rule `hasGeneratorAt_implemented` applied to
`R u, R v ∈ D(A)`; the general case follows because both sides are bounded operators of `x` and
the relation is closed (`hasGeneratorAt_of_forall_mkRankOne`). -/
theorem hasGeneratorAt_implemented_sandwichLaplace (b : HilbertBasis ι ℂ H)
    (hT : P.HasExpBound Mb wb) (hlam : wb < lam) (x : TraceClassOp H) :
    (P.implemented b).HasGeneratorAt (P.sandwichLaplace hT hlam x)
      (P.sandwichLaplaceGen hT hlam x) := by
  refine hasGeneratorAt_of_forall_mkRankOne b _ _ (fun v u => ?_) x
  have hS : P.sandwichLaplace hT hlam (TraceClassOp.mkRankOne v u)
      = TraceClassOp.mkRankOne (laplace hT hlam v) (laplace hT hlam u) := by
    rw [sandwichLaplace, TraceClassOp.sandwich_mkRankOne, star_star]
  have hB : P.sandwichLaplaceGen hT hlam (TraceClassOp.mkRankOne v u)
      = TraceClassOp.mkRankOne (laplace hT hlam v) (P.laplaceGen hT hlam u)
        + TraceClassOp.mkRankOne (P.laplaceGen hT hlam v) (laplace hT hlam u) := by
    rw [sandwichLaplaceGen]
    have e : (TraceClassOp.sandwich (P.laplaceGen hT hlam) (star (laplace hT hlam))
        + TraceClassOp.sandwich (laplace hT hlam) (star (P.laplaceGen hT hlam)))
          (TraceClassOp.mkRankOne v u)
        = TraceClassOp.sandwich (P.laplaceGen hT hlam) (star (laplace hT hlam))
            (TraceClassOp.mkRankOne v u)
          + TraceClassOp.sandwich (laplace hT hlam) (star (P.laplaceGen hT hlam))
            (TraceClassOp.mkRankOne v u) := by simp
    rw [e, TraceClassOp.sandwich_mkRankOne, TraceClassOp.sandwich_mkRankOne, star_star, star_star]
  rw [hS, hB]
  exact P.hasGeneratorAt_implemented b (hasGeneratorAt_laplaceGen hT hlam u)
    (hasGeneratorAt_laplaceGen hT hlam v)

/-- `D₁` lies in the domain of the generator of the implemented semigroup. -/
theorem sandwichLaplaceRange_le_genDomain (b : HilbertBasis ι ℂ H) (hT : P.HasExpBound Mb wb)
    (hlam : wb < lam) : P.sandwichLaplaceRange hT hlam ≤ (P.implemented b).genDomain := by
  rintro z ⟨x, rfl⟩
  exact ⟨_, hasGeneratorAt_implemented_sandwichLaplace b hT hlam x⟩

/-- Every point of `D(A)` is in the range of the resolvent: `R (lam x - A x) = x`. -/
theorem exists_laplace_eq (hT : P.HasExpBound Mb wb) (hlam : wb < lam) {x : H}
    (hx : x ∈ P.genDomain) : ∃ y : H, laplace hT hlam y = x :=
  ⟨lam • x - P.generator ⟨x, hx⟩, laplace_generator hT hlam ⟨x, hx⟩⟩

/-- **`D₁` is dense in `𝓢¹(H)`.**  It contains every `|x⟩⟨y|` with `x, y ∈ D(A)`, because
`D(A)` is the range of the resolvent, and those are dense. -/
theorem dense_sandwichLaplaceRange (b : HilbertBasis ι ℂ H) (hT : P.HasExpBound Mb wb)
    (hlam : wb < lam) :
    Dense ((P.sandwichLaplaceRange hT hlam : Submodule ℂ (TraceClassOp H)) :
      Set (TraceClassOp H)) := by
  have hgen : ∀ y x : H, y ∈ P.genDomain → x ∈ P.genDomain →
      TraceClassOp.mkRankOne y x ∈ P.sandwichLaplaceRange hT hlam := by
    intro y x hy hx
    obtain ⟨y', rfl⟩ := exists_laplace_eq hT hlam hy
    obtain ⟨x', rfl⟩ := exists_laplace_eq hT hlam hx
    refine ⟨TraceClassOp.mkRankOne y' x', ?_⟩
    change P.sandwichLaplace hT hlam (TraceClassOp.mkRankOne y' x') = _
    rw [sandwichLaplace, TraceClassOp.sandwich_mkRankOne, star_star]
  have hall : ∀ y x : H,
      TraceClassOp.mkRankOne y x ∈ (P.sandwichLaplaceRange hT hlam).topologicalClosure := by
    intro y x
    obtain ⟨f, hf, hfy⟩ := mem_closure_iff_seq_limit.mp (P.dense_genDomain y)
    obtain ⟨g, hg, hgx⟩ := mem_closure_iff_seq_limit.mp (P.dense_genDomain x)
    exact mem_closure_of_tendsto (TraceClassOp.tendsto_mkRankOne hfy hgx)
      (Eventually.of_forall fun k => hgen _ _ (hf k) (hg k))
  have hdense : Dense (((P.sandwichLaplaceRange hT hlam).topologicalClosure :
      Submodule ℂ (TraceClassOp H)) : Set (TraceClassOp H)) := by
    refine dense_of_forall_rankOne_mem b fun m n y hy => ?_
    have hye : y = TraceClassOp.mkRankOne (b n) (b m) :=
      TraceClassOp.toCLM_injective (by rw [hy, TraceClassOp.toCLM_mkRankOne])
    rw [hye]
    exact hall _ _
  rw [Submodule.topologicalClosure_coe] at hdense
  exact dense_closure.mp hdense

/-- **The implemented semigroup commutes with `x ↦ R x R⋆`**, because the semigroup commutes
with its resolvent (`C0Semigroup.apply_laplace`) and hence so do the adjoints. -/
theorem implemented_sandwichLaplace (b : HilbertBasis ι ℂ H) (hT : P.HasExpBound Mb wb)
    (hlam : wb < lam) {t : ℝ} (ht : 0 ≤ t) (x : TraceClassOp H) :
    P.implemented b t (P.sandwichLaplace hT hlam x)
      = P.sandwichLaplace hT hlam (P.implemented b t x) := by
  have hcomm : P t * laplace hT hlam = laplace hT hlam * P t := by
    ext y
    simpa [mul_apply_eq_comp] using apply_laplace hT hlam ht y
  have hcomm' : star (laplace hT hlam) * star (P t) = star (P t) * star (laplace hT hlam) := by
    rw [← star_mul, ← star_mul, hcomm]
  refine TraceClassOp.toCLM_injective ?_
  rw [implemented_apply, toCLM_implementedFamily, sandwichLaplace, TraceClassOp.toCLM_sandwich,
    TraceClassOp.toCLM_sandwich, toCLM_implementedFamily]
  have e : P t * (laplace hT hlam * x.toCLM * star (laplace hT hlam)) * star (P t)
      = P t * laplace hT hlam * x.toCLM * (star (laplace hT hlam) * star (P t)) := by
    noncomm_ring
  rw [e, hcomm, hcomm']
  noncomm_ring

/-- **`D₁` is invariant under the implemented semigroup.** -/
theorem implemented_apply_mem_sandwichLaplaceRange (b : HilbertBasis ι ℂ H)
    (hT : P.HasExpBound Mb wb) (hlam : wb < lam) {t : ℝ} (ht : 0 ≤ t) {z : TraceClassOp H}
    (hz : z ∈ P.sandwichLaplaceRange hT hlam) :
    P.implemented b t z ∈ P.sandwichLaplaceRange hT hlam := by
  obtain ⟨x, rfl⟩ := hz
  refine ⟨P.implemented b t x, ?_⟩
  change P.sandwichLaplace hT hlam (P.implemented b t x) = P.implemented b t _
  exact (implemented_sandwichLaplace b hT hlam ht x).symm

/-- **The paper's core.**  `D₁ = { R x R⋆ : x ∈ 𝓢¹(H) }` is a core for the generator of the
implemented semigroup, and on it the generator is the *bounded* expression
`R x R⋆ ↦ (lam R - 1) x R⋆ + R x (lam R - 1)⋆`
(`C0Semigroup.hasGeneratorAt_implemented_sandwichLaplace`).

This is the statement of step 2 of Lemma 3.2 of Gondolf–Möbus–Rouzé. -/
theorem hasCore_sandwichLaplaceRange (b : HilbertBasis ι ℂ H) (hT : P.HasExpBound Mb wb)
    (hlam : wb < lam) :
    (P.implemented b).generator.HasCore (P.sandwichLaplaceRange hT hlam) :=
  hasCore_of_invariant (sandwichLaplaceRange_le_genDomain b hT hlam)
    (dense_sandwichLaplaceRange b hT hlam)
    fun _t ht _z hz => implemented_apply_mem_sandwichLaplaceRange b hT hlam ht hz

/-! ### The resolvent of a positivity-preserving semigroup on `𝓢¹(H)` -/

section Positivity

open MeasureTheory
open scoped ComplexOrder

/-- **The resolvent of a positivity-preserving `C₀`-semigroup on `𝓢¹(H)` preserves
positivity.**  This is Equation (32) of Gondolf–Möbus–Rouzé: `R(λ) x = ∫₀^∞ e^{-λ s} Φ_s x ds`
is a Bochner integral of positive operators, so `TraceClassOp.nonneg_toCLM_integral` applies. -/
theorem isPositivityPreserving_laplace {T : C0Semigroup ℂ (TraceClassOp H)} {M w lam : ℝ}
    (hT : T.HasExpBound M w) (hlam : w < lam)
    (hpos : ∀ t : ℝ, 0 ≤ t → IsPositivityPreserving (T t)) :
    IsPositivityPreserving (C0Semigroup.laplace hT hlam) := by
  intro y hy
  rw [laplace_apply, laplaceFun]
  refine TraceClassOp.nonneg_toCLM_integral (hT.integrableOn hlam y le_rfl) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h1 : 0 ≤ (T t y).toCLM := hpos t (le_of_lt ht) y hy
  have e : Real.exp (-(lam * t)) • T t y = ((Real.exp (-(lam * t)) : ℝ) : ℂ) • T t y :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [e, TraceClassOp.toCLM_smul, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h1).smul_of_nonneg
    (RCLike.ofReal_nonneg.mpr (Real.exp_nonneg _))

end Positivity

end C0Semigroup

/-! ### Weak convergence against a trace-norm convergent sequence -/

namespace TraceClassOp

/-- `‖T ↦ ⟪v, T v⟫‖ ≤ ‖v‖²`. -/
theorem norm_innerTC_le (v : H) : ‖innerTC (H := H) v‖ ≤ ‖v‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => by
    rw [innerTC_apply]
    calc ‖inner ℂ v (T.toCLM v)‖ ≤ ‖v‖ * ‖T.toCLM v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T.toCLM‖ * ‖v‖) := by gcongr; exact T.toCLM.le_opNorm v
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by gcongr; exact TraceClassOp.norm_toCLM_le T
      _ = ‖v‖ * ‖v‖ * ‖T‖ := by ring

/-- **`⟪z_n, T_n z_n⟫ → ⟪z, T z⟫`** when `T_n → T` in *trace norm* and `z_n ⇀ z` weakly with
`‖z_n‖ ≤ C`.

Weak convergence is not enough against a merely bounded operator; it is enough against a
trace-class one, because the matrix units `|x⟩⟨y|` span a dense subspace of `𝓢¹(H)` and on a
matrix unit the pairing splits as `⟪y, z_n⟫ ⟪z_n, x⟫`, a product of two convergent scalars.
The uniform bound `‖T ↦ ⟪z_n, T z_n⟫‖ ≤ C²` extends the convergence from the matrix units to
all of `𝓢¹(H)`, and the passage from `T` to `T_n` costs `C² ‖T_n - T‖ ≤ C² ‖T_n - T‖₁`. -/
theorem tendsto_inner_of_tendsto_of_weak {ι : Type*} (bs : HilbertBasis ι ℂ H)
    {T : ℕ → TraceClassOp H} {T₀ : TraceClassOp H} (hT : Tendsto T atTop (𝓝 T₀))
    {z : ℕ → H} {z₀ : H} {C : ℝ} (hCz : ∀ n, ‖z n‖ ≤ C)
    (hw : ∀ y : H, Tendsto (fun n => (inner ℂ y (z n) : ℂ)) atTop (𝓝 (inner ℂ y z₀))) :
    Tendsto (fun n => (inner ℂ (z n) ((T n).toCLM (z n)) : ℂ)) atTop
      (𝓝 (inner ℂ z₀ (T₀.toCLM z₀))) := by
  have hC0 : (0 : ℝ) ≤ C := (norm_nonneg _).trans (hCz 0)
  -- the weak limit obeys the same bound
  have hz₀ : ‖z₀‖ ≤ C := by
    have hlim : Tendsto (fun n => ‖(inner ℂ z₀ (z n) : ℂ)‖) atTop
        (𝓝 ‖(inner ℂ z₀ z₀ : ℂ)‖) := (continuous_norm.tendsto _).comp (hw z₀)
    have hb : ∀ n, ‖(inner ℂ z₀ (z n) : ℂ)‖ ≤ ‖z₀‖ * C :=
      fun n => (norm_inner_le_norm _ _).trans (by gcongr; exact hCz n)
    have hle : ‖(inner ℂ z₀ z₀ : ℂ)‖ ≤ ‖z₀‖ * C :=
      le_of_tendsto hlim (Eventually.of_forall hb)
    have heq : ‖(inner ℂ z₀ z₀ : ℂ)‖ = ‖z₀‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp
    rw [heq] at hle
    rcases eq_or_lt_of_le (norm_nonneg z₀) with h0 | h0
    · rw [← h0]; exact hC0
    · nlinarith
  -- step 1: replace `T n` by `T₀`
  have hstep1 : Tendsto (fun n => innerTC (z n) (T n) - innerTC (z n) T₀) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ n, ‖innerTC (z n) (T n) - innerTC (z n) T₀‖ ≤ C * C * ‖T n - T₀‖ := by
      intro n
      rw [← map_sub]
      refine ((innerTC (z n)).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((norm_innerTC_le (z n)).trans (by gcongr <;> exact hCz n)) (norm_nonneg _)
    have hz : Tendsto (fun n => C * C * ‖T n - T₀‖) atTop (𝓝 (C * C * 0)) :=
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hT)
    rw [mul_zero] at hz
    exact squeeze_zero (fun n => norm_nonneg _) hb hz
  -- step 2: `⟪z n, T₀ z n⟫ → ⟪z₀, T₀ z₀⟫`
  have hstep2 : Tendsto (fun n => innerTC (z n) T₀) atTop (𝓝 (innerTC z₀ T₀)) := by
    refine ContinuousLinearMap.tendsto_apply_of_dense_of_norm_sub_le
      (Φ := fun n => innerTC (z n)) (Φ₀ := innerTC z₀) (C := C * C + C * C) (fun n => ?_)
      (TraceClassOp.dense_span_mkRankOne bs (dense_univ (X := H))) ?_ T₀
    · refine (norm_sub_le _ _).trans ?_
      have h1 := (norm_innerTC_le (z n)).trans
        (mul_le_mul (hCz n) (hCz n) (norm_nonneg _) hC0)
      have h2 := (norm_innerTC_le z₀).trans (mul_le_mul hz₀ hz₀ (norm_nonneg _) hC0)
      linarith
    · intro W hW
      induction hW using Submodule.span_induction with
      | mem w hw' =>
          obtain ⟨y, -, x, -, rfl⟩ := hw'
          have hval : ∀ u : H, innerTC u (TraceClassOp.mkRankOne y x)
              = (inner ℂ y u : ℂ) * inner ℂ u x := by
            intro u
            rw [innerTC_apply, TraceClassOp.toCLM_mkRankOne, rankOne_apply, inner_smul_right]
          simp only [hval]
          have hx : Tendsto (fun n => (inner ℂ (z n) x : ℂ)) atTop (𝓝 (inner ℂ z₀ x)) := by
            have hc := (Complex.continuous_conj.tendsto _).comp (hw x)
            simp only [Function.comp_def, inner_conj_symm] at hc
            exact hc
          exact (hw y).mul hx
      | zero => simp
      | add w w' _ _ hww hww' => simpa [inner_add_right] using hww.add hww'
      | smul c w _ hww => simpa [inner_smul_right] using hww.const_smul c
  have := hstep1.add hstep2
  simpa using this

end TraceClassOp
