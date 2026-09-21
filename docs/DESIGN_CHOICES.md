# Design choices in the Lean development, and what is debatable

This records the decisions that shaped the formalisation, why each was taken, and which of them a
reader might reasonably want taken differently. It is meant to be read before auditing the code.

Conventions used throughout: no `sorry` anywhere; every headline result is checked with
`#print axioms` and depends only on `propext, Classical.choice, Quot.sound`; anything not proved is
an explicit hypothesis with a name, never a hole.

---

## 1. Library architecture

### 1.1 Four application-independent layers, one application layer

`OperatorSemigroup/`, `TraceClass/`, `Weighted/` and `QuantumSemigroup/` contain no bosonic
content and do not import `Bosonic/`. This was enforced continuously: roughly a dozen lemmas that
were first proved inside a bosonic file have been relocated downwards in five consolidation passes.

*Why.* Most of what this development contains is not about bosons — `C₀`-semigroup theory and the
trace class are missing from Mathlib entirely — and the value of that part depends on its being
usable without the rest.

*Debatable.* The relocation passes cost real time and caused the only recurring class of merge
problem (see §5.2). A flatter layout would have been cheaper to build and worse to publish.

### 1.2 Scalars are `[RCLike 𝕜]` wherever possible

The semigroup library is stated for an arbitrary `RCLike` field rather than for `ℂ`.

*Why.* Generality was nearly free at the time.

*Payoff, unanticipated.* The last step of the main theorem has to happen on the **real** Banach
space of self-adjoint trace-class operators (see `Bosonic/docs/PAPER_DIFF.md` §5). Because `ℝ` is `RCLike`, the
entire semigroup library — Hille–Yosida, Lumer–Phillips, Yosida approximation, the core theorem —
applied unchanged. Had it been written for `ℂ`, the last lemma would have required duplicating it.

---

## 2. Foundational definitions

### 2.1 `C0Semigroup` is indexed by `ℝ`, with a normalising axiom at negative times

```lean
structure C0Semigroup (𝕜 E) where
  toFun : ℝ → (E →L[𝕜] E)
  map_zero'     : toFun 0 = 1
  map_add'      : ∀ ⦃s t⦄, 0 ≤ s → 0 ≤ t → toFun (s + t) = (toFun s).comp (toFun t)
  tendsto_zero' : ∀ x, Tendsto (fun t => toFun t x) (𝓝[≥] 0) (𝓝 x)
  map_neg'      : ∀ ⦃t⦄, t < 0 → toFun t = 1
```

Mathematically a `C₀`-semigroup is a map on `[0, ∞)`. **This is the most consequential choice in
the development**, and it was made twice: first the `ℝ` index, then the normalising field.

*Why `ℝ` and not `[0,∞)`.* Every derivative and integral in Mathlib requires the domain to be a
normed **field**; `[0,∞)` is not one. Indexing by `ℝ≥0` would force every analytic statement to be
made about an extension to `ℝ` anyway — and the canonical extension is `t ↦ T (Real.toNNReal t)`,
where `Real.toNNReal t` *is* `max t 0`. The truncation does not disappear; it only moves from the
structure into every lemma. Measured on the code as it then stood: about 240 lines apply a
semigroup at a real time and about 230 use real-analysis API on one.

*Why the normalising field.* Without it the values at `t < 0` are unconstrained, so two semigroups
agreeing at every `t ≥ 0` can be unequal as terms, and "the generator determines the semigroup"
cannot be stated as `T = S`. This was confirmed in Lean: on `E = ℂ`, `fun t => 1` and
`fun t => if 0 ≤ t then 1 else 0` are both valid `C0Semigroup`s with the same generator. Note the
difference from Mathlib's usual junk-value conventions (`x / 0 = 0`): those are *canonical choices*
that make lemmas statable; unconstrained junk is under-specification.

*Cost, measured.* At the time of the change exactly two primitive constructions of a
`C0Semigroup` existed. One (`limSemigroup`, from Lumer–Phillips) already truncated and was free;
the other (`ofBounded`) became `exp (max t 0 • B)`. Eight downstream sites needed a `0 ≤ t` they
already had in scope. One genuine casualty: `tendsto_trotter_ofBounded` had been stated for all
real `t` and is now stated for `t ≥ 0` (the `exp`-level Trotter formula keeps full generality).
Constructions added afterwards (`C0Semigroup.implemented`, the conjugation semigroup on the trace
class) supply the field without comment; the obligation has not recurred as a cost.

*Payoff.* `C0Semigroup.ext`, `ext_of_generator_eq : T.generator = S.generator → T = S`, and
`generator_injective`.

*Debatable.* A reader may prefer `ℝ≥0` indexing on principle. A `[0,∞)`-facing view
(`toNNReal`/`ofNNReal`, in provable bijection with the structure — the bijection is *true* only
because of the normalising field) can be added on top at any time; it has not been.

### 2.2 Unbounded operators are Mathlib's `LinearPMap`

*Why.* To reuse `closure`, `IsClosable`, `adjoint`, `HasCore`, and to interoperate with anything
else built on them.

*Cost.* Mathlib's `LinearPMap` API is thin and has essentially no metric or core theory. This
development had to add, among others: a core criterion (`hasCore_of_graph_le`), `Ā† = A†`,
`‖x‖ ≤ ‖Ā x‖` transfer to the closure, injectivity and closed range of a bounded-below closure,
`closure (λ − A) = λ − Ā`, and the domain comparison for relatively bounded operators. All are
stated generally and are upstreamable.

*Debatable.* A bespoke graph-based structure would have avoided some friction (`LinearPMap.ext`'s
binder shape in particular has cost time twice) at the price of interoperability.

### 2.3 The trace class is a bundled subtype with an `ℝ≥0∞`-valued trace norm

`traceNorm : (H →L[ℂ] H) → ℝ≥0∞` is defined for *every* bounded operator, `IsTraceClass T` is
`traceNorm T ≠ ⊤`, and `TraceClassOp H` bundles the two with `‖·‖ = (traceNorm ·).toReal`.

*Why.* The variational and basis-independence arguments are cleanest when the norm is total and
`⊤` records failure.

*Cost.* `ℝ≥0∞` arithmetic is, by a wide margin, the most-cited source of friction in the
development: `toReal_mono` and `toReal_add` carry finiteness side conditions that have to be
discharged at every use. The mitigation adopted — convert to `ℝ` as early as possible, via
`TraceClassOp`'s `‖·‖` — is now a standing instruction.

*Debatable.* A real-valued norm carried alongside a `Prop` would trade these side conditions for
a proof-carrying type. Given how much of the development lives in `TraceClassOp` rather than in raw
`traceNorm`, this may have been the better trade.

### 2.4 `Weight` bundles the inverse

```lean
structure Weight (𝕜 X) where
  inv : X →L[𝕜] X
  inv_injective : Function.Injective inv
```
so `W` is a `LinearEquiv` by construction and `D(W) = range W⁻¹`.

*Why.* The paper's "invertible closed unbounded operator with bounded inverse" makes the *inverse*
the honest datum; carrying `W` itself as a `LinearPMap` would mean re-deriving closedness by a
closed-graph argument at every use. `Weight.toPMap` / `ofPMap` prove the two presentations
equivalent.

*Debatable.* It is one more layer between the reader and `(1+N)^{k/4}`. `Bosonic/Sobolev/Basic.lean`
compensates with `ofTraceClass`, an isometry `𝒯₁ ≃ᵢ W^{k,1}` that exhibits Equation (18) directly.

### 2.5 Positivity is Mathlib's order on `H →L[ℂ] H`

`0 ≤ T` rather than a bespoke predicate, so `IsPositivityPreserving` and its `id`/`comp`/`mul`/
`of_tendsto` API compose with everything.

*One correction made mid-development*: `IsPositiveOn` (the finite-particle version used in
Assumption 2) had been defined as `0 ≤ Re⟨v, xv⟩`, which over `ℂ` is strictly weaker than
positivity. It now reads `0 ≤ ⟨v, xv⟩` in `ℂ`. See `Bosonic/docs/PAPER_DIFF.md` §2.

---

## 3. The bosonic layer

### 3.1 Two layers with an explicit bridge

`a`, `a†`, `N` and the GKSL generator live algebraically on `Module.End ℂ (finiteParticle b)`; the
analysis lives on `H` and `𝒯₁(H)`. `Bosonic/Fock/Embed.lean` bridges them with
`Tf.toTraceClassOp : 𝒯_f →ₗ[ℂ] 𝒯₁(H)`, injective, compatible with the trace.

*Why.* The algebraic identities (CCR, the GKSL form, Assumption 2's moment computation) are finite
sums and want no analysis; the generation theory wants nothing else.

*Debatable.* Two presentations of "the same" operator means every analytic statement needs a
transport lemma. The alternative — analytic from the start — would have made the moment
computations much harder.

### 3.2 `𝒯_f` is free on `ℕ × ℕ`

The matrix units are linearly independent, so `tfBasis : Basis (ℕ × ℕ) ℂ (𝒯_f)`. This turned out to
be the single most useful structural fact in the bosonic layer: every map out of `𝒯_f` is a
`Basis.constr` and every identity on `𝒯_f` is a `Basis.ext`, with no span induction and no
`finsum` side conditions.

### 3.3 `polyDeg` is a filtration by word length

`polyDeg b d` is spanned by words in `a, a†` of length `≤ d`. The relative bound then reads
`‖(N+1)^s w(a,a†) y‖ ≤ c‖(N+1)^{s+|w|/2} y‖`: each *letter* costs half a power of `N+1`, so a
degree-`d` polynomial costs `d/2`, sharper than the paper's `d`. Statements are given with a real
parameter `r ≥ d/2`, so both the sharp and the paper's normalisation are available from one
theorem.

### 3.4 Sobolev spaces are indexed by a real `k` *and a proof* `0 ≤ k`

`BosonicSobolev b hk` where `hk : 0 ≤ k`, matching the existing `weightInv b hs` style rather than
using `ℝ≥0`.

*Debatable.* Proof irrelevance makes this invisible in practice, but every signature carries `hk`
and the type depends on it. Switching to `ℝ≥0` is mechanical but touches every signature; it was
not done.

### 3.5 The development is complex throughout; the real self-adjoint route was removed

The paper works on the real Banach space `𝒯_{1,sa}` throughout, and this development first followed
it, because the factor `2` in the Cartesian decomposition looked like a structural obstruction to
working over `ℂ` (`Bosonic/docs/PAPER_DIFF.md` §5). It is not. The duality `(𝒯₁)⋆ ≅ ℬ(ℋ)` together with
"a 2-positive map on `ℬ(ℋ)` attains its norm at `1`" gives
`TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL` — a bound on the positive cone extends to the
whole complex trace class with the **same** constant — and the all-exponents version of Theorem 3.1 follows over
`ℂ` (`Bosonic/GKSL/SharpResolvent.lean`, `SobolevComplex.lean`, `JumpTwoPositive.lean`,
`Theorem31Steps.lean`).

A parallel real self-adjoint layer existed for a while and reached Lemmas 3.3 and 3.4, but never
discharged its final hypothesis, so it proved strictly less than the complex one. It was deleted
(`TraceClass/SelfAdjoint.lean`, `Bosonic/SobolevSelfAdjoint.lean`, `Bosonic/Theorem31Sa.lean`,
about 1 650 lines); the history is in git.

*Debatable.* Three things went with it that were not application-specific and that a reader might
want back: `isClosed_setOf_isSelfAdjoint` and completeness of `selfAdjoint` for a
`NormedStarGroup` (both Mathlib candidates in their own right), and
`norm_apply_le_mul_of_isSelfAdjoint` — a cone bound extends to *self-adjoint* elements with the
same constant, by Jordan, with **no** 2-positivity hypothesis. That last one is strictly weaker
than the duality theorem but has a much cheaper proof and no hypothesis on the dual, so it is the
right tool whenever the map's dual is unknown. If any of this is ever needed again, take it from
git rather than reproving it.

### 3.6 What is deliberately not formalised

* **Stein–Weiss interpolation and the sequence-based generation theorem.** Bosonic
  defines the original moment assumption along `k_r → ∞`, but its exported generation
  theorem requires `MomentBoundFamily`: bounds at every real `k ≥ 0`. Higher exponents
  enter the approximation arguments. The bridge from the original assumption is not proved.
* **Feller–Miyadera–Phillips.** Only the `M = 1` Hille–Yosida is formalised. This was the reason
  the complex space looked unreachable (§5 of `Bosonic/docs/PAPER_DIFF.md`); the duality argument reaches it
  with `M = 1`, so `FMP` is not needed and remains unformalised. Recorded in `Laplace.lean`.
* **Sharp trace-norm bounds for arbitrary positive maps.** A positive-cone bound
  extends to the complex trace class with the same constant by duality and the positive-map
  norm theorem. In particular, positive trace-preserving maps are contractions. This
  general proof is not formalised: the library proves a factor-2 bound by decomposition
  and the sharp bound under the stronger sufficient hypothesis of 2-positivity of the dual
  (`TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL`).
* **Russo–Dye.** Mathlib has `CStarAlgebra.exists_sum_four_unitary` (the *span* statement) but not
  the convex-hull theorem, and Paulsen's route to it additionally needs "positive maps on
  commutative C*-algebras are completely positive", likewise absent. Not needed in the end: the
  integral-sandwich criterion is unconditional and is exactly the shape the resolvent's dual has.
* **Positivity of `exp(t𝓛)` for the *bounded* GKSL generator was** proved (via a Trotter product
  formula proved here), so the bounded case is complete independently of the unbounded theory.

---

## 4. Statement-shaping conventions

* **Hypotheses are explicit, never hidden.** Where a step was not proved, it appears as a named
  `def ... : Prop` taken as a hypothesis (`HasPositiveCore`, `SobolevGenerates`), discharged later
  by a theorem. No `sorry` was used at any point, including transiently.
* **Existential constants.** Bounds are stated as `∃ c, 0 ≤ c ∧ ∀ x, …` rather than with explicit
  constants. This made the sharpening of §3.3 invisible to every consumer — replacing a lemma by a
  strictly stronger one with a different constant required no downstream change.
* **Two forms where the paper has one.** Prop 2.8 (about `A` and about `A.closure`); `hille_yosida`
  in bijectivity form and in resolvent-bound form; the weighted bounds in both the sharp `r ≥ d/2`
  and the paper's `r = d` normalisation.
* **Counterexamples are recorded next to the statements they bound.** Where a natural
  generalisation is false — Prop 2.8 without closedness, "bounded below implies closable" — the
  counterexample is in the docstring.

---

## 5. Process

### 5.1 Parallel agents in git worktrees

The development was built by many parallel agents, each in an isolated worktree with a written
brief, each reporting errors found in its brief. Roughly a dozen genuine mathematical errors — in
the briefs and in the paper — were found this way, and they are the most valuable output of the
process.

### 5.2 The two recurring hazards, and what catches them

* **Same-named declarations in different files.** Lean silently keeps one; *neither* a per-module
  build *nor* a file importing both reports an error. This happened four times (`sandwich`,
  `rankOneTC`, `inner_weight_symm`, `HasPositiveCore`). The only reliable detector is a grep over
  declaration names across files, run after every merge.
* **Semantic staleness across a merge.** A worktree branches from the base at launch; if the main
  line has since renamed or re-oriented a lemma, the merge is textually clean and fails only on a
  full rebuild. Hence: always rebuild the whole library in the main checkout after a merge, never
  trust an agent's own build output.

### 5.3 Verification discipline

After every merge: full-library build with zero warnings (style linters included), the duplicate
scan above, and `#print axioms` on the headline results of the merged work. The root module
`MathematicalPhysics.lean` cannot be built directly because `Tutorial.lean` is deliberately broken
as a teaching exercise; the build command is the explicit module list minus `Tutorial`.

### 5.4 Two performance traps specific to this scale

Both cost hours before being understood, and neither is a style question at 28 000 lines:

* **Never hand a `𝒯_f`-level inequality straight to a `W^{k,1}`-level goal.** A hypothesis
  concluding `‖sobolevTf hk (c • x − f x)‖` against a goal wanting
  `‖c • sobolevTf hk x − sobolevTf hk (f x)‖` differs only by `map_sub`/`map_smul`, but Lean will
  try `whnf` and burn millions of heartbeats before failing — and report the failure at an
  unrelated line. Rewrite with `map_sub`/`map_smul` first; then it is instant.
* **Keep resolvents opaque.** `set R := LinearPMap.inverseCLM …` poisons every later defeq check;
  the same proof with `R` arriving as an existential witness from a separate lemma
  (`exists_resolvent_regDriftSobolev`) went from not finishing at 2·10⁶ heartbeats to 7 seconds.
  The same applies to a Neumann inverse: introduce it with `obtain`, not `set`.

---

## 6. Mathlib contributions this development has queued up

Each is proved here, general, and independent of the application:

* `C₀`-semigroups and their generators — absent from Mathlib entirely.
* Trace class, trace norm, the trace, Hilbert–Schmidt, polar decomposition for the trace class,
  Jordan decomposition, density of finite-rank operators, Schatten–Hölder.
* The noncommutative telescoping identity `Xⁿ − Yⁿ = ∑ Xⁱ(X−Y)Y^{n−1−i}` and its norm estimate
  (Mathlib's `GeomSum` assumes `Commute` throughout), and the exponential remainder bound
  `‖exp Z − 1 − Z‖ ≤ ‖Z‖²e^{‖Z‖}/2` in a Banach algebra (Mathlib has only `ℝ`/`ℂ` under `‖x‖ ≤ 1`).
* The Trotter product formula for bounded generators, and Trotter–Kato.
* `LinearPMap`: a core criterion, `Ā† = A†`, the metric theory of closures listed in §2.2.
* Uniform convergence on compacts of an equibounded strongly convergent sequence of operators.
* `CFC.posPart_le_abs` (here `posPart_le_cfcAbs`); "finite rank implies compact". (`IsClosed {x | IsSelfAdjoint x}`
  and completeness of `selfAdjoint` for a `NormedStarGroup` were also proved here, and went with
  the deleted self-adjoint layer — see §3.5; they are in git.)
* The duality `(𝒯₁)⋆ ≅ ℬ(ℋ)` as a `LinearIsometryEquiv`, and the dual map with `‖Ψ‖ ≤ ‖Ψ⋆‖`.
* A 2-positive map on `ℬ(ℋ)` attains its norm at `1` (Kadison–Schwarz), together with the
  unconditional criterion for maps of Kraus or integral-sandwich form. Mathlib has
  `CompletelyPositiveMapClass` but no norm estimate attached to it.
* `LinearPMap.inverseCLM`: the inverse of a bijective, bounded-below partially defined map, as a
  bounded operator with `‖f⁻¹‖ ≤ c⁻¹`. Mathlib's `LinearPMap` file has nothing quantitative.
