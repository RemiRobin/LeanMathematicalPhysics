# `MathematicalPhysics` — the general library

A standalone Lean 4 library that **depends on Mathlib only** (tag `v4.33.1`):
operator-semigroup theory, the trace-class operators, quantum Markov semigroups, weighted
Banach spaces, and an abstract Harris-type convergence theorem. Everything is proved: no
`sorry`, and no axioms beyond `propext, Classical.choice, Quot.sound`.

Nothing in it is specific to a bosonic mode or to a paper: no Fock space, no `catData`, no
`H_L`. It is the layer that is worth upstreaming, and it is the bottom of a stack of three
repositories:

| Repository | Depends on | Contents |
|---|---|---|
| **`MathematicalPhysics`** (this one) | Mathlib | `C₀`-semigroups, trace class, quantum Markov semigroups, weighted spaces, an abstract Harris theorem |
| the companion repository `Bosonic` | this one | `m` bosonic modes: Fock space, unbounded ladder operators, bosonic Sobolev spaces, the generation theorem of Gondolf–Möbus–Rouzé |
| the companion repository `CvgCats` | the two above | one paper: convergence of the two-mode cat qubit |

## Layout

The library root is [`MathematicalPhysics.lean`](MathematicalPhysics.lean), which
imports every module below.

```
Analysis/                       -- general analysis, Mathlib-shaped, no library dependencies
  Misc.lean                     -- Cauchy–Schwarz for Re⟪x,y⟫, Parseval, Gronwall, and the
                                --   extension of a densely defined bounded map
  Cutoff.lean                   -- the cut-off f_δ(y) = max(0, 1 - y/δ) and its cfc
  CompactOperator.lean          -- strong convergence ∘ compact operator = norm convergence

OperatorSemigroup/              -- C₀-semigroups: the non-self-adjoint half of the theory
  Instances.lean                -- the missing NormedAlgebra ℝ (E →L[𝕜] E) instance
  Defs.lean                     -- C₀-semigroups, the generator as a LinearPMap
  Bounded.lean                  -- ‖T t‖ ≤ M exp(ω t), strong continuity on [0, ∞)
  Integral.lean                 -- ∫T, dense domain, closedness, the abstract Cauchy problem
  Dissipative.lean              -- quasi-dissipativity, the Hilbert criterion, closed range
  Resolvent.lean                -- m-dissipativity, R(μ), μR(μ) → 1, the Yosida approximation
  BoundedGenerator.lean         -- exp(tB) as a C₀-semigroup with generator B
  Yosida.lean                   -- exp(t A_μ): uniform bound and Cauchy estimate
  LumerPhillips.lean            -- the Lumer–Phillips theorem
  Neumann.lean                  -- one range condition, at a single λ, suffices
  Laplace.lean                  -- the Laplace transform; Hille–Yosida both directions
  Uniqueness.lean               -- uniqueness of classical solutions; intertwined semigroups
  LaplaceInjective.lean         -- injectivity of the Laplace transform
  MildUniqueness.lean           -- uniqueness for the integrated Cauchy problem on a core
  Trotter.lean                  -- the Trotter product formula for bounded generators
  Duhamel.lean                  -- the variation-of-constants formula for bounded generators
  TrotterKato.lean              -- the Trotter–Kato approximation theorem
  Approximation.lean            -- passing the Lumer–Phillips hypotheses to a limit
  Core.lean                     -- cores for the generator
  Perturbation.lean             -- a small perturbation of an invertible operator stays onto
  Hilbert.lean                  -- A and A† dissipative ⟹ A generates; e^{tA} contractive,
                                --   and the weighted Gronwall bound

TraceClass/                     -- 𝓢¹(H) as a Banach space, and its duality
  HilbertSchmidt.lean           -- the Hilbert–Schmidt sum, basis-independent
  Defs.lean                     -- positive trace, trace norm, IsTraceClass, density operators
  Polar.lean                    -- polar decomposition of a bounded operator
  Trace.lean                    -- the trace of a trace-class operator; ‖T‖₁ = sup |tr(TU)|
  Banach.lean                   -- 𝓢¹(H) as a type: normed group, completeness, ideal property
  Sandwich.lean                 -- x ↦ V x R on 𝓢¹(H)
  Jordan.lean                   -- the Jordan decomposition of a self-adjoint element
  Approx.lean                   -- finite-rank density; the Cauchy–Schwarz bound ‖AB‖₁
  Duality.lean                  -- (𝓢¹(H))⋆ ≅ ℬ(H), the dual map, 2-positivity

QuantumSemigroup/               -- positivity, trace preservation, quantum Markov semigroups
  Basic.lean                    -- IsPositivityPreserving, IsTracePreserving, contractions
  Markov.lean                   -- QuantumMarkovSemigroup
  CompletelyPositive.lean       -- IsCompletelyPositive: positive operator matrices go to
                                --   positive ones; Kraus maps, limits, exponentials
  GKSL.lean                     -- the GKSL generator with bounded coefficients; it is a
                                --   quantum Markov semigroup and a ‖·‖₁-contraction
  Contraction.lean              -- a positive trace-preserving map contracts ‖·‖₁
  PositiveNorm.lean             -- a positive map on ℬ(H) and its norm at the identity
  Implemented.lean              -- the implemented semigroup x ↦ P t x (P t)⋆
  ImplementedCore.lean          -- a core for its generator; weak-limit lemmas on 𝓢¹(H)

Weighted/                       -- weighted Banach spaces D(W) with ‖x‖_W = ‖W x‖
  Basic.lean                    -- the weight, the weighted norm, completeness
  CompactEmbedding.lean         -- X₁ ⋐ X₂, and the criterion in terms of W₂ W₁⁻¹

Convergence/
  Absorbing.lean                -- convergence of a quantum Markov semigroup to an absorbing
                                --   subspace: the defect Y = T_{t₀}(Π) - Π, the f_δ
                                --   minorisation, the Harris contraction, the trace-norm
                                --   limit
```

## Build

Lean 4.33.1 (installed by `elan` from [`lean-toolchain`](lean-toolchain)) and Mathlib
`v4.33.1`, which is the only dependency. From the repository root:

```bash
lake exe cache get                                # Mathlib's prebuilt artifacts
lake build                                        # the whole library
lake build MathematicalPhysics.TraceClass.Polar   # one module
lake env lean MathematicalPhysics/TraceClass/Polar.lean
lake env lean scripts/Axioms.lean                 # the axiom check that CI runs
```

The build is green with no warnings. [`.github/workflows/build.yml`](.github/workflows/build.yml)
runs exactly this on every push.

## Status

Everything is **proved**: no `sorry`, and the build is green with no warnings. `#print
axioms` on the headline results (`QuantumMarkovSemigroup.harris_exponential`,
`isCompletelyPositive_gkslSemigroup`, …) reports exactly `propext, Classical.choice,
Quot.sound`.

* **Semigroup theory.** Hille–Yosida and Lumer–Phillips in both directions, uniqueness, the
  Hilbert-space criterion, the Yosida approximation, Trotter, Trotter–Kato and the Duhamel
  formula, uniqueness for the integrated Cauchy problem on a core, and injectivity of the
  Laplace transform.
* **Trace class.** Polar decomposition, the trace, the variational formula
  `‖T‖₁ = sup |tr(TU)|`, `𝓢¹(H)` as a Banach space, the Jordan decomposition, finite-rank
  density, and the duality `(𝓢¹(H))⋆ ≅ ℬ(H)` with 2-positivity of dual maps.
* **Complete positivity.** `IsCompletelyPositive` — a map on `𝓢¹(H)` carrying positive
  `n × n` operator matrices to positive ones, for every `n`, stated in the Schrödinger
  picture and without a Hilbert basis.
* **An abstract Harris theorem** for a quantum Markov semigroup converging to an absorbing
  subspace: `QuantumMarkovSemigroup.harris_exponential`, `tendsto_of_harris`,
  `exists_limit_of_tendsto_mass`.

Design notes are in [`docs/DESIGN_CHOICES.md`](docs/DESIGN_CHOICES.md) and
[`docs/AUDIT_OperatorSemigroup.md`](docs/AUDIT_OperatorSemigroup.md).

## Upstreaming

**Mathlib** has: unbounded operators (`LinearPMap`) with adjoints, closability, closure and
cores; bounded self-adjoint/positive operator theory; continuous functional calculus;
C\*-algebras; completely positive maps; Bochner integration; Picard–Lindelöf.

**Mathlib does *not* have** (checked, Sept 2026): any notion of a one-parameter operator
semigroup, generator, Hille–Yosida, Lumer–Phillips, dissipativity, Trotter–Kato — nor
Schatten ideals / trace-class operators in infinite dimension, nor polar decomposition of a
bounded operator. There were no open or merged PRs on any of this.

**Physlib** (`leanprover-community/physlib`) has a large `PhyslibAlpha/AlgebraicFramework/`
with trace-class operators, density matrices, GNS, quantum channels, POVMs, W\*-algebras,
and a full development of Stone's theorem for unbounded self-adjoint generators. It has
**no** semigroup theory and no Lindblad theory: it covers the *unitary* case only.

So the gap between what exists and what a Lindblad master equation needs is the
**non-self-adjoint / contraction-semigroup half** of the theory — which is what this library
fills.

* **Tier 1 — semigroup theory** (`OperatorSemigroup/`): **done**, and the most valuable part
  for the wider community. It imports only Mathlib and builds standalone, so it can be
  upstreamed to Mathlib in small PRs, one file at a time. Discussion venue: the Mathlib
  Zulip, stream [`#mathlib4`](https://leanprover.zulipchat.com/) / `#Is there code for X?`.
  Announcing the intent to upstream semigroup theory there is worth doing before opening
  PRs: it avoids duplicated effort and gets design feedback on the `C0Semigroup` definition
  early.
* **Tier 2 — trace class, weighted spaces, quantum Markov semigroups** (`TraceClass/`,
  `Weighted/`, `QuantumSemigroup/`): **done**. Polar decomposition and the trace-class
  Banach space belong in Mathlib; the quantum-information layer belongs in Physlib —
  coordinate on the
  [Physlib Zulip channel](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/).
