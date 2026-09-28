# MathematicalPhysics

Lean 4 foundations for operator theory and dissipative quantum dynamics, depending only on Mathlib.
This is the base library for the companion repositories `Bosonic` and `CvgCats`.

## Mathematical definitions

Throughout, `H` is a complex Hilbert space and `E` a real or complex Banach space.

| Lean object | Mathematical meaning |
|---|---|
| `C0Semigroup 𝕜 E` | Bounded linear operators `T(t)`, `t ≥ 0`, with `T(0)=I`, `T(s+t)=T(s)T(t)`, and strongly continuous orbits. Lean indexes by `ℝ` and fixes negative times to `I`. |
| `T.generator` | The closed, densely defined operator `Ax = lim_{h↓0}(T(h)x−x)/h` on the vectors where this limit exists. |
| `A.IsQuasiDissipative ω` | `λ‖x‖ ≤ ‖(λ+ω)x−Ax‖` for every `λ>0` and `x∈D(A)`. `IsMQuasiDissipative` additionally bundles closedness, **dense domain**, and the resolvent range condition. |
| `TraceClassOp H` | The Banach ideal `𝓢¹(H)`, with `‖ρ‖₁=tr√(ρ*ρ)`. A density operator is positive with trace one. |
| `IsCompletelyPositive Φ` | All finite matrix amplifications are positive, expressed through trace pairings with positive matrices of bounded operators; equivalently, the dual map on `B(H)` is CP. |
| `QuantumMarkovSemigroup H` | A complex-linear C₀ semigroup on `𝓢¹(H)` whose time maps are **completely positive and trace preserving**. |
| `Weight 𝕜 E` | A weighted domain represented as the range of an injective bounded inverse `C`, with `‖Cx‖_W=‖x‖`. General weights need not be positive, self-adjoint, or densely defined. |

`rankOne y x` means `|x⟩⟨y|`. Analytic interpretations of total functions such as
`trace` are used under their stated trace-class hypotheses.

## Results and scope

- **Spectral reduction:** dimension-free algebraic Schur-complement kernel and
  bijectivity equivalences; bounded-operator Schur resolvent/spectrum equivalences
  on Banach spaces; block quadratic-form estimates with bounded couplings or
  pointwise-controlled form-domain couplings; restriction/direct-sum min–max
  comparison and two-sided block bounds. Courant–Fischer is proved for actual
  maximal diagonal operators with a supplied ordered Hilbert basis. Compact
  diagonal inverses, self-adjoint unbounded inverses, the compact Fredholm
  resolvent criterion, and bounded perturbations with explicit domains are
  implemented. Constructing an ordered eigenbasis for a general semibounded
  compact-resolvent operator remains open; no general unbounded spectral-measure
  theorem is claimed.
- **Semigroups:** Lumer–Phillips; the **quasi-contractive (`M=1`)** Hille–Yosida theorem;
  Laplace resolvents; cores and uniqueness; bounded-generator Trotter and Duhamel formulas;
  Trotter–Kato approximation. The arbitrary-`M` generation theorem is not formalised.
- **Trace class:** polar and Jordan decompositions, completeness, finite-rank density,
  ideal estimates, and `𝓢¹(H)* ≃ B(H)`.
- **Quantum dynamics:** bounded GKSL generation for
  `𝓛ρ=−i[H,ρ]+Σⱼ(LⱼρLⱼ*−½{Lⱼ*Lⱼ,ρ})`, including CP and trace preservation.
  The implemented sharp trace-norm estimate uses 2-positivity of the dual.
  Mathematically, positivity alone suffices for a positive-cone bound to extend with
  the same constant; that general positive-map norm argument is not formalised here.
- **Convergence:** `QuantumMarkovSemigroup.harris_exponential` and the associated
  trace-norm limit theorem, under explicit compactness, reachability, Lyapunov, and
  stationarity assumptions. For an orthogonal projection `P`, `IsAbsorbing` means
  `tr(P S(t)ρ) ≥ tr(Pρ)` for positive `ρ`; `IsFixingProj` means all pure states in
  `range P` are stationary. These are different conditions.

[`MathematicalPhysics.lean`](MathematicalPhysics.lean) imports the full library.
The folders are `OperatorSemigroup`, `TraceClass`, `QuantumSemigroup`, `Weighted`,
`Convergence`, and supporting `Analysis`.
See [design notes](docs/DESIGN_CHOICES.md) for implementation choices and limitations.

## Build and proof checks

Lean and Mathlib are pinned to `v4.33.1` in the toolchain and Lake configuration.

```bash
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
lake env lean scripts/APRAxioms.lean
```

There are no `sorry` or custom axioms in the implementation. The headline axiom
checks report only `propext`, `Classical.choice`, and `Quot.sound`.

**API change:** `QuantumMarkovSemigroup` now requires `isCompletelyPositive'`.
All library constructors supply it; `S.isCompletelyPositive ht` exposes the proof.
The coordinated companion changes can be built with their documented workspace overrides.
