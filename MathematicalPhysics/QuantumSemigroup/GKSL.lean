/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Markov
import MathematicalPhysics.TraceClass.Sandwich
import MathematicalPhysics.OperatorSemigroup.BoundedGenerator
import MathematicalPhysics.OperatorSemigroup.Trotter
import MathematicalPhysics.QuantumSemigroup.Contraction
import MathematicalPhysics.QuantumSemigroup.CompletelyPositive
import MathematicalPhysics.OperatorSemigroup.Dissipative

/-!
# The GKSL generator with bounded coefficients

For a bounded Hamiltonian `Hm` and finitely many bounded jump operators `Lⱼ`, the
**Gorini–Kossakowski–Sudarshan–Lindblad** superoperator is

`𝓛 x = -i [Hm, x] + ∑ⱼ (Lⱼ x Lⱼ⋆ - ½ {Lⱼ⋆ Lⱼ, x})`.

Every term is of the form `x ↦ A x B` with `A`, `B` bounded — a `TraceClassOp.sandwich`, from
`MathematicalPhysics.TraceClass.Sandwich` — and the trace class is a two-sided ideal with
`‖A x B‖₁ ≤ ‖A‖ ‖B‖ ‖x‖₁`.  So `𝓛` is a *bounded* operator on `𝓢¹(H)`, and
`C0Semigroup.ofBounded` turns it into a `C₀`-semigroup `t ↦ exp (t 𝓛)` with no analytic work
at all.

## The trace identity

`tr (𝓛 x) = 0` — the infinitesimal form of trace preservation — is pure cyclicity.  The
mechanism is isolated in `TraceClassOp.trace_sandwich`: for any bounded `A`, `B`,

`tr (A x B) = tr (B A x)`,

because `A x` is trace class and the trace commutes with a bounded factor.  Every summand
of `𝓛` therefore collapses to `tr (C x)` for an explicit `C`, and the coefficients cancel:
`-i Hm + i Hm = 0` for the Hamiltonian part, and `Lⱼ⋆Lⱼ - ½Lⱼ⋆Lⱼ - ½Lⱼ⋆Lⱼ = 0` for each
dissipator.  The `½` in the anticommutator is exactly what makes this work.

Working through the *bounded functional* `TraceClassOp.traceCLM` rather than the bare
`trace` is what keeps this short: linearity of `traceCLM` carries no trace-class side
conditions, those being built into the type `TraceClassOp H`.

## Positivity, and the Trotter route

`𝓛` itself is **not** positivity preserving — its Hamiltonian part is not — so no termwise
argument on the exponential series works.  The standard proof splits

`𝓛 = Φ + Ψ`,  `Φ x = ∑ⱼ Lⱼ x Lⱼ⋆`,  `Ψ x = G x + x G⋆`,  `G = -i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ`

(`gksl_eq_add`, which needs `Hm` **self-adjoint**, that being what gives
`G⋆ = i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ`), and treats the two halves separately:

* `Φ` is positivity preserving, hence so is each partial sum of the series for `exp (s Φ)`,
  hence so is `exp (s Φ)` for `s ≥ 0` (`IsPositivityPreserving.exp_smul`);
* `Ψ` is the sum of the two *commuting* sandwiches `x ↦ G x` and `x ↦ x G⋆`, and each of
  those exponentiates by a continuous ring homomorphism, so
  `exp (s Ψ) x = exp (s G) x exp (s G)⋆` (`TraceClassOp.exp_smul_sandwich_add_star`), a
  conjugation, positivity preserving for every `s`.

The Trotter product formula `MathematicalPhysics.OperatorSemigroup.Trotter` recombines them:
`exp (t 𝓛)` is a limit of products of the two, and positivity preservation survives products
and strong limits.

Trace preservation is much softer: `tr (𝓛 x) = 0` makes `t ↦ tr (exp (t 𝓛) x)` a function with
vanishing derivative.

## Main definitions

* `gksl Hm L` — the GKSL superoperator, a bounded operator on `𝓢¹(H)`.
* `gkslDrift Hm L` — the drift `G = -i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ`.
* `gkslSemigroup Hm L` — the `C₀`-semigroup it generates.
* `gkslQuantumMarkovSemigroup hHm L` — the same semigroup as a `QuantumMarkovSemigroup`, for
  self-adjoint `Hm`.

## Main results

* `trace_gksl_apply` — `tr (𝓛 x) = 0`.
* `hasGeneratorAt_gkslSemigroup` — the generator of `gkslSemigroup Hm L` is `𝓛`, on all of
  `𝓢¹(H)`.
* `TraceClassOp.isPositivityPreserving_sandwich_star` and
  `isPositivityPreserving_dissipator` — `x ↦ A x A⋆`, and hence the completely positive part
  `x ↦ ∑ⱼ Lⱼ x Lⱼ⋆` of `𝓛`, preserve positivity.
* `gksl_eq_add` — the splitting `𝓛 = Φ + Ψ`.
* `TraceClassOp.exp_sandwich_left`, `TraceClassOp.exp_sandwich_right` and
  `TraceClassOp.exp_smul_sandwich_add_star` — exponentials of one- and two-sided sandwiches.
* `isPositivityPreserving_gkslSemigroup` — **`exp (t 𝓛)` preserves positivity** for `t ≥ 0`
  and self-adjoint `Hm`.
* `isCompletelyPositive_gkslSemigroup` — **`exp (t 𝓛)` is completely positive** for `t ≥ 0`
  and self-adjoint `Hm`: the same Trotter argument, with `IsCompletelyPositive` in place of
  `IsPositivityPreserving` at every step (a Kraus sandwich is completely positive, and
  complete positivity is stable under sums, nonnegative multiples, products and strong
  limits).
* `isTracePreserving_gkslSemigroup` — **`exp (t 𝓛)` preserves the trace**, for any bounded
  `Hm`.

## Where the supporting lemmas live

The additivity and ring-homomorphism structure of `TraceClassOp.sandwich` is in
`MathematicalPhysics.TraceClass.Sandwich`; only the exponential identities that need
`NormedSpace.exp` stay here, since `TraceClass` is kept independent of `OperatorSemigroup`.
`IsPositivityPreserving.smul_ofReal`, `.real_smul`, `.pow` and `.exp_smul` are in
`MathematicalPhysics.QuantumSemigroup.Basic`.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceClassOp

theorem traceCLM_sandwich (A B : H →L[ℂ] H) (T : TraceClassOp H) :
    traceCLM (sandwich A B T) = trace (B * A * T.toCLM) := trace_sandwich A B T

/-- **Conjugation preserves positivity**: `x ↦ A x A⋆` maps the positive cone of `𝓢¹(H)`
into itself, by `ContinuousLinearMap.IsPositive.conj_adjoint`.

Each `Lⱼ x Lⱼ⋆` of the GKSL dissipator is of this form, and so is the Hamiltonian-only
evolution `x ↦ U x U⋆`; this is the starting point of any proof that `exp (t 𝓛)` preserves
positivity. -/
theorem isPositivityPreserving_sandwich_star (A : H →L[ℂ] H) :
    IsPositivityPreserving (sandwich A (star A)) := by
  intro T hT
  rw [toCLM_sandwich, ContinuousLinearMap.nonneg_iff_isPositive]
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT).conj_adjoint A
  simpa [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, mul_assoc] using h

end TraceClassOp

/-! ### The GKSL superoperator -/

open TraceClassOp in
/-- **The GKSL (Lindblad) superoperator**

`𝓛 x = -i (Hm x - x Hm) + ∑ⱼ (Lⱼ x Lⱼ⋆ - ½ Lⱼ⋆Lⱼ x - ½ x Lⱼ⋆Lⱼ)`,

assembled out of `sandwich`es so that boundedness on `𝓢¹(H)` is automatic.  `Hm` is meant
to be self-adjoint, but the definition, the trace identity and trace preservation hold for
any bounded `Hm`; self-adjointness enters only with the splitting `gksl_eq_add`, and hence
with positivity preservation, where it is carried as a hypothesis. -/
noncomputable def gksl {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H)) :
    TraceClassOp H →L[ℂ] TraceClassOp H :=
  sandwich ((-Complex.I) • Hm) 1 + sandwich 1 (Complex.I • Hm)
    + ∑ j, (sandwich (L j) (star (L j))
      - (2⁻¹ : ℂ) • sandwich (star (L j) * L j) 1
      - (2⁻¹ : ℂ) • sandwich 1 (star (L j) * L j))

open TraceClassOp in
/-- The GKSL superoperator, written out on the underlying bounded operators. -/
theorem gksl_toCLM {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H)) (T : TraceClassOp H) :
    (gksl Hm L T).toCLM =
      (-Complex.I) • (Hm * T.toCLM) + Complex.I • (T.toCLM * Hm)
        + ∑ j, (L j * T.toCLM * star (L j)
          - (2⁻¹ : ℂ) • (star (L j) * L j * T.toCLM)
          - (2⁻¹ : ℂ) • (T.toCLM * (star (L j) * L j))) := by
  simp only [gksl, add_apply, sub_apply, sum_apply, smul_apply, toCLM_add, toCLM_sub,
    toCLM_smul, toCLM_sum, toCLM_sandwich, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc]

open TraceClassOp in
/-- **`tr (𝓛 x) = 0`**, the infinitesimal form of trace preservation.

By `trace_sandwich` every summand becomes `tr (C x)` with `C` read off the sandwich:
`-i Hm` and `+i Hm` from the commutator, and `Lⱼ⋆Lⱼ`, `-½ Lⱼ⋆Lⱼ`, `-½ Lⱼ⋆Lⱼ` from the
`j`-th dissipator.  Both groups sum to zero. -/
theorem trace_gksl_apply {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H))
    (T : TraceClassOp H) : trace ((gksl Hm L T).toCLM) = 0 := by
  change traceCLM (gksl Hm L T) = 0
  rw [gksl]
  simp only [add_apply, sub_apply,
    sum_apply, smul_apply, map_add, map_sub, map_sum,
    map_smul, traceCLM_sandwich, smul_eq_mul, one_mul, mul_one, smul_mul_assoc, trace_smul]
  rw [Finset.sum_eq_zero fun j _ => by ring]
  ring

/-! ### The semigroup it generates -/

/-- The `C₀`-semigroup `t ↦ exp (t 𝓛)` generated by a bounded GKSL superoperator. -/
noncomputable def gkslSemigroup {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H)) :
    C0Semigroup ℂ (TraceClassOp H) :=
  C0Semigroup.ofBounded (gksl Hm L)

/-- The generator of `gkslSemigroup Hm L` is `𝓛`, on all of `𝓢¹(H)`. -/
theorem hasGeneratorAt_gkslSemigroup {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H))
    (T : TraceClassOp H) : (gkslSemigroup Hm L).HasGeneratorAt T (gksl Hm L T) :=
  C0Semigroup.hasGeneratorAt_ofBounded _ T

open TraceClassOp in
/-- **The completely positive part of the GKSL generator preserves positivity**:
`x ↦ ∑ⱼ Lⱼ x Lⱼ⋆` maps the positive cone into itself.

This is the one half of `𝓛` that is positivity preserving on its own; the remaining part
`x ↦ G x + x G⋆` with `G = -i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ` is not, and combining the two is what needs
a Dyson or Trotter argument. -/
theorem isPositivityPreserving_dissipator {K : ℕ} (L : Fin K → (H →L[ℂ] H)) :
    IsPositivityPreserving (∑ j, sandwich (L j) (star (L j))) :=
  IsPositivityPreserving.sum _ fun j _ => isPositivityPreserving_sandwich_star (L j)


/-! ### Splitting the generator -/

/-- **The drift operator** `G = -i Hm - ½ ∑ⱼ Lⱼ⋆ Lⱼ` of a GKSL generator.

The non-completely-positive part of `𝓛` is `x ↦ G x + x G⋆`, and it is the generator whose
exponential is the conjugation `x ↦ exp (t G) x exp (t G)⋆`. -/
noncomputable def gkslDrift {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H)) : H →L[ℂ] H :=
  (-Complex.I) • Hm - (2⁻¹ : ℂ) • ∑ j, star (L j) * L j

/-- `G⋆ = i Hm - ½ ∑ⱼ Lⱼ⋆ Lⱼ`.  **This is where self-adjointness of `Hm` is used**, and the
only place: it is what makes `G + G⋆ = -∑ⱼ Lⱼ⋆Lⱼ` purely dissipative. -/
theorem star_gkslDrift {K : ℕ} {Hm : H →L[ℂ] H} (hHm : IsSelfAdjoint Hm)
    (L : Fin K → (H →L[ℂ] H)) :
    star (gkslDrift Hm L) = Complex.I • Hm - (2⁻¹ : ℂ) • ∑ j, star (L j) * L j := by
  rw [gkslDrift, star_sub, star_smul, star_smul, star_sum]
  simp only [star_mul, star_star, hHm.star_eq, RCLike.star_def, map_neg, Complex.conj_I,
    neg_neg, map_inv₀, map_ofNat]

open TraceClassOp in
/-- **`𝓛 = Φ + Ψ`**, the splitting the positivity proof runs on: `Φ x = ∑ⱼ Lⱼ x Lⱼ⋆` is the
completely positive part, and `Ψ x = G x + x G⋆` is the drift part.

Expanding `G = -i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ` and `G⋆ = i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ`, the Hamiltonian terms of
`Ψ` reproduce `-i [Hm, ·]` and the `½`'s reproduce the anticommutator; no factor is lost.
Self-adjointness of `Hm` is needed for `G⋆`, hence for this identity. -/
theorem gksl_eq_add {K : ℕ} {Hm : H →L[ℂ] H} (hHm : IsSelfAdjoint Hm)
    (L : Fin K → (H →L[ℂ] H)) :
    gksl Hm L = (∑ j, sandwich (L j) (star (L j)))
      + (sandwich (gkslDrift Hm L) 1 + sandwich 1 (star (gkslDrift Hm L))) := by
  refine ContinuousLinearMap.ext fun T => toCLM_injective ?_
  rw [gksl_toCLM, star_gkslDrift hHm, gkslDrift]
  simp only [add_apply, toCLM_add, toCLM_sum, toCLM_sandwich, sum_apply, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, Finset.sum_sub_distrib]
  abel

/-! ### Exponentiating a one-sided sandwich -/

open NormedSpace

namespace TraceClassOp

/-- **`exp (x ↦ V x) = (x ↦ exp V x)`**: the exponential of a left sandwich is the left
sandwich by the exponential, because `V ↦ sandwich V 1` is a continuous ring homomorphism. -/
theorem exp_sandwich_left (V : H →L[ℂ] H) :
    exp (sandwich V (1 : H →L[ℂ] H)) = sandwich (exp V) 1 :=
  (map_exp_of_mem_ball (𝕂 := ℂ) sandwichLeftRingHom continuous_sandwichLeftRingHom V
    ((expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)).symm

/-- **`exp (x ↦ x R) = (x ↦ x exp R)`**, by the same argument applied to the opposite algebra. -/
theorem exp_sandwich_right (R : H →L[ℂ] H) :
    exp (sandwich (1 : H →L[ℂ] H) R) = sandwich 1 (exp R) := by
  have h := map_exp_of_mem_ball (𝕂 := ℂ) sandwichRightRingHom continuous_sandwichRightRingHom
    (MulOpposite.op R)
    ((expSeries_radius_eq_top ℂ ((H →L[ℂ] H)ᵐᵒᵖ)).symm ▸ edist_lt_top _ _)
  rw [exp_op] at h
  exact h.symm

/-- **The drift part of a GKSL generator exponentiates to a conjugation.**

`Ψ x = G x + x G⋆` is the sum of the two commuting sandwiches `x ↦ G x` and `x ↦ x G⋆`, whose
exponentials are `x ↦ exp (t G) x` and `x ↦ x exp (t G⋆)`; and `exp (t G⋆) = exp (t G)⋆`.
Composing the two gives the conjugation `x ↦ exp (t G) x exp (t G)⋆`, which is positivity
preserving by `isPositivityPreserving_sandwich_star`. -/
theorem exp_smul_sandwich_add_star (G : H →L[ℂ] H) (t : ℝ) :
    exp (t • (sandwich G 1 + sandwich 1 (star G)))
      = sandwich (exp (t • G)) (star (exp (t • G))) := by
  have hcomm : Commute (sandwich (t • G) (1 : H →L[ℂ] H)) (sandwich 1 (t • star G)) := by
    change sandwich (t • G) (1 : H →L[ℂ] H) ∘L sandwich 1 (t • star G)
      = sandwich 1 (t • star G) ∘L sandwich (t • G) 1
    rw [sandwich_comp, sandwich_comp, one_mul, one_mul, mul_one, mul_one]
  have hstar : t • star G = star (t • G) := (star_smul t G).symm
  have hprod : sandwich (exp (t • G)) (1 : H →L[ℂ] H) * sandwich 1 (exp (t • star G))
      = sandwich (exp (t • G)) (exp (t • star G)) := by
    change sandwich (exp (t • G)) (1 : H →L[ℂ] H) ∘L sandwich 1 (exp (t • star G)) = _
    rw [sandwich_comp, mul_one, mul_one]
  rw [smul_add, ← sandwich_smul_left, ← sandwich_smul_right,
    C0Semigroup.exp_add_of_commute_op hcomm, exp_sandwich_left, exp_sandwich_right, hprod,
    hstar, star_exp]

end TraceClassOp

/-! ### The GKSL semigroup is a quantum Markov semigroup -/

open TraceClassOp in
/-- **The GKSL semigroup preserves positivity** at nonnegative times, for a self-adjoint
Hamiltonian.

This is the Trotter argument.  Split `𝓛 = Φ + Ψ` (`gksl_eq_add`); then

* `exp (s Φ)` preserves positivity for `s ≥ 0`, by the exponential series
  (`IsPositivityPreserving.exp_smul`), `Φ` being positivity preserving;
* `exp (s Ψ)` is the conjugation `x ↦ exp (s G) x exp (s G)⋆`
  (`TraceClassOp.exp_smul_sandwich_add_star`), positivity preserving for every `s`;
* `exp (t 𝓛) = lim_n (exp ((t/n) Φ) exp ((t/n) Ψ)) ^ n` by
  `C0Semigroup.tendsto_exp_trotter`, and each term of the sequence preserves positivity;
* positivity preservation survives the limit (`IsPositivityPreserving.of_tendsto`). -/
theorem isPositivityPreserving_gkslSemigroup {K : ℕ} {Hm : H →L[ℂ] H} (hHm : IsSelfAdjoint Hm)
    (L : Fin K → (H →L[ℂ] H)) {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreserving (gkslSemigroup Hm L t) := by
  have hL : (gkslSemigroup Hm L) t
      = NormedSpace.exp (t • ((∑ j, sandwich (L j) (star (L j)))
        + (sandwich (gkslDrift Hm L) 1 + sandwich 1 (star (gkslDrift Hm L))))) := by
    rw [gkslSemigroup, C0Semigroup.ofBounded_apply _ ht, gksl_eq_add hHm]
  rw [hL]
  refine IsPositivityPreserving.of_tendsto (l := Filter.atTop)
    (Φ := fun n : ℕ => (NormedSpace.exp ((t / n) • (∑ j, sandwich (L j) (star (L j))))
      * NormedSpace.exp ((t / n) • (sandwich (gkslDrift Hm L) 1
        + sandwich 1 (star (gkslDrift Hm L))))) ^ n) ?_ ?_
  · intro T
    exact ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto _).comp
      (C0Semigroup.tendsto_exp_trotter _ _ t)
  · filter_upwards with n
    have hts : (0 : ℝ) ≤ t / n := div_nonneg ht (Nat.cast_nonneg n)
    refine IsPositivityPreserving.pow (IsPositivityPreserving.mul ?_ ?_) n
    · exact (isPositivityPreserving_dissipator L).exp_smul hts
    · rw [exp_smul_sandwich_add_star]
      exact isPositivityPreserving_sandwich_star _

open TraceClassOp in
/-- **The GKSL semigroup is completely positive** at nonnegative times, for a self-adjoint
Hamiltonian.

This is `isPositivityPreserving_gkslSemigroup` with complete positivity in place of positivity
preservation; the Trotter argument is unchanged, because `IsCompletelyPositive` enjoys the same
four closure properties that the proof uses:

* `exp (s Φ)` is completely positive for `s ≥ 0`, `Φ = ∑ⱼ Lⱼ · Lⱼ⋆` being a sum of Kraus
  sandwiches (`TraceClassOp.isCompletelyPositive_sandwich_star`,
  `IsCompletelyPositive.sum`, `IsCompletelyPositive.exp_smul`);
* `exp (s Ψ)` is the single Kraus sandwich `x ↦ exp (s G) x exp (s G)⋆`
  (`TraceClassOp.exp_smul_sandwich_add_star`), hence completely positive for every `s`;
* products and powers (`IsCompletelyPositive.mul`, `.pow`) and strong limits
  (`IsCompletelyPositive.of_tendsto`) preserve complete positivity, and
  `C0Semigroup.tendsto_exp_trotter` exhibits `exp (t 𝓛)` as such a limit.

Complete positivity is strictly stronger than positivity preservation — it is what makes
`exp (t 𝓛)` a quantum channel on a system coupled to an inert ancilla — and
`IsCompletelyPositive.isPositivityPreserving` recovers the latter. -/
theorem isCompletelyPositive_gkslSemigroup {K : ℕ} {Hm : H →L[ℂ] H} (hHm : IsSelfAdjoint Hm)
    (L : Fin K → (H →L[ℂ] H)) {t : ℝ} (ht : 0 ≤ t) :
    IsCompletelyPositive (gkslSemigroup Hm L t) := by
  have hL : (gkslSemigroup Hm L) t
      = NormedSpace.exp (t • ((∑ j, sandwich (L j) (star (L j)))
        + (sandwich (gkslDrift Hm L) 1 + sandwich 1 (star (gkslDrift Hm L))))) := by
    rw [gkslSemigroup, C0Semigroup.ofBounded_apply _ ht, gksl_eq_add hHm]
  rw [hL]
  refine IsCompletelyPositive.of_tendsto (l := Filter.atTop)
    (Φ := fun n : ℕ => (NormedSpace.exp ((t / n) • (∑ j, sandwich (L j) (star (L j))))
      * NormedSpace.exp ((t / n) • (sandwich (gkslDrift Hm L) 1
        + sandwich 1 (star (gkslDrift Hm L))))) ^ n) ?_ ?_
  · intro T
    exact ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto _).comp
      (C0Semigroup.tendsto_exp_trotter _ _ t)
  · filter_upwards with n
    have hts : (0 : ℝ) ≤ t / n := div_nonneg ht (Nat.cast_nonneg n)
    refine IsCompletelyPositive.pow (IsCompletelyPositive.mul ?_ ?_) n
    · exact (IsCompletelyPositive.sum _ fun j _ =>
        isCompletelyPositive_sandwich_star (L j)).exp_smul hts
    · rw [exp_smul_sandwich_add_star]
      exact isCompletelyPositive_sandwich_star _

open TraceClassOp in
/-- **The GKSL semigroup preserves the trace**, at every time.

`t ↦ tr (exp (t 𝓛) x)` has derivative `tr (𝓛 exp (t 𝓛) x)`, which vanishes by
`trace_gksl_apply`; a function `ℝ → ℂ` with vanishing derivative is constant, and at `t = 0`
the value is `tr x`.  Self-adjointness of `Hm` is *not* needed here — the trace identity
`tr (𝓛 x) = 0` holds for any bounded `Hm`. -/
theorem isTracePreserving_gkslSemigroup {K : ℕ} (Hm : H →L[ℂ] H) (L : Fin K → (H →L[ℂ] H))
    (t : ℝ) : IsTracePreserving (gkslSemigroup Hm L t) := by
  intro T
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun v : ℝ => traceCLM ((NormedSpace.exp (v • gksl Hm L)) T)) 0 u := by
    intro u
    have hd : HasDerivAt (fun v : ℝ => NormedSpace.exp (v • gksl Hm L))
        (gksl Hm L * NormedSpace.exp (u • gksl Hm L)) u :=
      hasDerivAt_exp_smul_const' (gksl Hm L) u
    have hΛ := ((traceCLM.comp
      (ContinuousLinearMap.apply ℂ (TraceClassOp H) T)).restrictScalars ℝ).hasFDerivAt
      (x := NormedSpace.exp (u • gksl Hm L))
    have hcomp := hΛ.comp_hasDerivAt u hd
    have hzero : ((traceCLM.comp
        (ContinuousLinearMap.apply ℂ (TraceClassOp H) T)).restrictScalars ℝ)
        (gksl Hm L * NormedSpace.exp (u • gksl Hm L)) = 0 := by
      change traceCLM (gksl Hm L ((NormedSpace.exp (u • gksl Hm L)) T)) = 0
      exact trace_gksl_apply Hm L _
    rw [hzero] at hcomp
    simpa [Function.comp_def] using hcomp
  have hconst : ∀ u : ℝ, traceCLM ((NormedSpace.exp (u • gksl Hm L)) T)
      = traceCLM ((NormedSpace.exp ((0 : ℝ) • gksl Hm L)) T) :=
    fun u => is_const_of_deriv_eq_zero (fun v => (hderiv v).differentiableAt)
      (fun v => (hderiv v).deriv) u 0
  have h := hconst (max t 0)
  rw [gkslSemigroup, C0Semigroup.ofBounded_apply_max]
  simpa [traceCLM_apply] using h

/-- **The GKSL semigroup with a self-adjoint Hamiltonian is a quantum Markov semigroup.**

Both structural axioms are now available: positivity preservation
(`isPositivityPreserving_gkslSemigroup`) and trace preservation
(`isTracePreserving_gkslSemigroup`).  In particular a density operator evolves to a density
operator under `exp (t 𝓛)`, by `QuantumMarkovSemigroup.isDensityOperator_apply`. -/
noncomputable def gkslQuantumMarkovSemigroup {K : ℕ} {Hm : H →L[ℂ] H} (hHm : IsSelfAdjoint Hm)
    (L : Fin K → (H →L[ℂ] H)) : QuantumMarkovSemigroup H where
  toC0Semigroup := gkslSemigroup Hm L
  isPositivityPreserving' _ ht := isPositivityPreserving_gkslSemigroup hHm L ht
  isTracePreserving' t _ := isTracePreserving_gkslSemigroup Hm L t

/-- The quantum Markov semigroup is the GKSL semigroup, operator by operator.  Deliberately
not a `simp` lemma: it unfolds a bundled operator. -/
theorem gkslQuantumMarkovSemigroup_apply {K : ℕ} {Hm : H →L[ℂ] H}
    (hHm : IsSelfAdjoint Hm) (L : Fin K → (H →L[ℂ] H)) (t : ℝ) :
    gkslQuantumMarkovSemigroup hHm L t = gkslSemigroup Hm L t := rfl

/-! ### A bounded GKSL semigroup is a trace-norm contraction

Positivity and trace preservation only give `‖·‖ ≤ 2` on the *complex* trace class; the sharp
constant `1` needs the 2-positivity of the dual map
(`TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL`). -/

section BoundedGKSL

open Filter Topology NormedSpace OperatorPositiveMap TraceClassOp

variable {ι : Type*}

/-- **The dual of a bounded GKSL semigroup is 2-positive.**

This is `isPositivityPreserving_gkslSemigroup` run through the 2-positivity API: the two Trotter
factors are, respectively, a norm-convergent series of nonnegative multiples of powers of a sum
of Kraus sandwiches, and a single Kraus sandwich. -/
theorem isTwoPositive_dualMapL_gkslSemigroup (b : HilbertBasis ι ℂ H) {Hm : H →L[ℂ] H}
    (hHm : IsSelfAdjoint Hm) (Lj : Fin K → (H →L[ℂ] H)) {t : ℝ} (ht : 0 ≤ t) :
    IsTwoPositive (dualMapL b (gkslSemigroup Hm Lj t)) := by
  set Φ : TraceClassOp H →L[ℂ] TraceClassOp H := ∑ j, sandwich (Lj j) (star (Lj j)) with hΦdef
  set Ψ : TraceClassOp H →L[ℂ] TraceClassOp H :=
    sandwich (gkslDrift Hm Lj) 1 + sandwich 1 (star (gkslDrift Hm Lj)) with hΨdef
  have hgt : (gkslSemigroup Hm Lj) t = exp (t • (Φ + Ψ)) := by
    rw [gkslSemigroup, C0Semigroup.ofBounded_apply _ ht, gksl_eq_add hHm]
  have hΦtwo : IsTwoPositive (dualMapL b Φ) :=
    isTwoPositive_dualMapL_sum b fun j _ => isTwoPositive_dualMapL_sandwich_star b _
  have hexpΦ : ∀ s : ℝ, 0 ≤ s → IsTwoPositive (dualMapL b (exp (s • Φ))) := by
    intro s hs
    have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (s • Φ) ^ n) (exp (s • Φ)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s • Φ)
    refine isTwoPositive_dualMapL_of_hasSum b (fun n => ?_) hsum
    have hterm : ((n.factorial : ℂ))⁻¹ • (s • Φ) ^ n
        = (((n.factorial : ℝ))⁻¹ * s ^ n : ℝ) • Φ ^ n := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) s Φ, smul_pow, smul_smul,
        RCLike.real_smul_eq_coe_smul (K := ℂ) (((n.factorial : ℝ))⁻¹ * s ^ n) (Φ ^ n)]
      push_cast
      ring_nf
    rw [hterm]
    exact isTwoPositive_dualMapL_smul b (by positivity) (isTwoPositive_dualMapL_pow b hΦtwo n)
  have hexpΨ : ∀ s : ℝ, IsTwoPositive (dualMapL b (exp (s • Ψ))) := by
    intro s
    rw [hΨdef, exp_smul_sandwich_add_star]
    exact isTwoPositive_dualMapL_sandwich_star b _
  rw [hgt]
  refine isTwoPositive_dualMapL_of_tendsto b (l := atTop)
    (Ψn := fun n : ℕ => (exp ((t / n) • Φ) * exp ((t / n) • Ψ)) ^ n) (fun n => ?_) (fun T => ?_)
  · exact isTwoPositive_dualMapL_pow b
      (isTwoPositive_dualMapL_comp b (hexpΦ (t / n) (by positivity)) (hexpΨ (t / n))) n
  · exact ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto _).comp
      (C0Semigroup.tendsto_exp_trotter _ _ t)

/-- **A bounded GKSL semigroup is a trace-norm contraction.**

On the positive cone this is trace preservation, `‖exp (t 𝓛) T‖₁ = tr (exp (t 𝓛) T) = tr T`;
the extension to the complex trace class with the *same* constant is
`TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL`, fed with the 2-positivity above. -/
theorem norm_gkslSemigroup_le (b : HilbertBasis ι ℂ H) {Hm : H →L[ℂ] H}
    (hHm : IsSelfAdjoint Hm) (Lj : Fin K → (H →L[ℂ] H)) {t : ℝ} (ht : 0 ≤ t) :
    ‖(gkslSemigroup Hm Lj) t‖ ≤ 1 := by
  refine opNorm_le_of_isTwoPositive_dualMapL b
    (isTwoPositive_dualMapL_gkslSemigroup b hHm Lj ht) zero_le_one fun T hT => ?_
  have hpos : 0 ≤ ((gkslSemigroup Hm Lj) t T).toCLM :=
    isPositivityPreserving_gkslSemigroup hHm Lj ht T hT
  have h1 : (‖(gkslSemigroup Hm Lj) t T‖ : ℂ) = trace ((gkslSemigroup Hm Lj) t T).toCLM :=
    (trace_eq_norm_of_nonneg hpos).symm
  have h2 : trace ((gkslSemigroup Hm Lj) t T).toCLM = trace T.toCLM :=
    isTracePreserving_gkslSemigroup Hm Lj t T
  have h3 : (‖(gkslSemigroup Hm Lj) t T‖ : ℂ) = (‖T‖ : ℂ) := by
    rw [h1, h2, trace_eq_norm_of_nonneg hT]
  rw [one_mul]
  exact le_of_eq (Complex.ofReal_injective h3)

/-- **A bounded GKSL semigroup with self-adjoint Hamiltonian is a contraction semigroup.** -/
theorem isContraction_gkslSemigroup (b : HilbertBasis ι ℂ H) {Hm : H →L[ℂ] H}
    (hHm : IsSelfAdjoint Hm) (Lj : Fin K → (H →L[ℂ] H)) :
    (gkslSemigroup Hm Lj).IsContraction := fun t ht => by
  simpa using norm_gkslSemigroup_le b hHm Lj ht

end BoundedGKSL
