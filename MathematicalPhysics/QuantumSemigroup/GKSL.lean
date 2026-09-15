/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Markov
import MathematicalPhysics.OperatorSemigroup.BoundedGenerator

/-!
# The GKSL generator with bounded coefficients

For a bounded Hamiltonian `Hm` and finitely many bounded jump operators `Lⱼ`, the
**Gorini–Kossakowski–Sudarshan–Lindblad** superoperator is

`𝓛 x = -i [Hm, x] + ∑ⱼ (Lⱼ x Lⱼ⋆ - ½ {Lⱼ⋆ Lⱼ, x})`.

Every term is of the form `x ↦ A x B` with `A`, `B` bounded, and the trace-class operators
are a two-sided ideal with `‖A x B‖₁ ≤ ‖A‖ ‖B‖ ‖x‖₁` (`IsTraceClass.mul_left`/`mul_right`).
So `𝓛` is a *bounded* operator on `𝓢¹(H)`, and `C0Semigroup.ofBounded` turns it into a
`C₀`-semigroup `t ↦ exp (t 𝓛)` with no analytic work at all.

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

## Main definitions

* `TraceClassOp.sandwich A B` — `x ↦ A x B`, as a bounded operator on `𝓢¹(H)`.
* `gksl Hm L` — the GKSL superoperator, a bounded operator on `𝓢¹(H)`.
* `gkslSemigroup Hm L` — the `C₀`-semigroup it generates.

## Main results

* `TraceClassOp.norm_sandwich_le` — `‖A x B‖₁ ≤ ‖A‖ ‖B‖ ‖x‖₁`.
* `trace_gksl_apply` — `tr (𝓛 x) = 0`.
* `hasGeneratorAt_gkslSemigroup` — the generator of `gkslSemigroup Hm L` is `𝓛`, on all of
  `𝓢¹(H)`.
* `TraceClassOp.isPositivityPreserving_sandwich_star` and
  `isPositivityPreserving_dissipator` — `x ↦ A x A⋆`, and hence the completely positive part
  `x ↦ ∑ⱼ Lⱼ x Lⱼ⋆` of `𝓛`, preserve positivity.

## What is *not* here

Positivity preservation of `exp (t 𝓛)` is genuinely harder, and is **not** proved.  `𝓛`
itself is not positivity preserving (its Hamiltonian part is not), so the exponential series
has terms of both signs and no termwise argument works.  The standard proof splits
`𝓛 = Φ + Ψ` with `Φ x = ∑ⱼ Lⱼ x Lⱼ⋆` — positivity preserving, whence so is `exp (t Φ)`, by
`IsPositivityPreserving.sum`, `.add` and `.of_tendsto` on the partial sums — and
`Ψ x = G x + x G⋆` with `G = -i Hm - ½ ∑ⱼ Lⱼ⋆Lⱼ`, whose exponential is the conjugation
`x ↦ exp (t G) x exp (t G)⋆`, positivity preserving by
`isPositivityPreserving_sandwich_star`.  Recombining the two needs a Trotter product or
Dyson expansion, neither of which is available in this repository; the missing ingredient is
a Trotter–Kato-type theorem for bounded generators.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceClassOp

/-- `toCLM` commutes with finite sums, being additive. -/
theorem toCLM_sum {ι : Type*} (s : Finset ι) (f : ι → TraceClassOp H) :
    (∑ i ∈ s, f i).toCLM = ∑ i ∈ s, (f i).toCLM := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toCLM_add, ih]

/-! ### `x ↦ A x B` as a bounded operator on `𝓢¹(H)` -/

/-- `‖A T B‖₁ ≤ ‖A‖ ‖B‖ ‖T‖₁`, the two-sided ideal bound, in `ℝ≥0∞`. -/
theorem traceNorm_sandwich_le (A B T : H →L[ℂ] H) :
    traceNorm (A * T * B) ≤ (‖A‖₊ : ℝ≥0∞) * (‖B‖₊ : ℝ≥0∞) * traceNorm T := by
  calc traceNorm (A * T * B) ≤ traceNorm (A * T) * (‖B‖₊ : ℝ≥0∞) :=
        traceNorm_mul_right_le _ _
    _ ≤ ((‖A‖₊ : ℝ≥0∞) * traceNorm T) * (‖B‖₊ : ℝ≥0∞) := by
        gcongr
        exact traceNorm_mul_le A T
    _ = (‖A‖₊ : ℝ≥0∞) * (‖B‖₊ : ℝ≥0∞) * traceNorm T := by ring

/-- `T ↦ A T B` on the trace-class operators, as a linear map.  Well defined by the ideal
property `IsTraceClass.mul_left`/`mul_right`. -/
noncomputable def sandwichₗ (A B : H →L[ℂ] H) : TraceClassOp H →ₗ[ℂ] TraceClassOp H where
  toFun T := mk (A * T.toCLM * B) ((T.isTraceClass.mul_left A).mul_right B)
  map_add' S T := toCLM_injective (by simp [mul_add, add_mul])
  map_smul' c T := toCLM_injective (by simp)

/-- The ideal bound, read in the trace norm of `𝓢¹(H)`. -/
theorem norm_sandwichₗ_le (A B : H →L[ℂ] H) (T : TraceClassOp H) :
    ‖sandwichₗ A B T‖ ≤ ‖A‖ * ‖B‖ * ‖T‖ := by
  change (traceNorm (A * T.toCLM * B)).toReal ≤ ‖A‖ * ‖B‖ * (traceNorm T.toCLM).toReal
  have hfin : (‖A‖₊ : ℝ≥0∞) * (‖B‖₊ : ℝ≥0∞) * traceNorm T.toCLM ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      T.isTraceClass
  have h := ENNReal.toReal_mono hfin (traceNorm_sandwich_le A B T.toCLM)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    coe_nnnorm, coe_nnnorm] at h

/-- **`T ↦ A T B` as a bounded operator on `𝓢¹(H)`**, of norm at most `‖A‖ ‖B‖`.  Every
term of a GKSL generator with bounded coefficients is of this shape. -/
noncomputable def sandwich (A B : H →L[ℂ] H) : TraceClassOp H →L[ℂ] TraceClassOp H :=
  LinearMap.mkContinuous (sandwichₗ A B) (‖A‖ * ‖B‖) (norm_sandwichₗ_le A B)

theorem sandwich_toCLM (A B : H →L[ℂ] H) (T : TraceClassOp H) :
    (sandwich A B T).toCLM = A * T.toCLM * B := rfl

theorem norm_sandwich_le (A B : H →L[ℂ] H) (T : TraceClassOp H) :
    ‖sandwich A B T‖ ≤ ‖A‖ * ‖B‖ * ‖T‖ := norm_sandwichₗ_le A B T

/-- **`tr (A T B) = tr (B A T)`.**  Cyclicity applied to the trace-class operator `A T` and
the bounded operator `B`; this single identity is what makes `tr (𝓛 x) = 0` work. -/
theorem trace_sandwich (A B : H →L[ℂ] H) (T : TraceClassOp H) :
    trace ((sandwich A B T).toCLM) = trace (B * A * T.toCLM) := by
  rw [sandwich_toCLM, mul_assoc B A T.toCLM]
  exact trace_mul_comm (T.isTraceClass.mul_left A) B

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
  rw [sandwich_toCLM, ContinuousLinearMap.nonneg_iff_isPositive]
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT).conj_adjoint A
  simpa [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, mul_assoc] using h

end TraceClassOp

/-! ### The GKSL superoperator -/

open TraceClassOp in
/-- **The GKSL (Lindblad) superoperator**

`𝓛 x = -i (Hm x - x Hm) + ∑ⱼ (Lⱼ x Lⱼ⋆ - ½ Lⱼ⋆Lⱼ x - ½ x Lⱼ⋆Lⱼ)`,

assembled out of `sandwich`es so that boundedness on `𝓢¹(H)` is automatic.  `Hm` is meant
to be self-adjoint, but nothing below needs that: the definition and the trace identity hold
for any bounded `Hm`. -/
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
    toCLM_smul, toCLM_sum, sandwich_toCLM, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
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
