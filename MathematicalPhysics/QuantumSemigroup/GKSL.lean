/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Markov
import MathematicalPhysics.TraceClass.Sandwich
import MathematicalPhysics.OperatorSemigroup.BoundedGenerator
import MathematicalPhysics.OperatorSemigroup.Trotter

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
* `isTracePreserving_gkslSemigroup` — **`exp (t 𝓛)` preserves the trace**, for any bounded
  `Hm`.

## Where these lemmas belong

The `TraceClassOp.sandwich` lemmas of the section "Exponentiating a one-sided sandwich"
(`sandwich_add_left`, `sandwich_sub_left`, `sandwich_smul_left`, … and the two ring
homomorphisms) belong in `MathematicalPhysics.TraceClass.Sandwich`, and
`IsPositivityPreserving.smul_ofReal`, `.real_smul`, `.pow`, `.exp_smul` belong in
`MathematicalPhysics.QuantumSemigroup.Basic`; they are kept here only to avoid touching those
files in the same change.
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

theorem sandwich_add_left (V V' R : H →L[ℂ] H) :
    sandwich (V + V') R = sandwich V R + sandwich V' R :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [add_mul]

theorem sandwich_add_right (V R R' : H →L[ℂ] H) :
    sandwich V (R + R') = sandwich V R + sandwich V R' :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [mul_add]

theorem sandwich_zero_left (R : H →L[ℂ] H) : sandwich (0 : H →L[ℂ] H) R = 0 :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp

theorem sandwich_zero_right (V : H →L[ℂ] H) : sandwich V (0 : H →L[ℂ] H) = 0 :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp

theorem sandwich_sub_left (V V' R : H →L[ℂ] H) :
    sandwich (V - V') R = sandwich V R - sandwich V' R :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [sub_mul]

theorem sandwich_sub_right (V R R' : H →L[ℂ] H) :
    sandwich V (R - R') = sandwich V R - sandwich V R' :=
  ContinuousLinearMap.ext fun x => toCLM_injective <| by simp [mul_sub]

/-- `toCLM` is `ℝ`-linear too, the `ℝ`-action being the restriction of the `ℂ`-action. -/
theorem toCLM_real_smul (c : ℝ) (T : TraceClassOp H) : (c • T).toCLM = c • T.toCLM := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c T,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c T.toCLM, toCLM_smul]

theorem sandwich_smul_left (c : ℝ) (V R : H →L[ℂ] H) :
    sandwich (c • V) R = c • sandwich V R := by
  refine ContinuousLinearMap.ext fun x => toCLM_injective ?_
  rw [toCLM_sandwich, smul_apply, toCLM_real_smul, toCLM_sandwich, smul_mul_assoc,
    smul_mul_assoc]

theorem sandwich_smul_right (c : ℝ) (V R : H →L[ℂ] H) :
    sandwich V (c • R) = c • sandwich V R := by
  refine ContinuousLinearMap.ext fun x => toCLM_injective ?_
  rw [toCLM_sandwich, smul_apply, toCLM_real_smul, toCLM_sandwich, mul_smul_comm]

/-- **`V ↦ (x ↦ V x)` is a ring homomorphism** into the bounded operators on `𝓢¹(H)`:
`sandwich 1 1 = 1` and `sandwich (V V') 1 = sandwich V 1 ∘ sandwich V' 1`. -/
noncomputable def sandwichLeftRingHom :
    (H →L[ℂ] H) →+* (TraceClassOp H →L[ℂ] TraceClassOp H) where
  toFun V := sandwich V 1
  map_one' := sandwich_one
  map_mul' V V' := by
    change sandwich (V * V') 1 = sandwich V 1 ∘L sandwich V' 1
    rw [sandwich_comp, one_mul]
  map_zero' := sandwich_zero_left 1
  map_add' V V' := sandwich_add_left V V' 1

/-- **`R ↦ (x ↦ x R)` is an anti-homomorphism**, i.e. a ring homomorphism out of the opposite
algebra: `sandwich 1 R ∘ sandwich 1 R' = sandwich 1 (R' R)`. -/
noncomputable def sandwichRightRingHom :
    (H →L[ℂ] H)ᵐᵒᵖ →+* (TraceClassOp H →L[ℂ] TraceClassOp H) where
  toFun R := sandwich 1 R.unop
  map_one' := sandwich_one
  map_mul' R R' := by
    change sandwich 1 (R'.unop * R.unop) = sandwich 1 R.unop ∘L sandwich 1 R'.unop
    rw [sandwich_comp, one_mul]
  map_zero' := sandwich_zero_right 1
  map_add' R R' := sandwich_add_right 1 R.unop R'.unop

theorem continuous_sandwichLeftRingHom :
    Continuous (sandwichLeftRingHom : (H →L[ℂ] H) → TraceClassOp H →L[ℂ] TraceClassOp H) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun V V' => ?_)
  have h : sandwich V (1 : H →L[ℂ] H) - sandwich V' 1 = sandwich (V - V') 1 :=
    (sandwich_sub_left V V' 1).symm
  rw [dist_eq_norm, dist_eq_norm]
  change ‖sandwich V (1 : H →L[ℂ] H) - sandwich V' 1‖ ≤ (1 : ℝ≥0) * ‖V - V'‖
  rw [h, NNReal.coe_one, one_mul]
  refine (norm_sandwich_le _ _).trans ?_
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (V - V'), norm_nonneg (1 : H →L[ℂ] H)]

theorem continuous_sandwichRightRingHom :
    Continuous (sandwichRightRingHom : (H →L[ℂ] H)ᵐᵒᵖ → TraceClassOp H →L[ℂ] TraceClassOp H) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun R R' => ?_)
  have h : sandwich (1 : H →L[ℂ] H) R.unop - sandwich 1 R'.unop
      = sandwich 1 (R.unop - R'.unop) := (sandwich_sub_right 1 R.unop R'.unop).symm
  rw [dist_eq_norm, dist_eq_norm]
  change ‖sandwich (1 : H →L[ℂ] H) R.unop - sandwich 1 R'.unop‖ ≤ (1 : ℝ≥0) * ‖R - R'‖
  rw [h, NNReal.coe_one, one_mul]
  refine (norm_sandwich_le _ _).trans ?_
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖R.unop - R'.unop‖ = ‖R - R'‖ := rfl
  rw [h2]
  nlinarith [norm_nonneg (R - R')]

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

/-! ### Positivity of the exponential of a positivity-preserving map -/

namespace IsPositivityPreserving

variable {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- A nonnegative real multiple of a positivity-preserving map preserves positivity: the
positive operators form a **cone**. -/
theorem real_smul (hΦ : IsPositivityPreserving Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsPositivityPreserving (r • Φ) := by
  intro T hT
  have h : ((r • Φ) T).toCLM = r • (Φ T).toCLM := by
    rw [smul_apply, TraceClassOp.toCLM_real_smul]
  rw [h, RCLike.real_smul_eq_coe_smul (K := ℂ), ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hΦ T hT)).smul_of_nonneg
    (RCLike.ofReal_nonneg.mpr hr)

/-- A nonnegative real scalar, acting through `ℂ`, preserves positivity. -/
theorem smul_ofReal (hΦ : IsPositivityPreserving Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsPositivityPreserving (((r : ℂ)) • Φ) := by
  intro T hT
  rw [smul_apply, TraceClassOp.toCLM_smul, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hΦ T hT)).smul_of_nonneg
    (RCLike.ofReal_nonneg.mpr hr)

/-- Powers of a positivity-preserving map preserve positivity. -/
theorem pow (hΦ : IsPositivityPreserving Φ) (n : ℕ) : IsPositivityPreserving (Φ ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hΦ

/-- **`exp (t Φ)` preserves positivity for `t ≥ 0`** when `Φ` does.

Every partial sum `∑_{n < N} (t^n / n!) Φ^n` is a nonnegative combination of powers of `Φ`,
hence positivity preserving (`real_smul`, `pow`, `sum`); the exponential series converges to
`exp (t Φ)` in the operator norm, so a fortiori strongly, and
`IsPositivityPreserving.of_tendsto` passes the property to the limit.

This is the step that fails for the full GKSL generator: `𝓛` itself is not positivity
preserving, and the partial sums of `exp (t 𝓛)` have terms of both signs. -/
theorem exp_smul (hΦ : IsPositivityPreserving Φ) {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreserving (NormedSpace.exp (t • Φ)) := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n)
      (NormedSpace.exp (t • Φ)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • Φ)
  refine IsPositivityPreserving.of_tendsto (l := Filter.atTop)
    (Φ := fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n) ?_ ?_
  · intro T
    exact ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto _).comp
      hsum.tendsto_sum_nat
  · filter_upwards with N
    refine IsPositivityPreserving.sum _ fun n _ => ?_
    have hterm : ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n
        = (((n.factorial : ℂ))⁻¹ * (t : ℂ) ^ n) • Φ ^ n := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t Φ, smul_pow, smul_smul]
      rfl
    have hscal : ((n.factorial : ℂ))⁻¹ * (t : ℂ) ^ n
        = (((((n.factorial : ℝ))⁻¹ * t ^ n : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hterm, hscal]
    exact (hΦ.pow n).smul_ofReal (by positivity)

end IsPositivityPreserving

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
    rw [show (gkslSemigroup Hm L) t = NormedSpace.exp (t • gksl Hm L) from rfl, gksl_eq_add hHm]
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
  have h := hconst t
  rw [show (gkslSemigroup Hm L) t = NormedSpace.exp (t • gksl Hm L) from rfl]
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
