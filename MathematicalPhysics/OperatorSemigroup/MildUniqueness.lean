/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.LaplaceInjective
import MathematicalPhysics.OperatorSemigroup.Laplace
import MathematicalPhysics.OperatorSemigroup.Core

/-!
# Uniqueness of the solution of the integrated Cauchy problem on a core

`C0Semigroup.ext_of_generator_eq` (`Laplace.lean`) says that a `C₀`-semigroup is determined by
its generator.  This file proves a much stronger statement, in the spirit of
Chebotarev–Fagnola: a family `U t` of bounded operators which is **not assumed to be a
semigroup at all** — only strongly continuous and exponentially bounded — is determined by the
*integrated* equation

`U t x = x + ∫₀ᵗ U s (A x) ds`                                                            (∗)

for `x` in a **core** of the generator `A` of a `C₀`-semigroup `S`: any such `U` is `S`.

## Main definitions

* `ExpBoundedFamily U M w` — the two standing hypotheses on the candidate solution: every
  orbit `t ↦ U t x` is continuous on `[0, ∞)`, and `‖U t‖ ≤ M exp (w t)` there.  No semigroup
  law, no positivity, no contractivity.

## Main results

* `C0Semigroup.exists_seq_tendsto_of_dense_range` — the **core property in sequential form**,
  from the hypothesis the generation theorems actually produce: if `(lam - A)(D)` is dense for
  a single `lam` past the growth rate, every point of the graph of `A` is a limit of points of
  the graph of `A|_D`.
* `ExpBoundedFamily.smul_laplaceIntegral_sub` — the Laplace transform of (∗):
  `lam Û(lam) x - Û(lam) y = x`, i.e. `Û(lam) (lam - A) = 1` on the domain.
* `ExpBoundedFamily.eq_of_integral_eq_on_genDomain` — **the theorem**, with (∗) assumed on the
  whole domain of `A`: `U t = S t` for every `t ≥ 0`.
* `C0Semigroup.eq_of_integral_eq_on_core` — the same from (∗) **on a core only**, the core
  given by a dense range `(lam - A)(D)`.
* `C0Semigroup.eq_of_integral_eq_of_hasCore` — the same with the core packaged as
  `LinearPMap.HasCore`.
* `C0Semigroup.ext_of_generator_extends` — the semigroup form: a `C₀`-semigroup whose
  generator extends `A` on the core equals `S`.
* `C0Semigroup.ext_of_generator_le_of_isQuasiContraction` — for quasi-contractions the same
  conclusion has a five-line proof, by m-dissipativity rather than by Laplace transforms: a
  dissipative extension of an m-dissipative operator is trivial.

## The proof

1.  The core hypothesis upgrades (∗) from the core to all of `D(A)`: both sides of (∗) are
    continuous in `(x, A x)` jointly, by the uniform bound on `‖U s‖` over `[0, t]`.
2.  Multiplying (∗) by `exp (-lam t)` and integrating over `(0, ∞)` gives
    `lam Û(lam) x - Û(lam) (A x) = x`.  This is done not by Fubini but by the fundamental
    theorem of calculus on the half-line
    (`MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`) applied to
    `h t = exp (-lam t) U t x`, whose derivative is `exp (-lam t) U t (A x) - lam h t` and
    which tends to `0` at `+∞`.
3.  `lam - A` is onto (its inverse is the Laplace transform `R(lam)` of `S`), so
    `Û(lam) = R(lam) = Ŝ(lam)` on all of `E`, for **every** `lam` past both growth rates.
4.  `LaplaceTransform.eq_of_integral_exp_neg_smul_eq` finishes.

Step 3 is the reason step 1 is needed: the density hypothesis is available at a single `lam`,
whereas the Laplace transform must be inverted on a whole half-line of `lam`'s.
-/

open Filter Topology Set MeasureTheory

/-! ### Strongly continuous exponentially bounded families -/

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- A **strongly continuous, exponentially bounded family** of bounded operators on `[0, ∞)`:
every orbit is continuous, and `‖U t‖ ≤ M exp (w t)`.

This is everything that is assumed of the candidate solution in
`C0Semigroup.eq_of_integral_eq_on_core`; in particular, no semigroup law. -/
structure ExpBoundedFamily (U : ℝ → E →L[𝕜] E) (M w : ℝ) : Prop where
  /-- Every orbit is continuous on `[0, ∞)`. -/
  continuousOn : ∀ x : E, ContinuousOn (fun t : ℝ => U t x) (Ici 0)
  /-- The exponential bound. -/
  norm_le : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ M * Real.exp (w * t)

namespace ExpBoundedFamily

variable {U : ℝ → E →L[𝕜] E} {M w : ℝ}

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
theorem nonneg (hU : ExpBoundedFamily U M w) : 0 ≤ M := by
  have h := hU.norm_le 0 le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  exact le_trans (norm_nonneg _) h

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- The pointwise form of the exponential bound. -/
theorem norm_apply_le (hU : ExpBoundedFamily U M w) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖U t x‖ ≤ M * ‖x‖ * Real.exp (w * t) := by
  calc ‖U t x‖ ≤ ‖U t‖ * ‖x‖ := (U t).le_opNorm x
    _ ≤ M * Real.exp (w * t) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (hU.norm_le t ht) (norm_nonneg _)
    _ = M * ‖x‖ * Real.exp (w * t) := by ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- A `C₀`-semigroup is such a family. -/
theorem of_c0Semigroup {T : C0Semigroup 𝕜 E} (hT : T.HasExpBound M w) :
    ExpBoundedFamily (fun t => T t) M w :=
  ⟨fun x => T.continuousOn_apply x, hT.norm_le⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- Orbits are interval-integrable over any interval of nonnegative times. -/
theorem intervalIntegrable (hU : ExpBoundedFamily U M w) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => U s x) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht]
  exact (hU.continuousOn x).mono fun s hs => Set.mem_Ici.mpr hs.1

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- Absolute convergence of the Laplace integral of an orbit. -/
theorem integrableOn_exp_neg (hU : ExpBoundedFamily U M w) (x : E) {lam : ℝ} (hlam : w < lam) :
    IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • U t x) (Ioi 0) :=
  LaplaceTransform.integrableOn_exp_neg_smul (hU.continuousOn x)
    (fun _s hs => hU.norm_apply_le x hs) hlam

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- **Perturbing the initial vector perturbs the integrated orbit continuously**, uniformly on
`[0, t]`.  The analogue for a semigroup is `C0Semigroup.tendsto_integral_of_tendsto`. -/
theorem tendsto_intervalIntegral (hU : ExpBoundedFamily U M w) {ι : Type*} {l : Filter ι}
    {v : ι → E} {z : E} (hv : Tendsto v l (𝓝 z)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, U s (v n)) l (𝓝 (∫ s in (0 : ℝ)..t, U s z)) := by
  set C : ℝ := M * Real.exp (|w| * t) with hC
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t, ∀ u : E, ‖U s u‖ ≤ C * ‖u‖ := by
    intro s hs u
    rw [Set.uIoc_of_le ht] at hs
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs.1
    have hle : w * s ≤ |w| * t := by
      calc w * s ≤ |w| * s := mul_le_mul_of_nonneg_right (le_abs_self w) hs0
        _ ≤ |w| * t := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg w)
    calc ‖U s u‖ ≤ M * Real.exp (w * s) * ‖u‖ :=
          le_trans ((U s).le_opNorm u)
            (mul_le_mul_of_nonneg_right (hU.norm_le s hs0) (norm_nonneg _))
      _ ≤ C * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hU.nonneg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (g := fun n => C * ‖v n - z‖ * |t - 0|) ?_ ?_
  · filter_upwards with n
    have he : (∫ s in (0 : ℝ)..t, U s (v n)) - ∫ s in (0 : ℝ)..t, U s z
        = ∫ s in (0 : ℝ)..t, U s (v n - z) := by
      rw [← intervalIntegral.integral_sub (hU.intervalIntegrable _ ht)
        (hU.intervalIntegrable _ ht)]
      exact intervalIntegral.integral_congr fun s _ => by simp
    rw [he]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => hbound s hs _
  · have h1 : Tendsto (fun n => ‖v n - z‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hv
    simpa using ((h1.const_mul C).mul_const |t - 0|)

end ExpBoundedFamily

/-! ### The core property, in the form the generation theorems produce -/

namespace C0Semigroup

/-- **The sequential core property from a single dense range.**

If `lam - A` has dense range on a family `d` of domain points, for one `lam` past the growth
rate of `T`, then every point `(x, y)` of the graph of the generator is a limit of points
`(d uₙ, a uₙ)`.  The proof is the classical one: the resolvent `R(lam)` is bounded and maps
`(lam - A) (d i)` back to `d i`.

This is `C0Semigroup.exists_seq_tendsto_generator` with the invariance hypothesis replaced by
the dense-range hypothesis; the latter is what
`Bosonic.GKSL.exists_c0Semigroup_traceClass_of_momentBound` exports. -/
theorem exists_seq_tendsto_of_dense_range {T : C0Semigroup 𝕜 E} {M w lam : ℝ}
    (hT : T.HasExpBound M w) (hlam : w < lam) {ι : Type*} {d a : ι → E}
    (hgen : ∀ i, T.HasGeneratorAt (d i) (a i))
    (hdense : Dense (Set.range fun i => lam • d i - a i))
    {x y : E} (hxy : T.HasGeneratorAt x y) :
    ∃ u : ℕ → ι, Tendsto (fun n => d (u n)) atTop (𝓝 x) ∧
      Tendsto (fun n => a (u n)) atTop (𝓝 y) := by
  classical
  have hR : ∀ i : ι, laplace hT hlam (lam • d i - a i) = d i := fun i =>
    hT.laplaceFun_apply_sub hlam (hgen i)
  have hRx : laplace hT hlam (lam • x - y) = x := hT.laplaceFun_apply_sub hlam hxy
  obtain ⟨p, hp, hplim⟩ := mem_closure_iff_seq_limit.mp (hdense (lam • x - y))
  choose u hu using hp
  have hd : Tendsto (fun n => d (u n)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n => laplace hT hlam (p n)) atTop
        (𝓝 (laplace hT hlam (lam • x - y))) :=
      ((laplace hT hlam).continuous.tendsto _).comp hplim
    rw [hRx] at h1
    refine h1.congr fun n => ?_
    rw [← hu n, hR (u n)]
  refine ⟨u, hd, ?_⟩
  have h2 : Tendsto (fun n => lam • d (u n) - p n) atTop (𝓝 (lam • x - (lam • x - y))) :=
    (hd.const_smul lam).sub hplim
  rw [show lam • x - (lam • x - y) = y from by abel] at h2
  refine h2.congr fun n => ?_
  rw [← hu n]
  module

end C0Semigroup

namespace ExpBoundedFamily

variable {U : ℝ → E →L[𝕜] E} {MU wU : ℝ}

/-! ### The Laplace transform of the integrated equation -/

omit [IsScalarTower ℝ 𝕜 E] in
/-- **`Û(lam) (lam - A) = 1`.**  If `U t x = x + ∫₀ᵗ U s y ds` for every `t ≥ 0`, then the
Laplace transform of `U` inverts `lam - A` at `x`, where `y = A x`.

The proof is the fundamental theorem of calculus on `(0, ∞)`, applied to
`h t = exp (-lam t) U t x`: its derivative is `exp (-lam t) U t y - lam exp (-lam t) U t x`,
it starts at `x` and tends to `0` at `+∞`, so the integral of the derivative is `-x`. -/
theorem smul_laplaceIntegral_sub (hU : ExpBoundedFamily U MU wU) {lam : ℝ} (hlam : wU < lam)
    {x y : E} (heq : ∀ t : ℝ, 0 ≤ t → U t x = x + ∫ s in (0 : ℝ)..t, U s y) :
    lam • (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • U t x)
      - (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • U t y) = x := by
  -- the value at `0`
  have hh0 : Real.exp (-(lam * 0)) • U 0 x = x := by
    have hz := heq 0 le_rfl
    simp only [intervalIntegral.integral_same, add_zero] at hz
    simp [hz]
  -- `t ↦ U t x` is differentiable on `(0, ∞)`, with derivative `U t y`
  have hUcy : ContinuousOn (fun s : ℝ => U s y) (Ioi 0) :=
    (hU.continuousOn y).mono fun s hs => Set.mem_Ici.mpr (le_of_lt hs)
  have hderivx : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => U s x) (U t y) t := by
    intro t htt
    have ht0 : (0 : ℝ) < t := htt
    have hFTC : HasDerivAt (fun r : ℝ => x + ∫ s in (0 : ℝ)..r, U s y) (U t y) t := by
      refine HasDerivAt.const_add x (intervalIntegral.integral_hasDerivAt_right
        (hU.intervalIntegrable y ht0.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hUcy t htt) ?_)
      exact hUcy.continuousAt (Ioi_mem_nhds ht0)
    refine hFTC.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht0] with r hr
    exact heq r (le_of_lt hr)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.exp (-(lam * s)) • U s x)
        (Real.exp (-(lam * t)) • U t y + (-(lam * Real.exp (-(lam * t)))) • U t x) t := by
    intro t htt
    have h0 : HasDerivAt (fun s : ℝ => -(lam * s)) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(lam * s)))
        (-(lam * Real.exp (-(lam * t)))) t := by
      have h1 := h0.exp
      convert h1 using 1
      ring
    have hsm := hexp.smul (hderivx t htt)
    have hfun : ((fun s : ℝ => Real.exp (-(lam * s))) • fun s : ℝ => U s x)
        = fun s : ℝ => Real.exp (-(lam * s)) • U s x := rfl
    rwa [hfun] at hsm
  -- the limit at `+∞`
  have htend : Tendsto (fun t : ℝ => Real.exp (-(lam * t)) • U t x) atTop (𝓝 0) := by
    have hg : Tendsto (fun t : ℝ => MU * ‖x‖ * Real.exp (-((lam - wU) * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (lam - wU) * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by linarith) tendsto_id
      have h2 : Tendsto (fun t : ℝ => Real.exp (-((lam - wU) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      simpa using h2.const_mul (MU * ‖x‖)
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(lam * t)) * ‖U t x‖
        ≤ Real.exp (-(lam * t)) * (MU * ‖x‖ * Real.exp (wU * t)) :=
          mul_le_mul_of_nonneg_left (hU.norm_apply_le x ht0) (Real.exp_pos _).le
      _ = MU * ‖x‖ * (Real.exp (-(lam * t)) * Real.exp (wU * t)) := by ring
      _ = MU * ‖x‖ * Real.exp (-((lam - wU) * t)) := by rw [← Real.exp_add]; ring_nf
  -- integrability of the derivative
  have hi1 : IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • U t y) (Ioi 0) :=
    hU.integrableOn_exp_neg y hlam
  have hi2 : IntegrableOn (fun t : ℝ => (-(lam * Real.exp (-(lam * t)))) • U t x) (Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => (-lam) • (Real.exp (-(lam * t)) • U t x)) (Ioi 0) :=
      (hU.integrableOn_exp_neg x hlam).smul (-lam)
    refine MeasureTheory.IntegrableOn.congr_fun hb (fun t _ => ?_) measurableSet_Ioi
    rw [smul_smul]
    congr 1
    ring
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • U t y
      + (-(lam * Real.exp (-(lam * t)))) • U t x) (Ioi 0) := hi1.add hi2
  -- the fundamental theorem of calculus on the half-line
  have hcont0 : ContinuousWithinAt (fun t : ℝ => Real.exp (-(lam * t)) • U t x) (Ici 0) 0 := by
    refine ContinuousWithinAt.smul ?_ ((hU.continuousOn x) 0 (Set.mem_Ici.mpr le_rfl))
    exact
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousWithinAt
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hi htend
  rw [hh0, zero_sub] at hFTC
  -- expand the integral of the derivative
  have hneg : ∫ t in Ioi (0 : ℝ), (-(lam * Real.exp (-(lam * t)))) • U t x
      = -(lam • ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • U t x) := by
    rw [← integral_smul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    module
  rw [integral_add hi1 hi2, hneg] at hFTC
  linear_combination (norm := module) -hFTC

/-! ### Uniqueness, given the integrated equation on the whole domain -/

/-- **Uniqueness of the solution of the integrated Cauchy problem.**

Let `T` be a `C₀`-semigroup with generator `A`.  A strongly continuous, exponentially bounded
family `U` which satisfies `U t x = x + ∫₀ᵗ U s (A x) ds` for every `x` in the domain of `A`
and every `t ≥ 0` is `T`.

Nothing else is assumed of `U`: no semigroup law, no positivity, no contractivity. -/
theorem eq_of_integral_eq_on_genDomain (hU : ExpBoundedFamily U MU wU) {T : C0Semigroup 𝕜 E}
    {MT wT : ℝ} (hT : T.HasExpBound MT wT)
    (hUeq : ∀ x y : E, T.HasGeneratorAt x y →
      ∀ t : ℝ, 0 ≤ t → U t x = x + ∫ s in (0 : ℝ)..t, U s y)
    {t : ℝ} (ht : 0 ≤ t) : U t = T t := by
  set nu : ℝ := max wT wU with hnu
  -- the two Laplace transforms agree, for every `mu` past both growth rates
  have hlap : ∀ mu : ℝ, nu < mu → ∀ z : E,
      (∫ r in Ioi (0 : ℝ), Real.exp (-(mu * r)) • U r z)
        = ∫ r in Ioi (0 : ℝ), Real.exp (-(mu * r)) • T r z := by
    intro mu hmu z
    have hmuT : wT < mu := lt_of_le_of_lt (le_max_left _ _) hmu
    have hmuU : wU < mu := lt_of_le_of_lt (le_max_right _ _) hmu
    set x : E := T.laplaceFun mu z with hxdef
    set y : E := mu • x - z with hydef
    have hxy : T.HasGeneratorAt x y := hT.hasGeneratorAt_laplaceFun hmuT z
    have hz : mu • x - y = z := by rw [hydef]; abel
    have hkey := hU.smul_laplaceIntegral_sub hmuU (hUeq x y hxy)
    have hi1 : IntegrableOn (fun r : ℝ => Real.exp (-(mu * r)) • U r x) (Ioi 0) :=
      hU.integrableOn_exp_neg x hmuU
    have hi2 : IntegrableOn (fun r : ℝ => Real.exp (-(mu * r)) • U r y) (Ioi 0) :=
      hU.integrableOn_exp_neg y hmuU
    calc (∫ r in Ioi (0 : ℝ), Real.exp (-(mu * r)) • U r z)
        = ∫ r in Ioi (0 : ℝ), (mu • (Real.exp (-(mu * r)) • U r x)
            - Real.exp (-(mu * r)) • U r y) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
          rw [← hz, map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_comm]
      _ = mu • (∫ r in Ioi (0 : ℝ), Real.exp (-(mu * r)) • U r x)
            - ∫ r in Ioi (0 : ℝ), Real.exp (-(mu * r)) • U r y := by
          have hi1' : IntegrableOn
              (fun r : ℝ => mu • (Real.exp (-(mu * r)) • U r x)) (Ioi 0) := hi1.smul mu
          rw [integral_sub hi1' hi2, integral_smul]
      _ = x := hkey
      _ = ∫ r in Ioi (0 : ℝ), Real.exp (-(mu * r)) • T r z := rfl
  -- Laplace injectivity
  refine ContinuousLinearMap.ext fun z => ?_
  refine LaplaceTransform.eq_of_integral_exp_neg_smul_eq
    (hU.continuousOn z) (T.continuousOn_apply z) (M := (MU + MT) * ‖z‖) (w := nu) (lam₀ := nu)
    le_rfl ?_ ?_ (fun mu hmu => hlap mu hmu z) ht
  · intro s hs
    calc ‖U s z‖ ≤ MU * ‖z‖ * Real.exp (wU * s) := hU.norm_apply_le z hs
      _ ≤ (MU + MT) * ‖z‖ * Real.exp (nu * s) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
          · exact mul_le_mul_of_nonneg_right (by linarith [hT.nonneg]) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs
          · exact mul_nonneg (by linarith [hU.nonneg, hT.nonneg]) (norm_nonneg _)
  · intro s hs
    calc ‖T s z‖ ≤ MT * ‖z‖ * Real.exp (wT * s) :=
          (ExpBoundedFamily.of_c0Semigroup hT).norm_apply_le z hs
      _ ≤ (MU + MT) * ‖z‖ * Real.exp (nu * s) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ?_
          · exact mul_le_mul_of_nonneg_right (by linarith [hU.nonneg]) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs
          · exact mul_nonneg (by linarith [hU.nonneg, hT.nonneg]) (norm_nonneg _)

end ExpBoundedFamily

/-! ### Uniqueness from the integrated equation on a core -/

namespace C0Semigroup

/-- **Uniqueness of the solution of the integrated Cauchy problem on a core.**

Let `T` be a `C₀`-semigroup with generator `A`, and let `(d i, a i)` be points of the graph of
`A` whose image under `lam - A` is dense for one `lam` past the growth rate of `T` — that is, a
*core*.  Then **any** family `U` of bounded operators which is strongly continuous and
exponentially bounded on `[0, ∞)` and satisfies

`U t (d i) = d i + ∫₀ᵗ U s (a i) ds`

for every `i` and every `t ≥ 0` coincides with `T`.

Nothing else is assumed of `U`: no semigroup law, no positivity, no contractivity.  This is the
abstract form of Chebotarev–Fagnola's uniqueness theorem for the minimal quantum dynamical
semigroup (their Corollary 3.23), with "the closure of `A|_D` generates" playing the role of
conservativity. -/
theorem eq_of_integral_eq_on_core {T : C0Semigroup 𝕜 E} {MT wT lam : ℝ}
    (hT : T.HasExpBound MT wT) (hlam : wT < lam) {U : ℝ → E →L[𝕜] E} {MU wU : ℝ}
    (hU : ExpBoundedFamily U MU wU) {ι : Type*} {d a : ι → E}
    (hgen : ∀ i, T.HasGeneratorAt (d i) (a i))
    (hdense : Dense (Set.range fun i => lam • d i - a i))
    (hUeq : ∀ (i : ι) (t : ℝ), 0 ≤ t → U t (d i) = d i + ∫ s in (0 : ℝ)..t, U s (a i))
    {t : ℝ} (ht : 0 ≤ t) : U t = T t := by
  refine hU.eq_of_integral_eq_on_genDomain hT (fun x y hxy s hs => ?_) ht
  obtain ⟨u, hdlim, halim⟩ := exists_seq_tendsto_of_dense_range hT hlam hgen hdense hxy
  have h1 : Tendsto (fun n => U s (d (u n))) atTop (𝓝 (U s x)) :=
    ((U s).continuous.tendsto x).comp hdlim
  have h2 : Tendsto (fun n => d (u n) + ∫ r in (0 : ℝ)..s, U r (a (u n))) atTop
      (𝓝 (x + ∫ r in (0 : ℝ)..s, U r y)) :=
    hdlim.add (hU.tendsto_intervalIntegral halim hs)
  exact tendsto_nhds_unique (h1.congr fun n => hUeq (u n) s hs) h2

/-- **The same, with the core packaged as `LinearPMap.HasCore`.**

`D` is a core of the generator `A` of `T`, `U` is strongly continuous and exponentially
bounded, and `U` solves the integrated equation on `D`; then `U t = T t` for every `t ≥ 0`. -/
theorem eq_of_integral_eq_of_hasCore {T : C0Semigroup 𝕜 E} {D : Submodule 𝕜 E}
    (hcore : T.generator.HasCore D) {U : ℝ → E →L[𝕜] E} {MU wU : ℝ}
    (hU : ExpBoundedFamily U MU wU)
    (hUeq : ∀ x y : E, x ∈ D → T.HasGeneratorAt x y →
      ∀ t : ℝ, 0 ≤ t → U t x = x + ∫ s in (0 : ℝ)..t, U s y)
    {t : ℝ} (ht : 0 ≤ t) : U t = T t := by
  obtain ⟨MT, wT, hT⟩ := T.exists_hasExpBound
  have hlam : wT < wT + 1 := by linarith
  have hclosable : (T.generator.domRestrict D).IsClosable :=
    T.isClosed_generator.isClosable.leIsClosable LinearPMap.domRestrict_le
  -- `(wT + 1) - A` is onto, so its restriction to the core has dense range
  have hsurj : ∀ v : E, ∃ u : (T.generator.domRestrict D).closure.domain,
      (wT + 1) • (u : E) - (T.generator.domRestrict D).closure u = v := by
    intro v
    rw [hcore.closure_eq]
    refine ⟨⟨laplace hT hlam v, laplace_mem_genDomain hT hlam v⟩, ?_⟩
    change (wT + 1) • laplace hT hlam v
      - T.generator ⟨laplace hT hlam v, laplace_mem_genDomain hT hlam v⟩ = v
    rw [generator_laplace hT hlam v]
    abel
  have hdense := LinearPMap.dense_range_sub_of_surjective_closure hclosable hsurj
  refine eq_of_integral_eq_on_core hT hlam hU
    (d := fun i : (T.generator.domRestrict D).domain => (i : E))
    (a := fun i => (T.generator.domRestrict D) i) (fun i => ?_) hdense (fun i s hs => ?_) ht
  · have hi : (i : E) ∈ D ⊓ T.generator.domain :=
      le_of_eq (LinearPMap.domRestrict_domain _) i.2
    have hval : (T.generator.domRestrict D) i = T.generator ⟨(i : E), hi.2⟩ :=
      LinearPMap.domRestrict_apply rfl
    rw [hval]
    exact T.hasGeneratorAt_generator ⟨(i : E), hi.2⟩
  · have hi : (i : E) ∈ D ⊓ T.generator.domain :=
      le_of_eq (LinearPMap.domRestrict_domain _) i.2
    have hval : (T.generator.domRestrict D) i = T.generator ⟨(i : E), hi.2⟩ :=
      LinearPMap.domRestrict_apply rfl
    rw [hval]
    exact hUeq _ _ hi.1 (T.hasGeneratorAt_generator ⟨(i : E), hi.2⟩) s hs

/-- **A `C₀`-semigroup whose generator extends `A` on a core equals `T`.**

A `C₀`-semigroup `S` automatically satisfies the integrated equation on the domain of its own
generator (`C0Semigroup.sub_eq_integral`), so `C0Semigroup.eq_of_integral_eq_on_core` applies.
In particular **`T` is the unique `C₀`-semigroup, of any growth type, whose generator extends
`A` on the core**. -/
theorem ext_of_generator_extends {T S : C0Semigroup 𝕜 E} {MT wT lam : ℝ}
    (hT : T.HasExpBound MT wT) (hlam : wT < lam) {ι : Type*} {d a : ι → E}
    (hgen : ∀ i, T.HasGeneratorAt (d i) (a i))
    (hdense : Dense (Set.range fun i => lam • d i - a i))
    (hSgen : ∀ i, S.HasGeneratorAt (d i) (a i)) : S = T := by
  obtain ⟨MS, wS, hS⟩ := S.exists_hasExpBound
  refine C0Semigroup.ext fun s hs => ?_
  refine eq_of_integral_eq_on_core hT hlam (ExpBoundedFamily.of_c0Semigroup hS) hgen hdense
    (fun i r hr => ?_) hs
  have hsub := S.sub_eq_integral (hSgen i) hr
  rw [← hsub]
  abel

/-- **The m-dissipative shortcut.**  If `T` and `S` are both `ω`-quasi contraction semigroups
and the generator of `S` extends that of `T`, then `S = T` — with no Laplace transform in
sight.

This is "a dissipative extension of an m-dissipative operator is trivial": for `lam > ω` the
operator `lam - A_S` is injective (`C0Semigroup.eq_zero_of_hasGeneratorAt_smul`), while
`lam - A_T` is onto (its inverse is the Laplace transform of `T`), so the two domains
coincide. -/
theorem ext_of_generator_le_of_isQuasiContraction {T S : C0Semigroup 𝕜 E} {ω : ℝ}
    (hT : T.IsQuasiContraction ω) (hS : S.IsQuasiContraction ω)
    (hle : T.generator ≤ S.generator) : S = T := by
  have hTb : T.HasExpBound 1 ω := HasExpBound.of_isQuasiContraction hT
  have hlam : ω < 1 + ω := by linarith
  have hgraph : S.generator.graph ≤ T.generator.graph := by
    rintro ⟨x, y⟩ hxy
    have hSx : S.HasGeneratorAt x y := (S.hasGeneratorAt_iff_mem_graph).mpr hxy
    obtain ⟨u, hTu⟩ : ∃ u : E,
        T.HasGeneratorAt u ((1 + ω) • u - ((1 + ω) • x - y)) :=
      ⟨_, hTb.hasGeneratorAt_laplaceFun hlam ((1 + ω) • x - y)⟩
    have hSu : S.HasGeneratorAt u ((1 + ω) • u - ((1 + ω) • x - y)) :=
      (S.hasGeneratorAt_iff_mem_graph).mpr
        (LinearPMap.le_graph_of_le hle ((T.hasGeneratorAt_iff_mem_graph).mp hTu))
    have hdiff : S.HasGeneratorAt (u - x) ((1 + ω) • (u - x)) := by
      have hadd := hSu.add (hSx.const_smul (-1 : 𝕜))
      have e1 : u + (-1 : 𝕜) • x = u - x := by rw [neg_one_smul]; abel
      have e2 : ((1 + ω) • u - ((1 + ω) • x - y)) + (-1 : 𝕜) • y = (1 + ω) • (u - x) := by
        rw [neg_one_smul]; module
      rwa [e1, e2] at hadd
    have hux : u = x := sub_eq_zero.mp (S.eq_zero_of_hasGeneratorAt_smul hS hlam hdiff)
    rw [hux] at hTu
    have e : (1 + ω) • x - ((1 + ω) • x - y) = y := by abel
    rw [e] at hTu
    exact (T.hasGeneratorAt_iff_mem_graph).mp hTu
  exact (ext_of_generator_eq (LinearPMap.eq_of_eq_graph
    (le_antisymm (LinearPMap.le_graph_of_le hle) hgraph))).symm

end C0Semigroup
