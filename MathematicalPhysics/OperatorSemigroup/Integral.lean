/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integrating a `C₀`-semigroup, and density of the generator's domain

The generator of a `C₀`-semigroup is defined by a limit that need not exist for any given
vector, so it is not obvious that its domain contains anything at all.  The standard remedy is
to integrate: for every `x` and every `t ≥ 0` the vector

`∫₀ᵗ T s x ds`

*does* lie in the domain, with `A ∫₀ᵗ T s x ds = T t x - x`, and the averages
`t⁻¹ ∫₀ᵗ T s x ds` converge to `x` as `t → 0⁺`.  So the domain is dense.

Everything rests on one estimate, `tendsto_average_apply`: the average of a right-continuous
orbit over `[t₀, t₀+h]` converges to its value at `t₀`.  It is proved directly from the
integral bound `‖∫ f‖ ≤ C |b - a|` rather than through the fundamental theorem of calculus,
which keeps the measure-theoretic side conditions to a minimum.

## Main results

* `C0Semigroup.tendsto_average_apply` — `h⁻¹ ∫_{t₀}^{t₀+h} T s x ds → T t₀ x`.
* `C0Semigroup.hasGeneratorAt_integral` — `A ∫₀ᵗ T s x ds = T t x - x`.
* `C0Semigroup.dense_genDomain` — **the generator is densely defined.**
* `C0Semigroup.hasDerivAt_apply` — **the orbit solves `u' = A u`**: for `x ∈ D(A)` and `t > 0`,
  `t ↦ T t x` is (two-sidedly) differentiable with derivative `T t (A x)`.  At `t = 0` only the
  right derivative exists, `C0Semigroup.hasDerivWithinAt_apply`.
-/

open Filter Topology Set MeasureTheory

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] (T : C0Semigroup 𝕜 E)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- Orbits are interval-integrable over any interval of nonnegative times. -/
lemma intervalIntegrable_apply (x : E) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    IntervalIntegrable (fun s => T s x) volume a c :=
  ContinuousOn.intervalIntegrable <|
    (T.continuousOn_apply x).mono fun _s hs => le_trans (le_inf ha hc) hs.1

omit [IsScalarTower ℝ 𝕜 E] in
/-- **Averaging.**  For `t₀ ≥ 0`, the averages of the orbit over `[t₀, t₀ + h]` converge to
`T t₀ x` as `h → 0⁺`.  This is where the continuity of orbits is used. -/
theorem tendsto_average_apply (x : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun h : ℝ => h⁻¹ • ∫ s in t₀..(t₀ + h), T s x) (𝓝[>] (0 : ℝ)) (𝓝 (T t₀ x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := T.continuousOn_apply x t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδb⟩ := hcont (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {h} hh hdist => ?_⟩
  have hh0 : 0 < h := hh
  have hhδ : h < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  have hint : IntervalIntegrable (fun s => T s x) volume t₀ (t₀ + h) :=
    T.intervalIntegrable_apply x ht₀ (by linarith)
  -- Rewrite the error as the average of the increment.
  have key : h⁻¹ • (∫ s in t₀..(t₀ + h), T s x) - T t₀ x
      = h⁻¹ • ∫ s in t₀..(t₀ + h), (T s x - T t₀ x) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_sub, smul_smul,
      inv_mul_cancel₀ hh0.ne', one_smul]
  -- The increment is uniformly small on the interval.
  have hbound : ∀ s ∈ Set.uIoc t₀ (t₀ + h), ‖T s x - T t₀ x‖ ≤ ε / 2 := by
    intro s hs
    rw [Set.uIoc_of_le (by linarith)] at hs
    have hs0 : (0 : ℝ) ≤ s := le_trans ht₀ hs.1.le
    have hsd : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
      linarith [hs.2]
    have := hδb (Set.mem_Ici.mpr hs0) hsd
    rw [dist_eq_norm] at this
    exact this.le
  rw [dist_eq_norm, key, norm_smul, Real.norm_eq_abs]
  have hnorm : ‖∫ s in t₀..(t₀ + h), (T s x - T t₀ x)‖ ≤ (ε / 2) * |t₀ + h - t₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |t₀ + h - t₀| = h := by rw [add_sub_cancel_left, abs_of_pos hh0]
  rw [habs] at hnorm
  have : |h⁻¹| * ‖∫ s in t₀..(t₀ + h), (T s x - T t₀ x)‖ ≤ |h⁻¹| * ((ε / 2) * h) := by
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  refine lt_of_le_of_lt this ?_
  rw [abs_of_pos (inv_pos.mpr hh0)]
  rw [show h⁻¹ * (ε / 2 * h) = ε / 2 by field_simp]
  linarith

omit [IsScalarTower ℝ 𝕜 E] in
/-- **The integral of an orbit lies in the domain of the generator**, and the generator sends
it to `T t x - x`.

This is the key construction: it produces, out of nothing but continuity, a large supply of
vectors on which the generator is defined. -/
theorem hasGeneratorAt_integral (x : E) {t : ℝ} (ht : 0 ≤ t) :
    T.HasGeneratorAt (∫ s in (0 : ℝ)..t, T s x) (T t x - x) := by
  have hA := T.tendsto_average_apply x ht
  have hB := T.tendsto_average_apply x (le_refl (0 : ℝ))
  rw [T.apply_zero] at hB
  simp only [zero_add] at hB
  refine Tendsto.congr' ?_ (hA.sub hB)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  have i1 : IntervalIntegrable (fun s => T s x) volume 0 t :=
    T.intervalIntegrable_apply x le_rfl ht
  have i2 : IntervalIntegrable (fun s => T s x) volume h t :=
    T.intervalIntegrable_apply x hh0.le ht
  have i3 : IntervalIntegrable (fun s => T s x) volume t (t + h) :=
    T.intervalIntegrable_apply x ht (by linarith)
  have i4 : IntervalIntegrable (fun s => T s x) volume 0 h :=
    T.intervalIntegrable_apply x le_rfl hh0.le
  -- Pushing `T h` through the integral translates the interval.
  have step1 : T h (∫ s in (0 : ℝ)..t, T s x) = ∫ s in h..(t + h), T s x := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (T h) i1]
    have e : ∫ s in (0 : ℝ)..t, T h (T s x) = ∫ s in (0 : ℝ)..t, T (s + h) x := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : (0 : ℝ) ≤ s := le_trans (le_inf le_rfl ht) hs.1
      rw [add_comm s h]
      exact (T.apply_add hh0.le hs0 x).symm
    rw [e]
    simpa using intervalIntegral.integral_comp_add_right (fun s => T s x) h (a := 0) (b := t)
  -- The two overlapping pieces cancel.
  have step2 : (∫ s in h..(t + h), T s x) - (∫ s in (0 : ℝ)..t, T s x)
      = (∫ s in t..(t + h), T s x) - (∫ s in (0 : ℝ)..h, T s x) := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals i2 i3
    have e2 := intervalIntegral.integral_add_adjacent_intervals i4 i2
    rw [← e1, ← e2]
    abel
  rw [step1, step2, smul_sub]

omit [CompleteSpace E] in
/-- The domain of the generator is stable under real scalars. -/
lemma genDomain_real_smul (r : ℝ) {y : E} (hy : y ∈ T.genDomain) : r • y ∈ T.genDomain := by
  rw [← algebraMap_smul 𝕜 r y]
  exact T.genDomain.smul_mem _ hy

/-- **The generator of a `C₀`-semigroup is densely defined.**

The averages `h⁻¹ ∫₀ʰ T s x ds` lie in the domain and converge to `x`. -/
theorem dense_genDomain : Dense (T.genDomain : Set E) := by
  rw [Metric.dense_iff]
  intro x r hr
  have hlim := T.tendsto_average_apply x (le_refl (0 : ℝ))
  rw [T.apply_zero] at hlim
  simp only [zero_add] at hlim
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (h⁻¹ • ∫ s in (0 : ℝ)..h, T s x) ∈ Metric.ball x r :=
    hlim (Metric.ball_mem_nhds x hr)
  obtain ⟨h, hmem, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨h⁻¹ • ∫ s in (0 : ℝ)..h, T s x, hmem, T.genDomain_real_smul _ ?_⟩
  exact ⟨T h x - x, T.hasGeneratorAt_integral x (le_of_lt hpos)⟩

/-! ### The semigroup commutes with its generator -/

omit [CompleteSpace E] in
/-- If `x` is in the domain of the generator then so is `T s x`, and `A (T s x) = T s (A x)`.

This says the flow preserves the domain — the statement that makes "the orbit solves the
abstract Cauchy problem" meaningful. -/
theorem HasGeneratorAt.apply {x y : E} (hx : T.HasGeneratorAt x y) {s : ℝ} (hs : 0 ≤ s) :
    T.HasGeneratorAt (T s x) (T s y) := by
  have hlim : Tendsto (fun h : ℝ => T s (h⁻¹ • (T h x - x))) (𝓝[>] (0 : ℝ)) (𝓝 (T s y)) :=
    ((T s).continuous.tendsto y).comp hx
  refine (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← T.apply_add hs hh0.le,
    ← T.apply_add hh0.le hs, add_comm s h]

omit [CompleteSpace E] in
/-- **The abstract Cauchy problem.**  For `x` in the domain of the generator, the orbit
`t ↦ T t x` is right-differentiable at every `t ≥ 0`, with derivative `T t (A x) = A (T t x)`.

In the Lindblad setting this is exactly the statement that `t ↦ T t ρ` solves the master
equation `dρ/dt = 𝓛(ρ)` with initial condition `ρ`. -/
theorem hasDerivWithinAt_apply {x y : E} (hx : T.HasGeneratorAt x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ => T u x) (T t y) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have hlim : Tendsto (fun h : ℝ => T t (h⁻¹ • (T h x - x))) (𝓝[>] (0 : ℝ)) (𝓝 (T t y)) :=
    ((T t).continuous.tendsto y).comp hx
  have hsub : Tendsto (fun u : ℝ => u - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u : ℝ => u - t) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_sub_right t).tendsto t
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr (Set.mem_Ioi.mp hu)
  refine Tendsto.congr' ?_ (hlim.comp hsub)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : t < u := hu
  have hnn : (0 : ℝ) ≤ u - t := by linarith
  rw [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub,
    ← T.apply_add ht hnn, show t + (u - t) = u by ring]
  rfl

omit [CompleteSpace E] in
/-- The flow preserves the domain of the generator. -/
theorem apply_mem_genDomain {x : E} (hx : x ∈ T.genDomain) {s : ℝ} (hs : 0 ≤ s) :
    T s x ∈ T.genDomain := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨T s y, HasGeneratorAt.apply T hy hs⟩

/-- **The orbit is left-differentiable at every positive time.**

The companion of `hasDerivWithinAt_apply`, which gives the right derivative on `Ici t`.  Together
they give the two-sided `hasDerivAt_apply` below, which is the form stated in the textbooks
(Engel-Nagel Lemma II.1.3(ii), Pazy Thm. 1.2.4(c)).

`t > 0` is genuinely needed: at `t = 0` the orbit is defined only for non-negative times, so there
is nothing to the left of it.

The proof reparametrises by `h = t - u` and uses the semigroup law to write the left difference
quotient as `T (t - h) (h⁻¹ (T h x - x))`.  The inner factor tends to `y`, but `T (t - h)` tends to
`T t` only *strongly*, so the two cannot simply be composed; instead the error splits as

`‖T (t-h) uₕ - T t y‖ ≤ ‖T (t-h)‖ ‖uₕ - y‖ + ‖T (t-h) y - T t y‖`,

where the first factor is bounded uniformly on `[0, t]` by `exists_bound_Icc` and the second
vanishes by strong continuity. -/
theorem hasDerivWithinAt_apply_Iic {x y : E} (hx : T.HasGeneratorAt x y) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun u : ℝ => T u x) (T t y) (Iic t) t := by
  obtain ⟨C, hC0, hC⟩ := T.exists_bound_Icc t
  have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ t :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds ht)
  have hA : Tendsto (fun h : ℝ => C * ‖h⁻¹ • (T h x - x) - y‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => ‖h⁻¹ • (T h x - x) - y‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hx.sub_const y).norm
    simpa using h1.const_mul C
  have hmap : Tendsto (fun h : ℝ => t - h) (𝓝[>] (0 : ℝ)) (nhdsWithin t (Ici (0 : ℝ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun h : ℝ => t - h) (𝓝 (0 : ℝ)) (𝓝 (t - 0)) :=
        (continuous_const.sub continuous_id).tendsto (0 : ℝ)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with h hh
      exact Set.mem_Ici.mpr (by linarith)
  have hB : Tendsto (fun h : ℝ => ‖T (t - h) y - T t y‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont := T.continuousOn_apply y t (Set.mem_Ici.mpr ht.le)
    have hcomp : Tendsto (fun h : ℝ => T (t - h) y) (𝓝[>] (0 : ℝ)) (𝓝 (T t y)) := by
      exact hcont.tendsto.comp hmap
    simpa using (hcomp.sub_const (T t y)).norm
  -- assemble: the slope from the left is `T (t-h) (h⁻¹ • (T h x - x))`
  have hg : Tendsto (fun h : ℝ => T (t - h) (h⁻¹ • (T h x - x))) (𝓝[>] (0 : ℝ)) (𝓝 (T t y)) := by
    have h0 : Tendsto (fun h : ℝ => T (t - h) (h⁻¹ • (T h x - x)) - T t y)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hA.add hB)
      filter_upwards [self_mem_nhdsWithin, hev] with h hh0 hht
      have hh0' : (0 : ℝ) < h := hh0
      have hmem : t - h ∈ Icc (0 : ℝ) t := ⟨by linarith, by linarith⟩
      have hstep : ‖T (t - h) (h⁻¹ • (T h x - x)) - T (t - h) y‖
          ≤ C * ‖h⁻¹ • (T h x - x) - y‖ := by
        have e : T (t - h) (h⁻¹ • (T h x - x)) - T (t - h) y
            = T (t - h) (h⁻¹ • (T h x - x) - y) := by simp
        rw [e]
        exact ((T (t - h)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC _ hmem) (norm_nonneg _))
      have htri : ‖T (t - h) (h⁻¹ • (T h x - x)) - T t y‖
          ≤ ‖T (t - h) (h⁻¹ • (T h x - x)) - T (t - h) y‖ + ‖T (t - h) y - T t y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    simpa using h0.add_const (T t y)
  -- transport back to the slope at `t` from the left
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  have hmap2 : Tendsto (fun u : ℝ => t - u) (𝓝[<] t) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun u : ℝ => t - u) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_const.sub continuous_id).tendsto t
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr (Set.mem_Iio.mp hu)
  refine Tendsto.congr' ?_ (hg.comp hmap2)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht)] with u hu hu0
  have hut : u < t := Set.mem_Iio.mp hu
  have hu0' : (0 : ℝ) < u := hu0
  have hd : (0 : ℝ) < t - u := sub_pos.mpr hut
  have hcomp : T u (T (t - u) x) = T t x := by
    have h3 : u + (t - u) = t := by ring
    have h := T.map_add hu0'.le hd.le
    rw [h3] at h
    rw [h]
    rfl
  have hlin : T u ((t - u)⁻¹ • (T (t - u) x - x))
      = (t - u)⁻¹ • (T u (T (t - u) x) - T u x) := by
    rw [ContinuousLinearMap.map_smul_of_tower]
    congr 1
    simp
  simp only [Function.comp_apply]
  rw [show t - (t - u) = u by ring]
  have hsl : slope (fun v : ℝ => T v x) t u = (u - t)⁻¹ • (T u x - T t x) := rfl
  rw [hlin, hcomp, hsl, show u - t = -(t - u) by ring, inv_neg, neg_smul, ← smul_neg,
    neg_sub]

/-- **The orbit is differentiable at every positive time**, with derivative `T t y`.

This is the classical statement: for `x` in the domain of the generator, `t ↦ T t x` is a genuine
solution of `u' = A u` on `(0, ∞)`.  At `t = 0` only the right derivative exists
(`hasDerivWithinAt_apply`). -/
theorem hasDerivAt_apply {x y : E} (hx : T.HasGeneratorAt x y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => T u x) (T t y) t := by
  have hleft := T.hasDerivWithinAt_apply_Iic hx ht
  have hright := T.hasDerivWithinAt_apply hx ht.le
  refine (hleft.union hright).hasDerivAt ?_
  rw [Set.Iic_union_Ici]
  exact Filter.univ_mem

/-- `hasDerivAt_apply` for an element of `genDomain`, with the generator applied. -/
theorem hasDerivAt_generator (x : T.genDomain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => T u (x : E)) (T t (T.generator x)) t :=
  T.hasDerivAt_apply (T.hasGeneratorAt_generator x) ht

omit [CompleteSpace E] in
/-- **The orbit solves the abstract Cauchy problem**, phrased with the bundled generator
`A = T.generator`: for `x ∈ D(A)`,

`d/dt (T t x) = T t (A x)`   (right derivative, for every `t ≥ 0`),

with initial value `T 0 x = x`. -/
theorem hasDerivWithinAt_generator (x : T.genDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ => T u (x : E)) (T t (T.generator x)) (Ici t) t :=
  T.hasDerivWithinAt_apply (T.hasGeneratorAt_generator x) ht

/-- **The fundamental identity.**  For `x` in the domain of the generator,
`T t x - x = ∫₀ᵗ T s (A x) ds`.

This is the integrated form of the Cauchy problem, and it is what lets one pass to the limit
in a sequence of domain elements — hence what makes the generator a *closed* operator. -/
theorem sub_eq_integral {x y : E} (hx : T.HasGeneratorAt x y) {t : ℝ} (ht : 0 ≤ t) :
    T t x - x = ∫ s in (0 : ℝ)..t, T s y := by
  have hcont : ContinuousOn (fun u : ℝ => T u x) (Icc 0 t) :=
    (T.continuousOn_apply x).mono fun _s hs => hs.1
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) t, HasDerivWithinAt (fun v : ℝ => T v x) (T u y) (Ioi u) u :=
    fun u hu => (T.hasDerivWithinAt_apply hx hu.1.le).mono Set.Ioi_subset_Ici_self
  have hint : IntervalIntegrable (fun s => T s y) volume 0 t :=
    T.intervalIntegrable_apply y le_rfl ht
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint, T.apply_zero]

omit [IsScalarTower ℝ 𝕜 E] in
/-- Perturbing the initial vector perturbs the integrated orbit continuously. -/
lemma tendsto_integral_of_tendsto {ι : Type*} {l : Filter ι} {y : ι → E} {z : E}
    (hy : Tendsto y l (𝓝 z)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, T s (y n)) l (𝓝 (∫ s in (0 : ℝ)..t, T s z)) := by
  obtain ⟨C, hC0, hC⟩ := T.exists_bound_Icc t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖(∫ s in (0 : ℝ)..t, T s (y n)) - (∫ s in (0 : ℝ)..t, T s z)‖
      ≤ (C * ‖y n - z‖) * t := by
    intro n
    rw [← intervalIntegral.integral_sub (T.intervalIntegrable_apply _ le_rfl ht)
      (T.intervalIntegrable_apply _ le_rfl ht)]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖T s (y n) - T s z‖ ≤ C * ‖y n - z‖ := by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      rw [← map_sub]
      exact le_trans ((T s).le_opNorm _)
        (mul_le_mul_of_nonneg_right (hC s ⟨hs.1.le, hs.2⟩) (norm_nonneg _))
    simpa [abs_of_nonneg ht] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have hz : Tendsto (fun n => ‖y n - z‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hy
  simpa using (hz.const_mul C).mul_const t

/-- **The generator is a closed operator.**

If `xₙ → x` with `A xₙ → y`, integrate: `T t xₙ - xₙ = ∫₀ᵗ T s (A xₙ) ds` passes to the limit
because the semigroup is uniformly bounded on `[0, t]`, giving `T t x - x = ∫₀ᵗ T s y ds`.
Averaging that over `t → 0⁺` shows `x ∈ D(A)` with `A x = y`. -/
theorem isClosed_generator : T.generator.IsClosed := by
  refine IsSeqClosed.isClosed ?_
  intro p q hp hq
  -- Each `p n` is a point of the graph.
  have hdom : ∀ n, T.HasGeneratorAt (p n).1 (p n).2 := by
    intro n
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
    rw [← hz1, ← hz2]
    exact T.hasGeneratorAt_generator z
  have hx : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have hy : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  -- The integrated identity survives the limit.
  have hid : ∀ t : ℝ, 0 ≤ t → T t q.1 - q.1 = ∫ s in (0 : ℝ)..t, T s q.2 := by
    intro t ht
    have hL : Tendsto (fun n => T t (p n).1 - (p n).1) atTop (𝓝 (T t q.1 - q.1)) :=
      (((T t).continuous.tendsto q.1).comp hx).sub hx
    have hR := T.tendsto_integral_of_tendsto hy ht
    exact tendsto_nhds_unique (hL.congr fun n => T.sub_eq_integral (hdom n) ht) hR
  -- Averaging the identity identifies the generator at `q.1`.
  have hgen : T.HasGeneratorAt q.1 q.2 := by
    have havg := T.tendsto_average_apply q.2 (le_refl (0 : ℝ))
    rw [T.apply_zero] at havg
    simp only [zero_add] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [← hid h (le_of_lt hh)]
  have hmem : q.1 ∈ T.generator.domain := ⟨q.2, hgen⟩
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨q.1, hmem⟩, ?_⟩
  rw [show T.generator ⟨q.1, hmem⟩ = q.2 from T.generator_eq hgen]
  exact ⟨rfl, rfl⟩

/-! ### A spectral bound from the growth bound -/

/-- **If the generator sends `x` to `lam • x` with `lam` strictly above the exponential growth
rate, then `x = 0`.**

The orbit is then `T s x = exp (lam s) x`, which outgrows the bound `‖T s‖ ≤ exp (M s)` unless
`x` vanishes.  Consequently `lam - A` is injective for large `lam`, which is what identifies
the generator uniquely. -/
theorem eq_zero_of_hasGeneratorAt_smul {M lam : ℝ}
    (hM : ∀ s : ℝ, 0 ≤ s → ‖T s‖ ≤ Real.exp (M * s)) (hlam : M < lam)
    {x : E} (hx : T.HasGeneratorAt x (lam • x)) : x = 0 := by
  set φ : ℝ → E := fun s => Real.exp (-(lam * s)) • T s x with hφ
  have hTsmul : ∀ s : ℝ, T s (lam • x) = lam • T s x := fun s =>
    ContinuousLinearMap.map_smul_of_tower _ _ _
  -- `φ` has zero right derivative, hence is constant.
  have hderiv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ 0 (Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun u : ℝ => Real.exp (-(lam * u)))
        (-(Real.exp (-(lam * s)) * lam)) (Ici s) s := by
      have h0 := (((hasDerivAt_id s).const_mul lam).neg.exp).hasDerivWithinAt (s := Ici s)
      simpa using h0
    have h2 : HasDerivWithinAt (fun u : ℝ => T u x) (T s (lam • x)) (Ici s) s :=
      T.hasDerivWithinAt_apply hx hs.1
    have heq : Real.exp (-(lam * s)) • T s (lam • x)
        + (-(Real.exp (-(lam * s)) * lam)) • T s x = 0 := by
      rw [hTsmul, smul_smul, neg_smul]
      abel
    rw [← heq]
    exact h1.smul h2
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.smul ?_ ((T.continuousOn_apply x).mono fun s hs => hs.1)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hconst := constant_of_has_deriv_right_zero hcont hderiv 1 (by norm_num)
  have h0 : φ 0 = x := by simp [hφ]
  have h1' : φ 1 = Real.exp (-lam) • T 1 x := by simp [hφ]
  rw [h0, h1'] at hconst
  -- so `T 1 x = exp lam • x`
  have hT1 : T 1 x = Real.exp lam • x := by
    have hc := congrArg (fun v : E => Real.exp lam • v) hconst
    simpa [smul_smul, ← Real.exp_add] using hc
  have hn1 : ‖T 1 x‖ ≤ Real.exp M * ‖x‖ := by
    calc ‖T 1 x‖ ≤ ‖T 1‖ * ‖x‖ := (T 1).le_opNorm x
      _ ≤ Real.exp (M * 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hM 1 zero_le_one) (norm_nonneg _)
      _ = Real.exp M * ‖x‖ := by rw [mul_one]
  rw [hT1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn1
  by_contra hne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
  have hlt : Real.exp M < Real.exp lam := Real.exp_lt_exp.mpr hlam
  nlinarith

end C0Semigroup
