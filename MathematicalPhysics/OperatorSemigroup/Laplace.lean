/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Neumann
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Sequences

/-!
# The Laplace transform of a `C₀`-semigroup, and the generation theorems

For a `C₀`-semigroup `T` with `‖T t‖ ≤ M exp (w t)` and a real `lam > w`, the improper integral

`R(lam) y = ∫₀^∞ exp (-lam t) T t y dt`

converges absolutely and defines a bounded operator with `‖R(lam)‖ ≤ M / (lam - w)`.  It is the
**resolvent** of the generator: `R(lam)` is a two-sided inverse of `lam - A`.  This is the half
of Hille–Yosida that is *easy* — it goes from the semigroup to the resolvent — and it is what
closes the remaining gaps of `OperatorSemigroup.Dissipative`.

Hille–Yosida and Lumer–Phillips are classical (Engel–Nagel, Pazy).  The numbering used below
(Theorems 2.5 and 2.7) is that of Gondolf, Möbus, Rouzé, *Energy preserving evolutions over
Bosonic systems*, Quantum **8**, 1551 (2024),
[arXiv:2307.13801](https://arxiv.org/abs/2307.13801), cited as **[GMR]**, whose Section 2
collects these standard semigroup facts.

## Main definitions

* `C0Semigroup.HasExpBound` — the growth bound `‖T t‖ ≤ M exp (w t)`, bundled.
* `C0Semigroup.laplaceFun` — the integral itself, as a plain function.
* `C0Semigroup.laplace` — the same, packaged as `E →L[𝕜] E`.

## Main results

* `C0Semigroup.HasExpBound.hasGeneratorAt_laplaceFun` — `R(lam) y ∈ D(A)`, with
  `A (R(lam) y) = lam R(lam) y - y`.
* `C0Semigroup.HasExpBound.laplaceFun_apply_sub` — `R(lam) (lam x - A x) = x` for `x ∈ D(A)`.
* `LinearPMap.IsQuasiDissipative.closure` — quasi-dissipativity survives closure.
* `C0Semigroup.ext_of_generator_eq` — **the generator determines the semigroup**, as a genuine
  equality `T = S`.
* `LinearPMap.hille_yosida` — Theorem 2.5.
* `LinearPMap.dense_range_sub_of_surjective_closure` — if `lam - A.closure` is onto then
  `lam - A` has dense range.
* `LinearPMap.lumer_phillips` — Theorem 2.7.

## Implementation notes

The three statements at the end of this file are the ones announced as a blueprint in
`OperatorSemigroup.Dissipative`.  They cannot be proved there: the `←` directions need the
Yosida construction of `OperatorSemigroup.LumerPhillips` and `OperatorSemigroup.Neumann`, which
import `Dissipative`.  So they live here, at the top of the import graph, with their statements
unchanged.
-/

open Filter Topology Set MeasureTheory

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-! ### Averaging a right-continuous function -/

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
/-- **The averages of a right-continuous function converge to its value at `0`.**

This is `C0Semigroup.tendsto_average_apply` with the semigroup structure stripped away: only
continuity on `Ici 0` is used, and that is all the Laplace-transform computation needs. -/
theorem tendsto_average_of_continuousOn {g : ℝ → E} (hg : ContinuousOn g (Ici 0)) :
    Tendsto (fun h : ℝ => h⁻¹ • ∫ s in (0 : ℝ)..h, g s) (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := hg 0 (Set.mem_Ici.mpr le_rfl)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδb⟩ := hcont (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {h} hh hdist => ?_⟩
  have hh0 : 0 < h := hh
  have hhδ : h < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  have hint : IntervalIntegrable g volume 0 h :=
    ContinuousOn.intervalIntegrable <| hg.mono <| by
      rw [Set.uIcc_of_le hh0.le]; exact Set.Icc_subset_Ici_self
  -- Rewrite the error as the average of the increment.
  have key : h⁻¹ • (∫ s in (0 : ℝ)..h, g s) - g 0 = h⁻¹ • ∫ s in (0 : ℝ)..h, (g s - g 0) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ hh0.ne', one_smul]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) h, ‖g s - g 0‖ ≤ ε / 2 := by
    intro s hs
    rw [Set.uIoc_of_le hh0.le] at hs
    have hsd : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2]
    have := hδb (Set.mem_Ici.mpr hs.1.le) hsd
    rw [dist_eq_norm] at this
    exact this.le
  rw [dist_eq_norm, key, norm_smul, Real.norm_eq_abs]
  have hnorm : ‖∫ s in (0 : ℝ)..h, (g s - g 0)‖ ≤ (ε / 2) * |h - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos hh0] at hnorm
  have hmul : |h⁻¹| * ‖∫ s in (0 : ℝ)..h, (g s - g 0)‖ ≤ |h⁻¹| * ((ε / 2) * h) :=
    mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  refine lt_of_le_of_lt hmul ?_
  rw [abs_of_pos (inv_pos.mpr hh0), show h⁻¹ * (ε / 2 * h) = ε / 2 by field_simp]
  linarith

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- **Translating an improper integral over a half-line.**  Proved through indicator functions,
so that only the translation invariance of Lebesgue measure is needed. -/
theorem setIntegral_Ioi_comp_add (g : ℝ → E) (h : ℝ) :
    ∫ t in Ioi (0 : ℝ), g (t + h) = ∫ s in Ioi h, g s := by
  have e : ∀ t : ℝ, (Ioi h).indicator g (t + h)
      = (Ioi (0 : ℝ)).indicator (fun u => g (u + h)) t := by
    intro t
    simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left]
  calc ∫ t in Ioi (0 : ℝ), g (t + h)
      = ∫ t, (Ioi (0 : ℝ)).indicator (fun u => g (u + h)) t :=
        (integral_indicator measurableSet_Ioi).symm
    _ = ∫ t, (Ioi h).indicator g (t + h) := by simp_rw [e]
    _ = ∫ s, (Ioi h).indicator g s := integral_add_right_eq_self _ h
    _ = ∫ s in Ioi h, g s := integral_indicator measurableSet_Ioi

/-! ### The growth bound, bundled -/

/-- `T.HasExpBound M w` records the growth estimate `‖T t‖ ≤ M exp (w t)` for `t ≥ 0`.

Every `C₀`-semigroup has one (`C0Semigroup.exists_hasExpBound`); carrying it as a structure
keeps the statements below from repeating three hypotheses each time. -/
structure HasExpBound (T : C0Semigroup 𝕜 E) (M w : ℝ) : Prop where
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ M
  /-- The estimate itself. -/
  norm_le : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ M * Real.exp (w * t)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- Every `C₀`-semigroup has an exponential bound. -/
theorem exists_hasExpBound (T : C0Semigroup 𝕜 E) : ∃ M w : ℝ, T.HasExpBound M w := by
  obtain ⟨M, w, hM, hMw⟩ := T.exists_exp_bound
  exact ⟨M, w, ⟨by linarith, hMw⟩⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- A quasi-contraction semigroup has the exponential bound with constant `1`. -/
theorem HasExpBound.of_isQuasiContraction {T : C0Semigroup 𝕜 E} {ω : ℝ}
    (hT : T.IsQuasiContraction ω) : T.HasExpBound 1 ω :=
  ⟨zero_le_one, fun t ht => by simpa using hT t ht⟩

variable {T : C0Semigroup 𝕜 E} {M w lam : ℝ}

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- The pointwise estimate driving every convergence statement below:
`‖exp (-lam t) T t y‖ ≤ M ‖y‖ exp (-(lam - w) t)`. -/
theorem HasExpBound.norm_exp_smul_le (hT : T.HasExpBound M w) (y : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-(lam * t)) • T t y‖ ≤ M * ‖y‖ * Real.exp (-(lam - w) * t) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖T t y‖ ≤ M * Real.exp (w * t) * ‖y‖ :=
    le_trans ((T t).le_opNorm y) (mul_le_mul_of_nonneg_right (hT.norm_le t ht) (norm_nonneg _))
  calc Real.exp (-(lam * t)) * ‖T t y‖
      ≤ Real.exp (-(lam * t)) * (M * Real.exp (w * t) * ‖y‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = M * ‖y‖ * (Real.exp (-(lam * t)) * Real.exp (w * t)) := by ring
    _ = M * ‖y‖ * Real.exp (-(lam - w) * t) := by rw [← Real.exp_add]; ring_nf

omit [IsScalarTower ℝ 𝕜 E] in
/-- **Absolute convergence of the Laplace integral** on every half-line of nonnegative times. -/
theorem HasExpBound.integrableOn (hT : T.HasExpBound M w) (hlam : w < lam) (y : E) {a : ℝ}
    (ha : 0 ≤ a) : IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • T t y) (Ioi a) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(lam * t)) • T t y) (Ioi a) := by
    refine ContinuousOn.smul ?_ ((T.continuousOn_apply y).mono fun s hs => ha.trans (le_of_lt hs))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine Integrable.mono' (g := fun t : ℝ => M * ‖y‖ * Real.exp (-(lam - w) * t))
    ((exp_neg_integrableOn_Ioi a (by linarith : (0 : ℝ) < lam - w)).const_mul (M * ‖y‖))
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hT.norm_exp_smul_le y (ha.trans (le_of_lt ht))

/-! ### The Laplace transform -/

/-- The **Laplace transform** of the orbit of `y`:
`R(lam) y = ∫₀^∞ exp (-lam t) T t y dt`.  Junk (zero) when the integral diverges. -/
noncomputable def laplaceFun (T : C0Semigroup 𝕜 E) (lam : ℝ) (y : E) : E :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • T t y

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- **The Laplace transform is bounded by `M ‖y‖ / (lam - w)`.** -/
theorem HasExpBound.norm_laplaceFun_le (hT : T.HasExpBound M w) (hlam : w < lam) (y : E) :
    ‖T.laplaceFun lam y‖ ≤ M / (lam - w) * ‖y‖ := by
  have hpos : (0 : ℝ) < lam - w := by linarith
  have hint : IntegrableOn (fun t : ℝ => M * ‖y‖ * Real.exp (-(lam - w) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hpos).const_mul (M * ‖y‖)
  have hval : ∫ t in Ioi (0 : ℝ), M * ‖y‖ * Real.exp (-(lam - w) * t) = M * ‖y‖ / (lam - w) := by
    rw [integral_const_mul]
    have e : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam - w) * t)
        = ∫ t in Ioi (0 : ℝ), Real.exp (-((lam - w) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [neg_mul]
    rw [e, integral_comp_mul_left_Ioi (fun u => Real.exp (-u)) 0 hpos, mul_zero,
      integral_exp_neg_Ioi, neg_zero, Real.exp_zero, smul_eq_mul, mul_one]
    field_simp
  calc ‖T.laplaceFun lam y‖
      ≤ ∫ t in Ioi (0 : ℝ), M * ‖y‖ * Real.exp (-(lam - w) * t) :=
        norm_integral_le_of_norm_le hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact hT.norm_exp_smul_le y (le_of_lt ht))
    _ = M / (lam - w) * ‖y‖ := by rw [hval]; ring

omit [IsScalarTower ℝ 𝕜 E] in
/-- The Laplace transform is additive. -/
theorem HasExpBound.laplaceFun_add (hT : T.HasExpBound M w) (hlam : w < lam) (y z : E) :
    T.laplaceFun lam (y + z) = T.laplaceFun lam y + T.laplaceFun lam z := by
  simp only [laplaceFun]
  rw [← integral_add (hT.integrableOn hlam y le_rfl) (hT.integrableOn hlam z le_rfl)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have e : T t (y + z) = T t y + T t z := by simp
  rw [e, smul_add]

omit [CompleteSpace E] in
/-- The Laplace transform is `𝕜`-homogeneous. -/
theorem laplaceFun_smul (T : C0Semigroup 𝕜 E) (lam : ℝ) (c : 𝕜) (y : E) :
    T.laplaceFun lam (c • y) = c • T.laplaceFun lam y := by
  simp only [laplaceFun]
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_comm]

/-- The **resolvent built from the Laplace transform**, as a bounded operator on `E`. -/
noncomputable def laplace (hT : T.HasExpBound M w) (hlam : w < lam) : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := T.laplaceFun lam
      map_add' := hT.laplaceFun_add hlam
      map_smul' := fun c y => T.laplaceFun_smul lam c y }
    (M / (lam - w)) (hT.norm_laplaceFun_le hlam)

/-- The bounded operator `R(lam)` acts by the Laplace integral.  Deliberately not a `simp`
lemma: unfolding the bundled operator defeats `map_add` and friends downstream. -/
lemma laplace_apply (hT : T.HasExpBound M w) (hlam : w < lam) (y : E) :
    laplace hT hlam y = T.laplaceFun lam y := rfl

/-- **`‖R(lam)‖ ≤ M / (lam - w)`.** -/
theorem norm_laplace_le (hT : T.HasExpBound M w) (hlam : w < lam) :
    ‖laplace hT hlam‖ ≤ M / (lam - w) :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg hT.nonneg (by linarith)) _


/-! ### `R(lam)` inverts `lam - A`

The computation is the classical one.  Pushing `T h` through the integral and translating the
variable by `h` turns `T h R(lam) y` into `exp (lam h) (R(lam) y - ∫₀ʰ …)`; dividing by `h` and
letting `h → 0⁺` then produces `lam R(lam) y - y`, which says exactly that `R(lam) y` is in the
domain of the generator and is sent to `lam R(lam) y - y`.
-/

omit [IsScalarTower ℝ 𝕜 E] in
/-- Splitting off the initial piece of the Laplace integral. -/
theorem HasExpBound.integral_Ioi_eq_sub (hT : T.HasExpBound M w) (hlam : w < lam) (y : E)
    {h : ℝ} (hh : 0 ≤ h) :
    ∫ t in Ioi h, Real.exp (-(lam * t)) • T t y
      = T.laplaceFun lam y - ∫ t in Ioc (0 : ℝ) h, Real.exp (-(lam * t)) • T t y := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • T t y) (Ioc 0 h) :=
    (hT.integrableOn hlam y le_rfl).mono_set Set.Ioc_subset_Ioi_self
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1
    (hT.integrableOn hlam y hh)
  rw [Set.Ioc_union_Ioi_eq_Ioi hh] at hsplit
  simp only [laplaceFun]
  rw [hsplit]
  abel

/-- **The semigroup acting on the Laplace transform.**  `T h R(lam) y` is `exp (lam h)` times
the Laplace integral truncated below at `h`, which is `R(lam) y` minus its initial piece. -/
theorem HasExpBound.apply_laplaceFun (hT : T.HasExpBound M w) (hlam : w < lam) (y : E)
    {h : ℝ} (hh : 0 ≤ h) :
    T h (T.laplaceFun lam y) = Real.exp (lam * h) •
      (T.laplaceFun lam y - ∫ t in Ioc (0 : ℝ) h, Real.exp (-(lam * t)) • T t y) := by
  have step1 : T h (T.laplaceFun lam y)
      = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • T (t + h) y := by
    simp only [laplaceFun]
    rw [← ContinuousLinearMap.integral_comp_comm (T h) (hT.integrableOn hlam y le_rfl)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [ContinuousLinearMap.map_smul_of_tower, ← T.apply_add hh (le_of_lt ht), add_comm h t]
  have step2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • T (t + h) y
      = ∫ s in Ioi h, Real.exp (-(lam * (s - h))) • T s y := by
    rw [← setIntegral_Ioi_comp_add (fun s : ℝ => Real.exp (-(lam * (s - h))) • T s y) h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right]
  have step3 : ∫ s in Ioi h, Real.exp (-(lam * (s - h))) • T s y
      = Real.exp (lam * h) • ∫ s in Ioi h, Real.exp (-(lam * s)) • T s y := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [show -(lam * (s - h)) = lam * h + -(lam * s) from by ring, Real.exp_add, ← smul_smul]
  rw [step1, step2, step3, hT.integral_Ioi_eq_sub hlam y hh]

/-- **`R(lam) y` lies in the domain of the generator, and `A (R(lam) y) = lam R(lam) y - y`.**

Equivalently `(lam - A) R(lam) y = y`: `R(lam)` is a right inverse of `lam - A`. -/
theorem HasExpBound.hasGeneratorAt_laplaceFun (hT : T.HasExpBound M w) (hlam : w < lam) (y : E) :
    T.HasGeneratorAt (T.laplaceFun lam y) (lam • T.laplaceFun lam y - y) := by
  -- The derivative of `h ↦ exp (lam h)` at `0`.
  have hd : HasDerivAt (fun u : ℝ => Real.exp (lam * u)) lam 0 := by
    have h0 : HasDerivAt (fun u : ℝ => lam * u) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
    simpa using HasDerivAt.exp h0
  have hslopeAll := hasDerivAt_iff_tendsto_slope.mp hd
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun u hu => Set.mem_compl_singleton_iff.mpr (ne_of_gt hu)
  have hslope : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (lam * h) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 lam) := by
    refine (hslopeAll.mono_left hmono).congr fun u => ?_
    rw [slope_def_field]
    simp [div_eq_inv_mul]
  -- The average of the integrand over `[0, h]` tends to its value at `0`, namely `y`.
  have hgcont : ContinuousOn (fun s : ℝ => Real.exp (-(lam * s)) • T s y) (Ici 0) := by
    refine ContinuousOn.smul ?_ (T.continuousOn_apply y)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have havg := tendsto_average_of_continuousOn hgcont
  simp only [mul_zero, neg_zero, Real.exp_zero, one_smul, T.apply_zero] at havg
  -- `exp (lam h) → 1`.
  have hexp : Tendsto (fun h : ℝ => Real.exp (lam * h)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Tendsto (fun h : ℝ => Real.exp (lam * h)) (𝓝 (0 : ℝ)) (𝓝 (Real.exp (lam * 0))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hcomb := (hslope.smul_const (T.laplaceFun lam y)).sub (hexp.smul havg)
  rw [one_smul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  have hap := hT.apply_laplaceFun hlam y hh0.le
  rw [← intervalIntegral.integral_of_le hh0.le] at hap
  rw [hap, smul_sub, smul_smul, smul_smul]
  module

/-- **`R(lam)` is a left inverse of `lam - A`.**

Integrate by parts: `exp (-lam t) T t x` has right derivative `-exp (-lam t) (lam T t x - T t y)`,
so the truncated integral telescopes to `x - exp (-lam b) T b x`, and the second term dies as
`b → ∞` because `lam` is past the growth rate. -/
theorem HasExpBound.laplaceFun_apply_sub (hT : T.HasExpBound M w) (hlam : w < lam)
    {x y : E} (hx : T.HasGeneratorAt x y) : T.laplaceFun lam (lam • x - y) = x := by
  have hexpc : Continuous (fun t : ℝ => Real.exp (-(lam * t))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  -- The telescoping identity on `[0, b]`.
  have key : ∀ b : ℝ, 0 ≤ b →
      (∫ t in (0 : ℝ)..b, Real.exp (-(lam * t)) • T t (lam • x - y))
        = x - Real.exp (-(lam * b)) • T b x := by
    intro b hb
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(lam * t)) • T t x) (Icc 0 b) :=
      hexpc.continuousOn.smul ((T.continuousOn_apply x).mono fun s hs => hs.1)
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivWithinAt
        (fun u : ℝ => Real.exp (-(lam * u)) • T u x)
        (Real.exp (-(lam * t)) • T t y + (-(Real.exp (-(lam * t)) * lam)) • T t x) (Ioi t) t := by
      intro t htb
      have h1 : HasDerivWithinAt (fun u : ℝ => Real.exp (-(lam * u)))
          (-(Real.exp (-(lam * t)) * lam)) (Ioi t) t := by
        have h0 := (((hasDerivAt_id t).const_mul lam).neg.exp).hasDerivWithinAt (s := Ioi t)
        simpa using h0
      exact h1.smul ((T.hasDerivWithinAt_apply hx htb.1.le).mono Set.Ioi_subset_Ici_self)
    have hint : IntervalIntegrable
        (fun t : ℝ => Real.exp (-(lam * t)) • T t y + (-(Real.exp (-(lam * t)) * lam)) • T t x)
        volume 0 b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hb]
      exact (hexpc.continuousOn.smul ((T.continuousOn_apply y).mono fun s hs => hs.1)).add
        (((hexpc.mul continuous_const).neg).continuousOn.smul
          ((T.continuousOn_apply x).mono fun s hs => hs.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb hcont hderiv hint
    have hneg : ∀ t : ℝ, Real.exp (-(lam * t)) • T t (lam • x - y)
        = -(Real.exp (-(lam * t)) • T t y + (-(Real.exp (-(lam * t)) * lam)) • T t x) := by
      intro t
      have e1 : T t (lam • x - y) = T t (lam • x) - T t y := by simp
      rw [e1, ContinuousLinearMap.map_smul_of_tower]
      module
    rw [intervalIntegral.integral_congr (g := fun t => -(Real.exp (-(lam * t)) • T t y
        + (-(Real.exp (-(lam * t)) * lam)) • T t x)) (fun t _ => hneg t),
      intervalIntegral.integral_neg, hftc]
    simp
  -- Let `b → ∞`.
  have hlim1 : Tendsto
      (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.exp (-(lam * t)) • T t (lam • x - y)) atTop
      (𝓝 (T.laplaceFun lam (lam • x - y))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (hT.integrableOn hlam (lam • x - y) le_rfl) tendsto_id
  have hdecay : Tendsto (fun b : ℝ => Real.exp (-(lam * b)) • T b x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun b : ℝ => M * ‖x‖ * Real.exp (-(lam - w) * b)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      exact hT.norm_exp_smul_le x hb
    · have hto : Tendsto (fun b : ℝ => (lam - w) * b) atTop atTop :=
        Tendsto.const_mul_atTop (by linarith) tendsto_id
      have h0 : Tendsto (fun b : ℝ => Real.exp (-((lam - w) * b))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hto
      have h1 := h0.const_mul (M * ‖x‖)
      simp only [mul_zero] at h1
      exact h1.congr fun b => by rw [neg_mul]
  have hlim2 : Tendsto
      (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.exp (-(lam * t)) • T t (lam • x - y)) atTop (𝓝 x) := by
    have hbase : Tendsto (fun b : ℝ => x - Real.exp (-(lam * b)) • T b x) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub hdecay
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact (key b hb).symm
  have := tendsto_nhds_unique hlim1 hlim2
  simpa using this

/-! ### The bundled resolvent -/

/-- `R(lam) y` lies in the domain of the generator. -/
theorem laplace_mem_genDomain (hT : T.HasExpBound M w) (hlam : w < lam) (y : E) :
    laplace hT hlam y ∈ T.genDomain :=
  ⟨_, hT.hasGeneratorAt_laplaceFun hlam y⟩

/-- **`(lam - A) R(lam) = 1`.** -/
theorem generator_laplace (hT : T.HasExpBound M w) (hlam : w < lam) (y : E) :
    T.generator ⟨laplace hT hlam y, laplace_mem_genDomain hT hlam y⟩
      = lam • laplace hT hlam y - y :=
  T.generator_eq (hT.hasGeneratorAt_laplaceFun hlam y)

/-- **`R(lam) (lam - A) = 1` on the domain.** -/
theorem laplace_generator (hT : T.HasExpBound M w) (hlam : w < lam) (x : T.genDomain) :
    laplace hT hlam (lam • (x : E) - T.generator x) = (x : E) :=
  hT.laplaceFun_apply_sub hlam (T.hasGeneratorAt_generator x)

/-! ### The generator determines the semigroup -/

omit [CompleteSpace E] in
/-- The generator, read off its graph.  This is the convenient form for transporting
information along an equality of generators. -/
theorem hasGeneratorAt_iff_mem_graph (T : C0Semigroup 𝕜 E) {x y : E} :
    T.HasGeneratorAt x y ↔ (x, y) ∈ T.generator.graph := by
  constructor
  · intro hxy
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨x, ⟨y, hxy⟩⟩, rfl, T.generator_eq hxy⟩
  · intro hmem
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).mp hmem
    have e1 : (z : E) = x := hz1
    have e2 : T.generator z = y := hz2
    rw [← e1, ← e2]
    exact T.hasGeneratorAt_generator z

omit [CompleteSpace E] in
/-- Semigroups with the same generator have the same right-differentiable orbits. -/
theorem hasGeneratorAt_congr {T S : C0Semigroup 𝕜 E} (h : T.generator = S.generator) {x y : E} :
    T.HasGeneratorAt x y ↔ S.HasGeneratorAt x y := by
  rw [T.hasGeneratorAt_iff_mem_graph, S.hasGeneratorAt_iff_mem_graph, h]

/-- **On the domain of the generator, two semigroups with the same generator agree.**

The interpolation `φ s = S (t - s) (T s x)` has vanishing right derivative on `[0, t)`: moving
`T` forward and moving `S` backward contribute opposite amounts, because `T s x` lies in the
common domain and both generators send it to `T s (A x)`.  A function with vanishing right
derivative is constant, so `φ t = φ 0`, which is `T t x = S t x`. -/
theorem apply_eq_of_generator_eq {T S : C0Semigroup 𝕜 E} (h : T.generator = S.generator)
    {x y : E} (hx : T.HasGeneratorAt x y) {t : ℝ} (ht : 0 ≤ t) : T t x = S t x := by
  obtain ⟨C, hC0, hC⟩ := S.exists_bound_Icc t
  -- Continuity of the interpolation, by splitting the increment in two.
  have hcont : ContinuousOn (fun s : ℝ => S (t - s) (T s x)) (Icc 0 t) := by
    intro s₀ hs₀
    have hTx : ContinuousWithinAt (fun s : ℝ => T s x) (Icc 0 t) s₀ :=
      ((T.continuousOn_apply x).mono fun u hu => hu.1) s₀ hs₀
    have hmaps : Set.MapsTo (fun s : ℝ => t - s) (Icc 0 t) (Ici 0) := fun u hu => by
      simp only [Set.mem_Ici, sub_nonneg]; exact hu.2
    have hSw : ContinuousWithinAt (fun s : ℝ => S (t - s) (T s₀ x)) (Icc 0 t) s₀ :=
      ((S.continuousOn_apply (T s₀ x)).comp (continuous_const.sub continuous_id).continuousOn
        hmaps) s₀ hs₀
    have hlim : Tendsto (fun s : ℝ => S (t - s) (T s x)) (𝓝[Icc 0 t] s₀)
        (𝓝 (S (t - s₀) (T s₀ x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun s : ℝ => C * ‖T s x - T s₀ x‖
        + ‖S (t - s) (T s₀ x) - S (t - s₀) (T s₀ x)‖)
        (Eventually.of_forall fun s => norm_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hmem : t - s ∈ Icc (0 : ℝ) t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have e1 : S (t - s) (T s x - T s₀ x) = S (t - s) (T s x) - S (t - s) (T s₀ x) := by simp
        have e : S (t - s) (T s x) - S (t - s₀) (T s₀ x)
            = S (t - s) (T s x - T s₀ x) + (S (t - s) (T s₀ x) - S (t - s₀) (T s₀ x)) := by
          rw [e1]; abel
        rw [e]
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        exact le_trans ((S (t - s)).le_opNorm _)
          (mul_le_mul_of_nonneg_right (hC (t - s) hmem) (norm_nonneg _))
      · have g1 : Tendsto (fun s : ℝ => ‖T s x - T s₀ x‖) (𝓝[Icc 0 t] s₀) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hTx
        have g2 : Tendsto (fun s : ℝ => ‖S (t - s) (T s₀ x) - S (t - s₀) (T s₀ x)‖)
            (𝓝[Icc 0 t] s₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hSw
        simpa using (g1.const_mul C).add g2
    exact hlim
  -- The right derivative vanishes.
  have hderiv : ∀ s ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun u : ℝ => S (t - u) (T u x)) 0 (Ici s) s := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs.1
    have hst : s < t := hs.2
    -- Both slopes converge to `T s y`.
    have hslope1 : Tendsto (fun u : ℝ => (u - s)⁻¹ • (T u x - T s x)) (𝓝[>] s) (𝓝 (T s y)) := by
      have hderivT := T.hasDerivWithinAt_apply hx hs0
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hderivT
      exact hderivT.congr fun u => slope_def_module _ _ _
    have hgenS : S.HasGeneratorAt (T s x) (T s y) :=
      (hasGeneratorAt_congr h).mp (HasGeneratorAt.apply T hx hs0)
    have hsub : Tendsto (fun u : ℝ => u - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 (s - s)) :=
          (continuous_sub_right s).tendsto s
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.mpr (Set.mem_Ioi.mp hu)
    have hslope2 : Tendsto (fun u : ℝ => (u - s)⁻¹ • (S (u - s) (T s x) - T s x)) (𝓝[>] s)
        (𝓝 (T s y)) := hgenS.comp hsub
    have hv : Tendsto (fun u : ℝ => (u - s)⁻¹ • (T u x - T s x)
        - (u - s)⁻¹ • (S (u - s) (T s x) - T s x)) (𝓝[>] s) (𝓝 0) := by
      simpa using hslope1.sub hslope2
    -- Squeeze the interpolated slope against it.
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
    have hzero : Tendsto (fun u : ℝ => S (t - u) ((u - s)⁻¹ • (T u x - T s x)
        - (u - s)⁻¹ • (S (u - s) (T s x) - T s x))) (𝓝[>] s) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun u : ℝ => C * ‖(u - s)⁻¹ • (T u x - T s x)
        - (u - s)⁻¹ • (S (u - s) (T s x) - T s x)‖)
        (Eventually.of_forall fun u => norm_nonneg _) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hst] with u hu
        have hmem : t - u ∈ Icc (0 : ℝ) t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        exact le_trans ((S (t - u)).le_opNorm _)
          (mul_le_mul_of_nonneg_right (hC (t - u) hmem) (norm_nonneg _))
      · simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hv).const_mul C
    refine hzero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hst] with u hu
    have hus : (0 : ℝ) ≤ u - s := by linarith [hu.1]
    have htu : (0 : ℝ) ≤ t - u := by linarith [hu.2]
    have hsplit : S (t - s) (T s x) = S (t - u) (S (u - s) (T s x)) := by
      rw [← S.apply_add htu hus, show t - u + (u - s) = t - s from by ring]
    rw [slope_def_module]
    have e1 : S (t - u) ((u - s)⁻¹ • (T u x - T s x)
        - (u - s)⁻¹ • (S (u - s) (T s x) - T s x))
        = (u - s)⁻¹ • (S (t - u) (T u x) - S (t - u) (T s x))
          - (u - s)⁻¹ • (S (t - u) (S (u - s) (T s x)) - S (t - u) (T s x)) := by
      have d1 : S (t - u) ((u - s)⁻¹ • (T u x - T s x))
          = (u - s)⁻¹ • (S (t - u) (T u x) - S (t - u) (T s x)) := by
        rw [ContinuousLinearMap.map_smul_of_tower]
        congr 1
        simp
      have d2 : S (t - u) ((u - s)⁻¹ • (S (u - s) (T s x) - T s x))
          = (u - s)⁻¹ • (S (t - u) (S (u - s) (T s x)) - S (t - u) (T s x)) := by
        rw [ContinuousLinearMap.map_smul_of_tower]
        congr 1
        simp
      have d3 : S (t - u) ((u - s)⁻¹ • (T u x - T s x)
          - (u - s)⁻¹ • (S (u - s) (T s x) - T s x))
          = S (t - u) ((u - s)⁻¹ • (T u x - T s x))
            - S (t - u) ((u - s)⁻¹ • (S (u - s) (T s x) - T s x)) := by simp
      rw [d3, d1, d2]
    rw [e1, hsplit]
    module
  have hconst := constant_of_has_deriv_right_zero hcont hderiv t (Set.right_mem_Icc.mpr ht)
  simpa using hconst

/-- Two semigroups with the same generator agree at every non-negative time. -/
theorem apply_eq_apply_of_generator_eq {T S : C0Semigroup 𝕜 E} (h : T.generator = S.generator)
    {t : ℝ} (ht : 0 ≤ t) : T t = S t := by
  have heq : Set.EqOn (T t) (S t) (T.genDomain : Set E) := by
    intro v hv
    obtain ⟨z, hz⟩ := hv
    exact apply_eq_of_generator_eq h hz ht
  exact ContinuousLinearMap.ext fun v =>
    congrFun (Continuous.ext_on T.dense_genDomain (T t).continuous (S t).continuous heq) v

/-- **The generator determines the semigroup** (Engel–Nagel Thm. II.1.4, Pazy Thm. 1.2.6).

This is a genuine equality of semigroups, not merely agreement at non-negative times: the
normalising field `C0Semigroup.map_neg'` fixes the values at negative times, so
`C0Semigroup.ext` upgrades `apply_eq_apply_of_generator_eq` to `T = S`. -/
theorem ext_of_generator_eq {T S : C0Semigroup 𝕜 E} (h : T.generator = S.generator) : T = S :=
  C0Semigroup.ext fun _ ht => apply_eq_apply_of_generator_eq h ht

/-- The generator map is injective. -/
theorem generator_injective : Function.Injective (generator : C0Semigroup 𝕜 E → E →ₗ.[𝕜] E) :=
  fun _ _ h => ext_of_generator_eq h

/-- **The semigroup commutes with its resolvent**: `T t R(lam) = R(lam) T t`.

Immediate from the Laplace-transform description of `R(lam)`: pushing `T t` inside the
integral turns `T t T s` into `T s T t`. -/
theorem apply_laplace {T : C0Semigroup 𝕜 E} {M w lam : ℝ} (hT : T.HasExpBound M w)
    (hlam : w < lam) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    T t (laplace hT hlam y) = laplace hT hlam (T t y) := by
  rw [laplace_apply, laplace_apply]
  simp only [laplaceFun]
  rw [← ContinuousLinearMap.integral_comp_comm (T t) (hT.integrableOn hlam y le_rfl)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  rw [ContinuousLinearMap.map_smul_of_tower, ← T.apply_add ht hs0, ← T.apply_add hs0 ht,
    add_comm t s]

end C0Semigroup

/-! ### Quasi-dissipativity passes to the closure -/

namespace LinearPMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- **Quasi-dissipativity survives passing to the closure.**

The defining inequality `lam ‖x‖ ≤ ‖(lam + ω) x - A x‖` is a closed condition on the graph, so
it holds for every limit of graph points — which is exactly what the closure consists of. -/
theorem IsQuasiDissipative.closure {A : E →ₗ.[𝕜] E} {ω : ℝ} (hA : A.IsQuasiDissipative ω) :
    A.closure.IsQuasiDissipative ω := by
  by_cases hcl : A.IsClosable
  swap
  · rw [LinearPMap.closure_def' hcl]; exact hA
  intro lam hlam u
  have h1 : ((u : E), A.closure u) ∈ A.closure.graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨u, rfl, rfl⟩
  rw [← hcl.graph_closure_eq_closure_graph] at h1
  have hmem : ((u : E), A.closure u) ∈ _root_.closure (A.graph : Set (E × E)) := h1
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hfst : Tendsto (fun n => (p n).1) atTop (𝓝 (u : E)) := (continuous_fst.tendsto _).comp hlim
  have hsnd : Tendsto (fun n => (p n).2) atTop (𝓝 (A.closure u)) :=
    (continuous_snd.tendsto _).comp hlim
  have hstep : ∀ n, lam * ‖(p n).1‖ ≤ ‖(lam + ω) • (p n).1 - (p n).2‖ := by
    intro n
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
    have e1 : (z : E) = (p n).1 := hz1
    have e2 : A z = (p n).2 := hz2
    rw [← e1, ← e2]
    exact hA lam hlam z
  refine le_of_tendsto_of_tendsto' (hfst.norm.const_mul lam) ?_ hstep
  exact ((hfst.const_smul (lam + ω)).sub hsnd).norm

/-! ### Hille–Yosida and Lumer–Phillips -/

/-- **Theorem 2.5 (Hille–Yosida).**  `A` generates an `ω`-quasi contraction semigroup
exactly when it is closed, densely defined, and for every `lam > ω` the operator `lam - A`
is a bijection from the domain onto `E` whose inverse has norm at most `(lam - ω)⁻¹`.

This is the `M = 1` (quasi-contractive) form of the theorem: the semigroup it produces satisfies
`‖T t‖ ≤ exp (ω * t)`, and correspondingly only the first power of the resolvent is controlled.
The general Feller–Miyadera–Phillips statement, which allows `‖T t‖ ≤ M * exp (ω * t)` with
`M > 1` at the price of bounding every power `‖(lam - A)⁻¹ ^ n‖ ≤ M * (lam - ω) ^ (-n)`, is not
formalised here; `HasExpBound` in this file records the `M = 1` bound that is used throughout. -/
theorem hille_yosida {A : E →ₗ.[𝕜] E} {ω : ℝ} :
    (∃ T : C0Semigroup 𝕜 E, T.IsQuasiContraction ω ∧ T.generator = A) ↔
      A.IsClosed ∧ Dense (A.domain : Set E) ∧
        ∀ lam : ℝ, ω < lam →
          (∀ y : E, ∃! x : A.domain, lam • (x : E) - A x = y) ∧
          (∀ x : A.domain, (lam - ω) * ‖(x : E)‖ ≤ ‖lam • (x : E) - A x‖) := by
  constructor
  · -- From the semigroup: the Laplace transform is the inverse of `lam - A`.
    rintro ⟨T, hqc, rfl⟩
    have hT : T.HasExpBound 1 ω := C0Semigroup.HasExpBound.of_isQuasiContraction hqc
    refine ⟨T.isClosed_generator, T.dense_genDomain, fun lam hlam => ⟨fun y => ?_, fun x => ?_⟩⟩
    · have hmem : C0Semigroup.laplace hT hlam y ∈ T.generator.domain :=
        C0Semigroup.laplace_mem_genDomain hT hlam y
      have hg : T.generator ⟨C0Semigroup.laplace hT hlam y, hmem⟩
          = lam • C0Semigroup.laplace hT hlam y - y :=
        T.generator_eq (hT.hasGeneratorAt_laplaceFun hlam y)
      refine ⟨⟨C0Semigroup.laplace hT hlam y, hmem⟩, ?_, fun v hv => ?_⟩
      · change lam • C0Semigroup.laplace hT hlam y
          - T.generator ⟨C0Semigroup.laplace hT hlam y, hmem⟩ = y
        rw [hg]
        abel
      · refine Subtype.ext ?_
        have hinv : C0Semigroup.laplace hT hlam (lam • (v : E) - T.generator v) = (v : E) :=
          C0Semigroup.laplace_generator hT hlam v
        rw [hv] at hinv
        exact hinv.symm
    · have hpos : (0 : ℝ) < lam - ω := by linarith
      have hinv : T.laplaceFun lam (lam • (x : E) - T.generator x) = (x : E) :=
        C0Semigroup.laplace_generator hT hlam x
      have hb := hT.norm_laplaceFun_le hlam (lam • (x : E) - T.generator x)
      rw [hinv, one_div, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm] at hb
      exact hb
  · -- From the resolvent: Lumer–Phillips applies, with the range condition at `lam = 1`.
    rintro ⟨hcl, hdom, hres⟩
    have hA : A.IsQuasiDissipative ω := by
      intro l hl x
      have hb := (hres (l + ω) (by linarith)).2 x
      rwa [add_sub_cancel_right] at hb
    have hr : Dense (A.quasiRange ω 1) := by
      have huniv : A.quasiRange ω 1 = Set.univ := by
        refine Set.eq_univ_of_forall fun z => ?_
        obtain ⟨u, hu, -⟩ := (hres (1 + ω) (by linarith)).1 z
        exact ⟨u, hu⟩
      rw [huniv]
      exact dense_univ
    exact LinearPMap.exists_c0Semigroup_of_dense_quasiRange hA hcl hdom one_pos hr

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- **If `lam - A.closure` is onto, then `lam - A` has dense range.**

The range of `lam - A` accumulates on every value of `lam - A.closure`: a point of the graph of
the closure is a limit of points of the graph of `A`, and `(x, y) ↦ lam • x - y` is
continuous.  The forward direction of `lumer_phillips` below is this argument at the single
value `lam = 1 + ω`; the approximation theorems need it at an arbitrary `lam`. -/
theorem dense_range_sub_of_surjective_closure {A : E →ₗ.[𝕜] E} (hcl : A.IsClosable) {lam : ℝ}
    (hsurj : ∀ y : E, ∃ u : A.closure.domain, lam • (u : E) - A.closure u = y) :
    Dense (Set.range fun x : A.domain => lam • (x : E) - A x) := by
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun z => ?_)
  obtain ⟨v, hv⟩ := hsurj z
  have h1 : ((v : E), A.closure v) ∈ A.graph.topologicalClosure := by
    rw [hcl.graph_closure_eq_closure_graph]
    exact A.closure.mem_graph v
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp h1
  have hfst : Tendsto (fun n => (p n).1) atTop (𝓝 (v : E)) := (continuous_fst.tendsto _).comp hlim
  have hsnd : Tendsto (fun n => (p n).2) atTop (𝓝 (A.closure v)) :=
    (continuous_snd.tendsto _).comp hlim
  have hmem : ∀ n, lam • (p n).1 - (p n).2
      ∈ Set.range fun x : A.domain => lam • (x : E) - A x := by
    intro n
    obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
    refine ⟨u, ?_⟩
    change lam • (u : E) - A u = lam • (p n).1 - (p n).2
    rw [hu1, hu2]
  have htend : Tendsto (fun n => lam • (p n).1 - (p n).2) atTop
      (𝓝 (lam • (v : E) - A.closure v)) := (hfst.const_smul lam).sub hsnd
  rw [← hv]
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- **Theorem 2.7 (Lumer–Phillips).**  For a densely defined, `ω`-quasi dissipative `A`, the
*closure* of `A` generates an `ω`-quasi contraction semigroup exactly when `lam - (A - ω)`
has dense range for some `lam > 0`.

Note the two differences from the textbook contraction version, both of which matter for the
bosonic application: the conclusion is about the closure `A.closure` rather than `A` itself
(generators are always closed, and the GKSL generators are only defined on a core), and only
*density* of the range is required, not surjectivity. -/
theorem lumer_phillips {A : E →ₗ.[𝕜] E} {ω : ℝ}
    (hdense : Dense (A.domain : Set E)) (hA : A.IsQuasiDissipative ω) :
    (∃ T : C0Semigroup 𝕜 E, T.IsQuasiContraction ω ∧ T.generator = A.closure) ↔
      ∃ lam : ℝ, 0 < lam ∧ Dense (A.quasiRange ω lam) := by
  have hcl : A.IsClosable := LinearPMap.IsQuasiDissipative.isClosable hdense hA
  have hle : A ≤ A.closure := A.le_closure
  constructor
  · -- `(1 + ω) - A.closure` is onto, and its range is approximated by the range of `(1 + ω) - A`.
    rintro ⟨T, hqc, hgen⟩
    obtain ⟨-, -, hres⟩ := LinearPMap.hille_yosida.mp ⟨T, hqc, hgen⟩
    refine ⟨1, one_pos, dense_range_sub_of_surjective_closure hcl fun z => ?_⟩
    obtain ⟨v, hv, -⟩ := (hres (1 + ω) (by linarith)).1 z
    exact ⟨v, hv⟩
  · -- The closure inherits every hypothesis of the `m`-dissipative generation theorem.
    rintro ⟨lam, hlam, hr⟩
    have hdomsub : (A.domain : Set E) ⊆ (A.closure.domain : Set E) := hle.1
    have hsub : A.quasiRange ω lam ⊆ A.closure.quasiRange ω lam := by
      rintro z ⟨u, hu⟩
      refine ⟨⟨(u : E), hle.1 u.2⟩, ?_⟩
      change (lam + ω) • (u : E) - A.closure ⟨(u : E), hle.1 u.2⟩ = z
      rw [← hle.2 (x := u) (y := ⟨(u : E), hle.1 u.2⟩) rfl]
      exact hu
    exact LinearPMap.exists_c0Semigroup_of_dense_quasiRange
      (LinearPMap.IsQuasiDissipative.closure hA)
      hcl.closure_isClosed (hdense.mono hdomsub) hlam (hr.mono hsub)

end LinearPMap
