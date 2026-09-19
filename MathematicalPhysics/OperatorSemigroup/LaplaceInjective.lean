/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Injectivity of the Laplace transform

A function on `[0, ∞)` which is continuous and dominated by `M exp (w t)` is determined by its
Laplace transform `λ ↦ ∫₀^∞ exp (-λ t) f t dt`, for `λ` ranging over any half-line
`(λ₀, ∞)`.  Nothing of this is in Mathlib as of Lean v4.33 (there is no Laplace transform at
all; `MellinTransform` is about `∫₀^∞ x^{s-1} f x dx` and carries no uniqueness theorem).

## Main results

* `LaplaceTransform.integrableOn_exp_neg_smul` — absolute convergence of the Laplace integral
  past the growth rate.
* `LaplaceTransform.eq_zero_of_integral_exp_neg_mul_eq_zero` — **injectivity, scalar case**.
* `LaplaceTransform.eq_zero_of_integral_exp_neg_smul_eq_zero` — **injectivity, Banach-valued**,
  deduced from the scalar case by testing against the continuous linear functionals.
* `LaplaceTransform.eq_of_integral_exp_neg_smul_eq` — the two-function form: two such
  functions with the same Laplace transform agree on `[0, ∞)`.

## The proof

Substituting `u = exp (-t)` turns `∫₀^∞ exp (-(λ₀' + n) t) f t dt` into `∫₀¹ uⁿ g u du` with
`g u = u^{λ₀' - 1} f (-log u)`, so all the *moments* of `g` vanish; Weierstrass then gives
`∫₀¹ φ g = 0` for every continuous `φ`, and testing against `g` itself gives `g = 0`.

The substitution is never performed here: it is cheaper to keep the variable `t` and note that
the functions `t ↦ (exp (-t))ⁿ` are exactly the monomials read through `u = exp (-t)`.  So the
statement proved by Weierstrass is

`∫₀^∞ φ (exp (-t)) F t dt = 0` for every `φ` continuous on `[0,1]`,  where `F t = exp (-c t) f t`

for one fixed `c` past both `λ₀` and `w`; and the test function used at the end is the
*continuous extension to `[0,1]`* of `u ↦ F (-log u)`, which vanishes at `u = 0` precisely
because `c > w`.  The conclusion is `∫₀^∞ (F t)² dt = 0`, hence `F = 0` by continuity.
-/

open Filter Topology Set MeasureTheory

namespace LaplaceTransform

section Integrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Absolute convergence of the Laplace integral.**  If `‖f t‖ ≤ M exp (w t)` on `[0, ∞)` and
`f` is continuous there, then `t ↦ exp (-λ t) f t` is integrable on `(0, ∞)` for `λ > w`. -/
theorem integrableOn_exp_neg_smul {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {M w lam : ℝ}
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (w * t)) (hlam : w < lam) :
    IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • f t) (Ioi 0) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (by simpa using hbd 0 le_rfl)
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(lam * t)) • f t) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).smul
      (hf.mono fun s hs => Set.mem_Ici.mpr (le_of_lt hs))
  refine Integrable.mono' (g := fun t : ℝ => M * Real.exp (-(lam - w) * t))
    ((exp_neg_integrableOn_Ioi 0 (by linarith : (0 : ℝ) < lam - w)).const_mul M)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(lam * t)) * ‖f t‖
      ≤ Real.exp (-(lam * t)) * (M * Real.exp (w * t)) :=
        mul_le_mul_of_nonneg_left (hbd t ht0) (Real.exp_pos _).le
    _ = M * (Real.exp (-(lam * t)) * Real.exp (w * t)) := by ring
    _ = M * Real.exp (-(lam - w) * t) := by rw [← Real.exp_add]; ring_nf

end Integrability

/-! ### The scalar case -/

/-- **Injectivity of the Laplace transform, real scalars.**

If `f` is continuous on `[0, ∞)`, satisfies `|f t| ≤ M exp (w t)` there, and all its Laplace
transforms `∫₀^∞ exp (-λ t) f t dt`, `λ > λ₀`, vanish, then `f` vanishes on `[0, ∞)`. -/
theorem eq_zero_of_integral_exp_neg_mul_eq_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M w lam₀ : ℝ} (hbd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M * Real.exp (w * t))
    (hzero : ∀ lam : ℝ, lam₀ < lam → ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * f t = 0)
    {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (by simpa using hbd 0 le_rfl)
  have hbd' : ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ M * Real.exp (w * s) := fun s hs => by
    simpa using hbd s hs
  obtain ⟨c, hcl, hcw⟩ : ∃ c : ℝ, lam₀ < c ∧ w < c :=
    ⟨max lam₀ w + 1, by have := le_max_left lam₀ w; linarith,
      by have := le_max_right lam₀ w; linarith⟩
  -- every Laplace integrand past `w` is integrable
  have hint : ∀ mu : ℝ, w < mu →
      IntegrableOn (fun s : ℝ => Real.exp (-(mu * s)) * f s) (Ioi 0) := by
    intro mu hmu
    simpa only [smul_eq_mul] using
      integrableOn_exp_neg_smul (E := ℝ) hf hbd' hmu
  set F : ℝ → ℝ := fun s => Real.exp (-(c * s)) * f s with hFdef
  have hFcont : ContinuousOn F (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul hf
  have hFint : IntegrableOn F (Ioi 0) := hint c hcw
  -- the monomials, read through `u = exp (-s)`
  have hmul : ∀ (i : ℕ) (s : ℝ),
      (Real.exp (-s)) ^ i * F s = Real.exp (-((c + i) * s)) * f s := by
    intro i s
    rw [hFdef, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hterm : ∀ i : ℕ, IntegrableOn (fun s : ℝ => (Real.exp (-s)) ^ i * F s) (Ioi 0) := by
    intro i
    exact (hint (c + i) (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)).congr_fun
      (fun s _ => (hmul i s).symm) measurableSet_Ioi
  have hmoment : ∀ i : ℕ, ∫ s in Ioi (0 : ℝ), (Real.exp (-s)) ^ i * F s = 0 := by
    intro i
    have hci : lam₀ < c + i := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    calc ∫ s in Ioi (0 : ℝ), (Real.exp (-s)) ^ i * F s
        = ∫ s in Ioi (0 : ℝ), Real.exp (-((c + i) * s)) * f s :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ => hmul i s
      _ = 0 := hzero _ hci
  -- hence all polynomial moments vanish
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ s in Ioi (0 : ℝ), p.eval (Real.exp (-s)) * F s = 0 := by
    intro p
    have he : ∀ s : ℝ, p.eval (Real.exp (-s)) * F s
        = ∑ i ∈ Finset.range (p.natDegree + 1),
            p.coeff i * ((Real.exp (-s)) ^ i * F s) := by
      intro s
      rw [p.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc ∫ s in Ioi (0 : ℝ), p.eval (Real.exp (-s)) * F s
        = ∫ s in Ioi (0 : ℝ), ∑ i ∈ Finset.range (p.natDegree + 1),
            p.coeff i * ((Real.exp (-s)) ^ i * F s) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ => he s
      _ = ∑ i ∈ Finset.range (p.natDegree + 1),
            ∫ s in Ioi (0 : ℝ), p.coeff i * ((Real.exp (-s)) ^ i * F s) :=
          integral_finsetSum _ fun i _ => (hterm i).const_mul _
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hmoment i, mul_zero]
  -- the substitution `u = exp (-s)` lands in `[0,1]`
  have hmaps : ∀ s : ℝ, 0 < s → Real.exp (-s) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(Real.exp_pos _).le, by rw [Real.exp_le_one_iff]; linarith⟩
  have hcompcont : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) →
      ContinuousOn (fun s : ℝ => φ (Real.exp (-s))) (Ioi 0) := fun φ hφ =>
    hφ.comp (Real.continuous_exp.comp continuous_neg).continuousOn fun s hs => hmaps s hs
  have hintφ : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) →
      IntegrableOn (fun s : ℝ => φ (Real.exp (-s)) * F s) (Ioi 0) := by
    intro φ hφ
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hφ
    refine hFint.bdd_mul (c := B)
      ((hcompcont φ hφ).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hB _ (hmaps s hs)
  -- Weierstrass: every continuous test function on `[0,1]` kills `F`
  have htest : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) →
      ∫ s in Ioi (0 : ℝ), φ (Real.exp (-s)) * F s = 0 := by
    intro φ hφ
    set I : ℝ := ∫ s in Ioi (0 : ℝ), |F s| with hIdef
    have habsint : IntegrableOn (fun s : ℝ => |F s|) (Ioi 0) := hFint.abs
    have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun s _ => abs_nonneg _
    have key : ∀ ε : ℝ, 0 < ε →
        ‖∫ s in Ioi (0 : ℝ), φ (Real.exp (-s)) * F s‖ ≤ ε * I := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ ε hε
      have hpint : IntegrableOn (fun s : ℝ => p.eval (Real.exp (-s)) * F s) (Ioi 0) :=
        hintφ (fun u => p.eval u) p.continuous_aeval.continuousOn
      have hsub : ∫ s in Ioi (0 : ℝ),
            (φ (Real.exp (-s)) - p.eval (Real.exp (-s))) * F s
          = (∫ s in Ioi (0 : ℝ), φ (Real.exp (-s)) * F s)
            - ∫ s in Ioi (0 : ℝ), p.eval (Real.exp (-s)) * F s := by
        rw [← integral_sub (hintφ φ hφ) hpint]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
      rw [hpoly p, sub_zero] at hsub
      rw [← hsub]
      calc ‖∫ s in Ioi (0 : ℝ), (φ (Real.exp (-s)) - p.eval (Real.exp (-s))) * F s‖
          ≤ ∫ s in Ioi (0 : ℝ), ε * |F s| := by
            refine norm_integral_le_of_norm_le (habsint.const_mul ε) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h := hp _ (hmaps s hs)
            rw [abs_sub_comm] at h
            exact h.le
        _ = ε * I := by rw [integral_const_mul]
    have hJ : ‖∫ s in Ioi (0 : ℝ), φ (Real.exp (-s)) * F s‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := key (ε / (I + 1)) (by positivity)
      have h2 : ε / (I + 1) * I ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    exact norm_le_zero_iff.mp hJ
  -- the test function: the continuous extension of `u ↦ F (-log u)` to `[0,1]`
  set φ : ℝ → ℝ := fun u => if 0 < u then F (-Real.log u) else 0 with hφdef
  have hφ0 : φ 0 = 0 := by simp [hφdef]
  have hφexp : ∀ s : ℝ, φ (Real.exp (-s)) = F s := by
    intro s
    rw [hφdef]
    simp only [if_pos (Real.exp_pos (-s)), Real.log_exp, neg_neg]
  have hφcont : ContinuousOn φ (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · -- at `u = 0`: the bound `|φ u| ≤ M u^{c - w}` and `c > w`
      have hbound : ∀ u' ∈ Icc (0 : ℝ) 1, ‖φ u'‖ ≤ M * u' ^ (c - w) := by
        intro u' hu'
        rcases eq_or_lt_of_le hu'.1 with h0' | h0'
        · rw [← h0']
          simp [hφdef, Real.zero_rpow (by linarith : c - w ≠ 0)]
        · have hl : (0 : ℝ) ≤ -Real.log u' := by
            have := Real.log_nonpos hu'.1 hu'.2; linarith
          rw [Real.norm_eq_abs, hφdef]
          simp only [if_pos h0', hFdef]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(c * -Real.log u')) * |f (-Real.log u')|
              ≤ Real.exp (-(c * -Real.log u')) * (M * Real.exp (w * -Real.log u')) :=
                mul_le_mul_of_nonneg_left (hbd _ hl) (Real.exp_pos _).le
            _ = M * (Real.exp (-(c * -Real.log u')) * Real.exp (w * -Real.log u')) := by ring
            _ = M * Real.exp (Real.log u' * (c - w)) := by
                rw [← Real.exp_add]; congr 2; ring
            _ = M * u' ^ (c - w) := by rw [Real.rpow_def_of_pos h0']
      have hgt : Tendsto (fun u' : ℝ => M * u' ^ (c - w)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have hca : ContinuousAt (fun u' : ℝ => M * u' ^ (c - w)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 (c - w) (Or.inr (by linarith)))
        have h2 := hca.tendsto
        rw [Real.zero_rpow (by linarith : c - w ≠ 0), mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      rw [← h0]
      change Tendsto φ (𝓝[Icc 0 1] (0 : ℝ)) (𝓝 (φ 0))
      rw [hφ0]
      refine squeeze_zero_norm' ?_ hgt
      filter_upwards [self_mem_nhdsWithin] with u' hu' using hbound u' hu'
    · -- at `u > 0`: `φ` is `F ∘ (-log)` near `u`, inside `[0,1]`
      have hnb : Ioi (0 : ℝ) ∈ 𝓝 u := Ioi_mem_nhds h0
      rw [← continuousWithinAt_inter hnb]
      have heq : EqOn φ (fun u' => F (-Real.log u')) (Icc 0 1 ∩ Ioi 0) := by
        intro u' hu'
        change (if 0 < u' then F (-Real.log u') else 0) = F (-Real.log u')
        rw [if_pos (Set.mem_Ioi.mp hu'.2)]
      refine ContinuousWithinAt.congr ?_ heq (heq ⟨hu, h0⟩)
      have hlog : ContinuousWithinAt (fun u' : ℝ => -Real.log u') (Icc 0 1 ∩ Ioi 0) u :=
        ((Real.continuousAt_log (ne_of_gt h0)).neg).continuousWithinAt
      have hF0 : ContinuousWithinAt F (Ici 0) (-Real.log u) := by
        refine hFcont _ (Set.mem_Ici.mpr ?_)
        have := Real.log_nonpos hu.1 hu.2
        linarith
      have hmt : MapsTo (fun u' : ℝ => -Real.log u') (Icc 0 1 ∩ Ioi 0) (Ici 0) := by
        intro u' hu'
        have := Real.log_nonpos hu'.1.1 hu'.1.2
        exact Set.mem_Ici.mpr (by linarith)
      exact ContinuousWithinAt.comp (f := fun u' : ℝ => -Real.log u') hF0 hlog hmt
  -- testing against `F` itself
  have hFF : ∫ s in Ioi (0 : ℝ), F s * F s = 0 := by
    calc ∫ s in Ioi (0 : ℝ), F s * F s
        = ∫ s in Ioi (0 : ℝ), φ (Real.exp (-s)) * F s :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ => by rw [hφexp s]
      _ = 0 := htest φ hφcont
  have hFFint : IntegrableOn (fun s : ℝ => F s * F s) (Ioi 0) :=
    (hintφ φ hφcont).congr_fun (fun s _ => by
      change φ (Real.exp (-s)) * F s = F s * F s
      rw [hφexp s]) measurableSet_Ioi
  have hae : (fun s : ℝ => F s * F s) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s => mul_self_nonneg _) hFFint).mp hFF
  have hnull : volume {s : ℝ | s ∈ Ioi (0 : ℝ) ∧ F s * F s ≠ 0} = 0 := by
    have h := (ae_restrict_iff' (μ := volume) measurableSet_Ioi).mp hae
    rw [ae_iff] at h
    refine measure_mono_null (fun s hs => ?_) h
    exact fun hcon => hs.2 (hcon hs.1)
  -- `F` is continuous and square-integrates to zero, hence vanishes on `(0, ∞)`
  have hzeroF : ∀ s : ℝ, 0 < s → F s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < F s * F s := mul_self_pos.mpr hne
    have hcontAt : ContinuousAt (fun r : ℝ => F r * F r) s := by
      have h1 : ContinuousAt F s := hFcont.continuousAt (Ici_mem_nhds hs)
      exact h1.mul h1
    have hev : ∀ᶠ r in 𝓝 s, 0 < r ∧ 0 < F r * F r :=
      (eventually_gt_nhds hs).and (hcontAt.eventually (eventually_gt_nhds hpos))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hsub : Metric.ball s δ ⊆ {r : ℝ | r ∈ Ioi (0 : ℝ) ∧ F r * F r ≠ 0} := by
      intro r hr
      obtain ⟨h1, h2⟩ := hball (by simpa [Real.dist_eq, abs_sub_comm] using hr)
      exact ⟨h1, ne_of_gt h2⟩
    have hz : volume (Metric.ball s δ) = 0 := measure_mono_null hsub hnull
    rw [Real.volume_ball] at hz
    simp only [ENNReal.ofReal_eq_zero] at hz
    linarith
  have hfzero : ∀ s : ℝ, 0 < s → f s = 0 := by
    intro s hs
    have h := hzeroF s hs
    rw [hFdef] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  rcases eq_or_lt_of_le ht with h | h
  · -- `t = 0`: continuity from the right
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
    have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hfzero s hs).symm
    rw [← h]
    exact tendsto_nhds_unique hlim hlim0
  · exact hfzero t h

/-! ### The Banach-valued case -/

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Injectivity of the Laplace transform, Banach-valued.**

Reduces to the scalar case by testing against the continuous linear functionals, which separate
points by Hahn–Banach. -/
theorem eq_zero_of_integral_exp_neg_smul_eq_zero {f : ℝ → E} (hf : ContinuousOn f (Ici 0))
    {M w lam₀ : ℝ} (hw : w ≤ lam₀) (hbd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (w * t))
    (hzero : ∀ lam : ℝ, lam₀ < lam → ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • f t = 0)
    {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g => ?_
  refine eq_zero_of_integral_exp_neg_mul_eq_zero (f := fun s => g (f s))
    (g.continuous.comp_continuousOn hf) (M := ‖g‖ * M) (w := w) (lam₀ := lam₀) ?_ ?_ ht
  · intro s hs
    calc |g (f s)| ≤ ‖g‖ * ‖f s‖ := by simpa using g.le_opNorm (f s)
      _ ≤ ‖g‖ * (M * Real.exp (w * s)) :=
        mul_le_mul_of_nonneg_left (hbd s hs) (norm_nonneg _)
      _ = ‖g‖ * M * Real.exp (w * s) := by ring
  · intro lam hlam
    have hcw : w < lam := lt_of_le_of_lt hw hlam
    have hg : ∫ s in Ioi (0 : ℝ), g (Real.exp (-(lam * s)) • f s)
        = g (∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) • f s) :=
      ContinuousLinearMap.integral_comp_comm g (integrableOn_exp_neg_smul hf hbd hcw)
    rw [hzero lam hlam, map_zero] at hg
    calc ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) * g (f s)
        = ∫ s in Ioi (0 : ℝ), g (Real.exp (-(lam * s)) • f s) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ => by
            rw [map_smul, smul_eq_mul]
      _ = 0 := hg

/-- **Two functions with the same Laplace transform agree** on `[0, ∞)`. -/
theorem eq_of_integral_exp_neg_smul_eq {f g : ℝ → E} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {M w lam₀ : ℝ} (hw : w ≤ lam₀)
    (hbdf : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (w * t))
    (hbdg : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (w * t))
    (heq : ∀ lam : ℝ, lam₀ < lam → ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • f t
      = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • g t)
    {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  have h : (f - g) t = 0 := by
    refine eq_zero_of_integral_exp_neg_smul_eq_zero (M := 2 * M) (w := w) (lam₀ := lam₀)
      (hf.sub hg) hw (fun s hs => ?_) (fun lam hlam => ?_) ht
    · calc ‖(f - g) s‖ ≤ ‖f s‖ + ‖g s‖ := norm_sub_le _ _
        _ ≤ M * Real.exp (w * s) + M * Real.exp (w * s) :=
          add_le_add (hbdf s hs) (hbdg s hs)
        _ = 2 * M * Real.exp (w * s) := by ring
    · have hcw : w < lam := lt_of_le_of_lt hw hlam
      have hfi := integrableOn_exp_neg_smul hf hbdf hcw
      have hgi := integrableOn_exp_neg_smul hg hbdg hcw
      have hsub : ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) • (f - g) s
          = (∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) • f s)
            - ∫ s in Ioi (0 : ℝ), Real.exp (-(lam * s)) • g s := by
        rw [← integral_sub hfi hgi]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by
          rw [Pi.sub_apply, smul_sub]
      rw [hsub, heq lam hlam, sub_self]
  exact sub_eq_zero.mp (by simpa using h)

end Banach

end LaplaceTransform
