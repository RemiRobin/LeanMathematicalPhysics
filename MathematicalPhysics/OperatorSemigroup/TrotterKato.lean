/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Laplace

/-!
# The Trotter–Kato approximation theorem

Let `Tₙ` and `S` be `ω`-quasi-contraction `C₀`-semigroups on a Banach space, with generators
`Aₙ` and `A`.  If for **one** `lam > ω` the resolvents `R(lam, Aₙ) = (lam - Aₙ)⁻¹` converge
strongly to `R(lam, A)`, then `Tₙ t x → S t x` for every `x`, uniformly for `t` in every
compact interval `[0, t₀]`.  This is the direction `(a) ⟹ (c)` of Engel–Nagel Thm. III.4.8
(Pazy Thm. 3.4.2), and is what an `ε → 0` limit of approximating generators consumes.

## The resolvent packaging

The resolvent is taken to be the **Laplace transform** `R(lam) y = ∫₀^∞ exp (-lam s) T s y ds`
of `OperatorSemigroup.Laplace`, bundled here as `C0Semigroup.qcResolvent`.  This choice makes
three of the four facts the proof needs free: the bound `‖R(lam)‖ ≤ (lam - ω)⁻¹`, the identity
`A R(lam) = lam R(lam) - 1`, and — decisively — the commutation `T t R(lam) = R(lam) T t`,
which is what closes the variation-of-constants computation.  The generator-side resolvent
`LinearPMap.IsMQuasiDissipative.res` would first require manufacturing an
`IsMQuasiDissipative` witness for each `Aₙ`, and has none of the three.  The two packagings
agree: `C0Semigroup.qcResolvent_apply_eq` says `R(lam) y` is *the* `x ∈ D(A)` with
`lam x - A x = y`, which is the form the hypothesis takes in `LinearPMap.hille_yosida`.

## Main results

* `C0Semigroup.hasDerivWithinAt_interp` and
  `C0Semigroup.qcResolvent_apply_sub_apply_qcResolvent` — the variation-of-constants identity
  `Rₙ (S t y) - T t (Rₙ y) = ∫₀ᵗ T (t - s) ((R - Rₙ) (S s (lam y - A y))) ds`.
* `C0Semigroup.exists_forall_norm_apply_sub_lt` — the theorem, uniformly on `[0, t₀]`.
* `C0Semigroup.tendsto_apply_of_tendsto_qcResolvent` — the pointwise form.
* `C0Semigroup.exists_forall_norm_apply_sub_lt_of_tendsto_resolvent` and
  `C0Semigroup.tendsto_apply_of_tendsto_resolvent` — the same, with the resolvents supplied
  as abstract solution operators for `lam x - Aₙ x = y`.

## Auxiliary results of independent interest

* `C0Semigroup.continuousOn_apply_comp` — `s ↦ T (a s) (g s)` is continuous.
* `ContinuousLinearMap.exists_forall_norm_sub_lt_of_isCompact` — strong convergence of a
  uniformly bounded sequence of operators is uniform on compact sets.  This is the one
  genuinely analytic step of the proof.
* `C0Semigroup.apply_laplace` — a semigroup commutes with its own Laplace resolvent.
-/

open Filter Topology Set MeasureTheory

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-! ### Two auxiliary continuity and convergence lemmas -/

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- Joint continuity of `s ↦ T (a s) (g s)` on a set where the time stays in a compact
interval of nonnegative times.  Only the *separate* continuity statements
`C0Semigroup.continuousOn_apply` and `hg` go in; the uniform bound on `‖T r‖` for
`r ∈ [0, b]` (`C0Semigroup.exists_bound_Icc`) glues them. -/
theorem continuousOn_apply_comp (T : C0Semigroup 𝕜 E) {K : Set ℝ} {a : ℝ → ℝ} {g : ℝ → E}
    {b : ℝ} (ha : ContinuousOn a K) (hab : ∀ s ∈ K, a s ∈ Icc (0 : ℝ) b)
    (hg : ContinuousOn g K) : ContinuousOn (fun s : ℝ => T (a s) (g s)) K := by
  obtain ⟨C, hC0, hC⟩ := T.exists_bound_Icc b
  intro s₀ hs₀
  have h1 : ContinuousWithinAt (fun s : ℝ => T (a s) (g s₀)) K s₀ :=
    ((T.continuousOn_apply (g s₀)).comp ha fun s hs => (hab s hs).1) s₀ hs₀
  have hlim : Tendsto (fun s : ℝ => T (a s) (g s)) (𝓝[K] s₀) (𝓝 (T (a s₀) (g s₀))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun s : ℝ => C * ‖g s - g s₀‖
      + ‖T (a s) (g s₀) - T (a s₀) (g s₀)‖) (Eventually.of_forall fun s => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have e1 : T (a s) (g s - g s₀) = T (a s) (g s) - T (a s) (g s₀) := by simp
      have e : T (a s) (g s) - T (a s₀) (g s₀)
          = T (a s) (g s - g s₀) + (T (a s) (g s₀) - T (a s₀) (g s₀)) := by rw [e1]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact ((T (a s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC (a s) (hab s hs)) (norm_nonneg _))
    · have g1 : Tendsto (fun s : ℝ => ‖g s - g s₀‖) (𝓝[K] s₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hg s₀ hs₀)
      have g2 : Tendsto (fun s : ℝ => ‖T (a s) (g s₀) - T (a s₀) (g s₀)‖) (𝓝[K] s₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp h1
      simpa using (g1.const_mul C).add g2
  exact hlim

end C0Semigroup

/-- **Strong convergence of a uniformly bounded sequence of operators is uniform on compact
sets.**  This is the one genuinely analytic ingredient of Trotter–Kato: the resolvents
`R(lam, Aₙ)` are uniformly bounded by `(lam - ω)⁻¹`, so their strong convergence upgrades to
uniform convergence on the compact orbit `{S s y : s ∈ [0, t₀]}`. -/
theorem ContinuousLinearMap.exists_forall_norm_sub_lt_of_isCompact
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : ℕ → E →L[𝕜] E} {G : E →L[𝕜] E} {C : ℝ} (hC : ∀ n, ‖F n - G‖ ≤ C)
    (hptwise : ∀ y : E, Tendsto (fun n => F n y) atTop (𝓝 (G y)))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ K, ‖F n y - G y‖ < ε := by
  have hC0 : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hCpos : (0 : ℝ) < C + 1 := by linarith
  obtain ⟨u, hufin, hsub⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (ε / (2 * (C + 1))) (by positivity)
  have hev : ∀ᶠ n in atTop, ∀ y ∈ u, ‖F n y - G y‖ < ε / 2 := by
    rw [hufin.eventually_all]
    intro y _
    have h0 : Tendsto (fun n => ‖F n y - G y‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hptwise y)
    exact h0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn y hy => ?_⟩
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp (hsub hy)
  have hd : ‖y - w‖ < ε / (2 * (C + 1)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hyw; exact hyw
  have e1 : F n y - G y = (F n - G) (y - w) + (F n w - G w) := by
    have e2 : (F n - G) (y - w) = F n y - F n w - (G y - G w) := by simp
    rw [e2]; abel
  have hb1 : ‖(F n - G) (y - w)‖ ≤ C * ‖y - w‖ :=
    ((F n - G).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hb2 : C * ‖y - w‖ < ε / 2 := by
    have h1 : C * ‖y - w‖ ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hd.le hC0
    have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      have hrw : C * (ε / (2 * (C + 1))) = C * ε / (2 * (C + 1)) := by ring
      rw [hrw, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  have hb3 : ‖F n w - G w‖ < ε / 2 := hN n hn w hw
  calc ‖F n y - G y‖ = ‖(F n - G) (y - w) + (F n w - G w)‖ := by rw [e1]
    _ ≤ ‖(F n - G) (y - w)‖ + ‖F n w - G w‖ := norm_add_le _ _
    _ < ε := by linarith

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-! ### The resolvent, packaged as a Laplace transform -/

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

section Resolvent

variable {T S : C0Semigroup 𝕜 E} {ω lam : ℝ}

/-- **The resolvent `R(lam) = (lam - A)⁻¹` of an `ω`-quasi-contraction semigroup**, defined as
the Laplace transform `y ↦ ∫₀^∞ exp (-lam s) T s y ds`.

Why this packaging rather than `LinearPMap.IsMQuasiDissipative.res` (the generator-side
resolvent of `OperatorSemigroup/Resolvent.lean`)?  Three of the four facts Trotter–Kato needs
are free here and would have to be re-proved there:

* boundedness and `‖R(lam)‖ ≤ (lam - ω)⁻¹` (`C0Semigroup.norm_laplace_le`);
* `R(lam) y ∈ D(A)` with `A R(lam) y = lam R(lam) y - y` (`C0Semigroup.generator_laplace`);
* `T t R(lam) = R(lam) T t` (`C0Semigroup.apply_laplace`), which is the identity that makes
  the variation-of-constants computation close.

`res` would additionally require producing an `IsMQuasiDissipative` witness for each generator
first.  By `C0Semigroup.laplace_generator` the two agree: `R(lam) y` *is* the unique
`x ∈ D(A)` with `lam x - A x = y` (`C0Semigroup.qcResolvent_eq`). -/
noncomputable def qcResolvent (hT : T.IsQuasiContraction ω) (hlam : ω < lam) : E →L[𝕜] E :=
  laplace (HasExpBound.of_isQuasiContraction hT) hlam

variable (hT : T.IsQuasiContraction ω) (hlam : ω < lam)

/-- `‖R(lam)‖ ≤ (lam - ω)⁻¹`. -/
theorem norm_qcResolvent_le : ‖qcResolvent hT hlam‖ ≤ (lam - ω)⁻¹ := by
  have h := norm_laplace_le (HasExpBound.of_isQuasiContraction hT) hlam
  rwa [one_div] at h

theorem norm_qcResolvent_apply_le (y : E) : ‖qcResolvent hT hlam y‖ ≤ (lam - ω)⁻¹ * ‖y‖ :=
  ((qcResolvent hT hlam).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (norm_qcResolvent_le hT hlam) (norm_nonneg _))

/-- **`(lam - A) R(lam) = 1`**, in the form "`R(lam) y` lies in `D(A)` and `A R(lam) y =
lam R(lam) y - y`". -/
theorem hasGeneratorAt_qcResolvent (y : E) :
    T.HasGeneratorAt (qcResolvent hT hlam y) (lam • qcResolvent hT hlam y - y) :=
  (HasExpBound.of_isQuasiContraction hT).hasGeneratorAt_laplaceFun hlam y

/-- **`R(lam) (lam - A) = 1` on `D(A)`.** -/
theorem qcResolvent_apply_sub {x z : E} (hx : T.HasGeneratorAt x z) :
    qcResolvent hT hlam (lam • x - z) = x :=
  (HasExpBound.of_isQuasiContraction hT).laplaceFun_apply_sub hlam hx

/-- `R(lam) y` is *the* solution of `lam x - A x = y`: the Laplace-transform packaging agrees
with the "unique preimage under `lam - A`" packaging of `LinearPMap.hille_yosida`. -/
theorem qcResolvent_eq {x z y : E} (hx : T.HasGeneratorAt x z) (h : lam • x - z = y) :
    qcResolvent hT hlam y = x := by
  rw [← h]; exact qcResolvent_apply_sub hT hlam hx

/-- `R(lam)` is determined by the equation it solves: if `x ∈ D(A)` and `A x = lam x - y`
then `x = R(lam) y`.  This is what makes the Laplace packaging interchangeable with the
"unique preimage under `lam - A`" packaging of `LinearPMap.hille_yosida`. -/
theorem qcResolvent_apply_eq {x y : E} (hx : T.HasGeneratorAt x (lam • x - y)) :
    qcResolvent hT hlam y = x :=
  qcResolvent_eq hT hlam hx (by abel)

/-- The semigroup commutes with its own resolvent. -/
theorem apply_qcResolvent {t : ℝ} (ht : 0 ≤ t) (y : E) :
    T t (qcResolvent hT hlam y) = qcResolvent hT hlam (T t y) :=
  apply_laplace _ hlam ht y

/-- `R(lam) y` lies in the domain of the generator; in particular the range of `R(lam)` is
exactly `D(A)`, which is dense. -/
theorem qcResolvent_mem_genDomain (y : E) : qcResolvent hT hlam y ∈ T.genDomain :=
  ⟨_, hasGeneratorAt_qcResolvent hT hlam y⟩

end Resolvent

/-! ### The variation-of-constants identity

Fix `y ∈ D(A)`, write `w = lam y - A y` (so that `R y = y` for the *limit* resolvent
`R = R(lam, A)`), and interpolate between the two semigroups by

`φ s = T (t - s) (Rₙ (S s y))`,  `s ∈ [0, t]`.

Differentiating, the `T`-side contributes `-Aₙ Rₙ S s y` and the `S`-side contributes
`Rₙ A S s y = Rₙ S s (A y)`.  Using `Aₙ Rₙ = lam Rₙ - 1` these combine into

`φ' s = T (t - s) (S s y - Rₙ (S s w))`,

and `S s y = S s (R w) = R (S s w)` because the resolvent commutes with its semigroup.  So

`φ' s = T (t - s) ((R - Rₙ) (S s w))`,

whose *only* `n`-dependence is the factor `(R - Rₙ)` evaluated on the compact orbit
`{S s w : s ∈ [0, t]}`.  Integrating, `φ t - φ 0 = Rₙ (S t y) - T t (Rₙ y)`. -/

section KeyIdentity

variable {T S : C0Semigroup 𝕜 E} {ω lam : ℝ} (hT : T.IsQuasiContraction ω)
  (hS : S.IsQuasiContraction ω) (hlam : ω < lam)

/-- The derivative of the interpolation `s ↦ T (t - s) (Rₙ (S s y))`. -/
theorem hasDerivWithinAt_interp {y z : E} (hy : S.HasGeneratorAt y z) {t s : ℝ}
    (hs0 : 0 ≤ s) (hst : s < t) :
    HasDerivWithinAt (fun u : ℝ => T (t - u) (qcResolvent hT hlam (S u y)))
      (T (t - s) (qcResolvent hS hlam (S s (lam • y - z))
        - qcResolvent hT hlam (S s (lam • y - z)))) (Ici s) s := by
  set Rn := qcResolvent hT hlam with hRndef
  set R := qcResolvent hS hlam with hRdef
  set w : E := lam • y - z with hwdef
  -- Identify the claimed derivative.
  have hRw : R w = y := qcResolvent_apply_sub hS hlam hy
  have hRSw : R (S s w) = S s y := by rw [← apply_qcResolvent hS hlam hs0 w, hRw]
  have hSsw : S s w = lam • S s y - S s z := by
    have e1 : S s (lam • y - z) = S s (lam • y) - S s z := by simp
    rw [hwdef, e1, ContinuousLinearMap.map_smul_of_tower]
  have hRnSw : Rn (S s w) = lam • Rn (S s y) - Rn (S s z) := by
    have e2 : Rn (lam • S s y - S s z) = Rn (lam • S s y) - Rn (S s z) := by simp
    rw [hSsw, e2, ContinuousLinearMap.map_smul_of_tower]
  have htarget : R (S s w) - Rn (S s w) = Rn (S s z) - (lam • Rn (S s y) - S s y) := by
    rw [hRSw, hRnSw]; abel
  -- The two slopes.
  obtain ⟨C, hC0, hC⟩ := T.exists_bound_Icc t
  have hsub : Tendsto (fun u : ℝ => u - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 (s - s)) :=
        (continuous_sub_right s).tendsto s
      simpa using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr (Set.mem_Ioi.mp hu)
  have hslope1 : Tendsto (fun u : ℝ => (u - s)⁻¹ • (S u y - S s y)) (𝓝[>] s) (𝓝 (S s z)) := by
    have hd := S.hasDerivWithinAt_apply hy hs0
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hd
    exact hd.congr fun u => slope_def_module _ _ _
  have hslope1' : Tendsto (fun u : ℝ => Rn ((u - s)⁻¹ • (S u y - S s y))) (𝓝[>] s)
      (𝓝 (Rn (S s z))) := (Rn.continuous.tendsto _).comp hslope1
  have hgen : T.HasGeneratorAt (Rn (S s y)) (lam • Rn (S s y) - S s y) :=
    hasGeneratorAt_qcResolvent hT hlam (S s y)
  have hslope2 : Tendsto (fun u : ℝ => (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y)))
      (𝓝[>] s) (𝓝 (lam • Rn (S s y) - S s y)) := hgen.comp hsub
  have hg : Tendsto (fun u : ℝ => Rn ((u - s)⁻¹ • (S u y - S s y))
      - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y))) (𝓝[>] s)
      (𝓝 (R (S s w) - Rn (S s w))) := by
    rw [htarget]; exact hslope1'.sub hslope2
  -- Push `T (t - u)` through, squeezing against the uniform bound on `[0, t]`.
  have hcontT : Tendsto (fun u : ℝ => T (t - u) (R (S s w) - Rn (S s w))) (𝓝[>] s)
      (𝓝 (T (t - s) (R (S s w) - Rn (S s w)))) := by
    have hca : ContinuousAt (fun r : ℝ => T r (R (S s w) - Rn (S s w))) (t - s) :=
      (T.continuousOn_apply _).continuousAt (Ici_mem_nhds (by linarith))
    have h2 : Tendsto (fun u : ℝ => t - u) (𝓝 s) (𝓝 (t - s)) :=
      (continuous_const.sub continuous_id).tendsto s
    exact (hca.comp h2).mono_left nhdsWithin_le_nhds
  have hmain : Tendsto (fun u : ℝ => T (t - u) (Rn ((u - s)⁻¹ • (S u y - S s y))
      - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y)))) (𝓝[>] s)
      (𝓝 (T (t - s) (R (S s w) - Rn (S s w)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun u : ℝ => C * ‖(Rn ((u - s)⁻¹ • (S u y - S s y))
        - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y))) - (R (S s w) - Rn (S s w))‖
        + ‖T (t - u) (R (S s w) - Rn (S s w)) - T (t - s) (R (S s w) - Rn (S s w))‖)
      (Eventually.of_forall fun u => norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hst] with u hu
      have hmem : t - u ∈ Icc (0 : ℝ) t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have e1 : T (t - u) ((Rn ((u - s)⁻¹ • (S u y - S s y))
          - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y))) - (R (S s w) - Rn (S s w)))
          = T (t - u) (Rn ((u - s)⁻¹ • (S u y - S s y))
            - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y)))
            - T (t - u) (R (S s w) - Rn (S s w)) := by simp
      have e : T (t - u) (Rn ((u - s)⁻¹ • (S u y - S s y))
            - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y)))
            - T (t - s) (R (S s w) - Rn (S s w))
          = T (t - u) ((Rn ((u - s)⁻¹ • (S u y - S s y))
            - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y))) - (R (S s w) - Rn (S s w)))
            + (T (t - u) (R (S s w) - Rn (S s w))
              - T (t - s) (R (S s w) - Rn (S s w))) := by rw [e1]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact ((T (t - u)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC (t - u) hmem) (norm_nonneg _))
    · have k1 := tendsto_iff_norm_sub_tendsto_zero.mp hg
      have k2 := tendsto_iff_norm_sub_tendsto_zero.mp hcontT
      simpa using (k1.const_mul C).add k2
  -- Conclude, recognising the slope.
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hst] with u hu
  have hus : (0 : ℝ) ≤ u - s := by linarith [hu.1]
  have htu : (0 : ℝ) ≤ t - u := by linarith [hu.2]
  have hsplit : T (t - s) (Rn (S s y)) = T (t - u) (T (u - s) (Rn (S s y))) := by
    rw [← T.apply_add htu hus, show t - u + (u - s) = t - s from by ring]
  have hd1 : Rn ((u - s)⁻¹ • (S u y - S s y)) = (u - s)⁻¹ • (Rn (S u y) - Rn (S s y)) := by
    rw [ContinuousLinearMap.map_smul_of_tower]
    congr 1
    simp
  rw [slope_def_module, hd1, hsplit]
  have e3 : (u - s)⁻¹ • (Rn (S u y) - Rn (S s y))
      - (u - s)⁻¹ • (T (u - s) (Rn (S s y)) - Rn (S s y))
      = (u - s)⁻¹ • (Rn (S u y) - T (u - s) (Rn (S s y))) := by module
  rw [e3, ContinuousLinearMap.map_smul_of_tower]
  congr 1
  simp

/-- **The variation-of-constants identity.**  For `y` in the domain of the generator `A` of
`S`, with `w = lam y - A y`,

`Rₙ (S t y) - T t (Rₙ y) = ∫₀ᵗ T (t - s) ((R - Rₙ) (S s w)) ds`.

Everything that depends on the approximating semigroup `T = Tₙ` sits either in the harmless
prefactor `T (t - s)`, bounded by `exp (ω t)`, or in the difference of resolvents `R - Rₙ`
evaluated on the fixed compact orbit `{S s w : s ∈ [0, t]}`. -/
theorem qcResolvent_apply_sub_apply_qcResolvent {y z : E} (hy : S.HasGeneratorAt y z)
    {t : ℝ} (ht : 0 ≤ t) :
    qcResolvent hT hlam (S t y) - T t (qcResolvent hT hlam y)
      = ∫ s in (0 : ℝ)..t, T (t - s) (qcResolvent hS hlam (S s (lam • y - z))
          - qcResolvent hT hlam (S s (lam • y - z))) := by
  have hmaps : ∀ s ∈ Icc (0 : ℝ) t, t - s ∈ Icc (0 : ℝ) t :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsubt : ContinuousOn (fun u : ℝ => t - u) (Icc (0 : ℝ) t) :=
    (continuous_const.sub continuous_id).continuousOn
  have hSy : ContinuousOn (fun u : ℝ => S u y) (Icc (0 : ℝ) t) :=
    (S.continuousOn_apply y).mono fun u hu => hu.1
  have hSw : ContinuousOn (fun u : ℝ => S u (lam • y - z)) (Icc (0 : ℝ) t) :=
    (S.continuousOn_apply _).mono fun u hu => hu.1
  have hcont : ContinuousOn (fun u : ℝ => T (t - u) (qcResolvent hT hlam (S u y))) (Icc 0 t) :=
    T.continuousOn_apply_comp hsubt hmaps
      ((qcResolvent hT hlam).continuous.comp_continuousOn hSy)
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivWithinAt (fun u : ℝ => T (t - u) (qcResolvent hT hlam (S u y)))
        (T (t - s) (qcResolvent hS hlam (S s (lam • y - z))
          - qcResolvent hT hlam (S s (lam • y - z)))) (Ioi s) s :=
    fun s hs => (hasDerivWithinAt_interp hT hS hlam hy hs.1.le hs.2).mono Ioi_subset_Ici_self
  have hint : IntervalIntegrable (fun s : ℝ => T (t - s) (qcResolvent hS hlam
      (S s (lam • y - z)) - qcResolvent hT hlam (S s (lam • y - z)))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    exact T.continuousOn_apply_comp hsubt hmaps
      (((qcResolvent hS hlam).continuous.comp_continuousOn hSw).sub
        ((qcResolvent hT hlam).continuous.comp_continuousOn hSw))
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint]
  simp

/-- The estimate carried by the variation-of-constants identity: if the two resolvents are
`b`-close along the orbit `{S s w : s ∈ [0, t]}`, then `Rₙ (S t y)` and `T t (Rₙ y)` are
`t exp (|ω| t) b`-close. -/
theorem norm_qcResolvent_apply_sub_apply_le {y z : E} (hy : S.HasGeneratorAt y z)
    {t b : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc (0 : ℝ) t, ‖qcResolvent hS hlam (S s (lam • y - z))
      - qcResolvent hT hlam (S s (lam • y - z))‖ ≤ b) :
    ‖qcResolvent hT hlam (S t y) - T t (qcResolvent hT hlam y)‖
      ≤ Real.exp (|ω| * t) * b * t := by
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) (hb 0 ⟨le_rfl, ht⟩)
  rw [qcResolvent_apply_sub_apply_qcResolvent hT hS hlam hy ht]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖T (t - s) (qcResolvent hS hlam (S s (lam • y - z))
      - qcResolvent hT hlam (S s (lam • y - z)))‖ ≤ Real.exp (|ω| * t) * b := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have hs0 : (0 : ℝ) ≤ s := hs.1.le
    have hts : (0 : ℝ) ≤ t - s := by linarith [hs.2]
    have h1 : ‖T (t - s)‖ ≤ Real.exp (|ω| * t) := by
      refine (hT (t - s) hts).trans (Real.exp_le_exp.mpr ?_)
      have e1 : ω * (t - s) ≤ |ω| * (t - s) :=
        mul_le_mul_of_nonneg_right (le_abs_self ω) hts
      have e2 : |ω| * (t - s) ≤ |ω| * t := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ω)
      linarith
    refine ((T (t - s)).le_opNorm _).trans ?_
    exact mul_le_mul h1 (hb s ⟨hs0, hs.2⟩) (norm_nonneg _) (Real.exp_pos _).le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [sub_zero, abs_of_nonneg ht] at this

end KeyIdentity

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
/-- A quasi-contraction semigroup is bounded by `exp (|ω| t₀)` on `[0, t₀]`. -/
theorem norm_le_of_isQuasiContraction {T : C0Semigroup 𝕜 E} {ω : ℝ}
    (hT : T.IsQuasiContraction ω) {t t₀ : ℝ} (ht : 0 ≤ t) (htt : t ≤ t₀) :
    ‖T t‖ ≤ Real.exp (|ω| * t₀) := by
  refine (hT t ht).trans (Real.exp_le_exp.mpr ?_)
  have e1 : ω * t ≤ |ω| * t := mul_le_mul_of_nonneg_right (le_abs_self ω) ht
  have e2 : |ω| * t ≤ |ω| * t₀ := mul_le_mul_of_nonneg_left htt (abs_nonneg ω)
  linarith

section TrotterKato

variable {T : ℕ → C0Semigroup 𝕜 E} {S : C0Semigroup 𝕜 E} {ω lam : ℝ}
  (hT : ∀ n, (T n).IsQuasiContraction ω) (hS : S.IsQuasiContraction ω) (hlam : ω < lam)

/-! ### From strong resolvent convergence to uniform convergence along an orbit -/

/-- The resolvents converge uniformly along any orbit of `S` over a compact time interval:
the orbit is compact, and the resolvents are uniformly bounded by `(lam - ω)⁻¹`. -/
theorem exists_forall_norm_qcResolvent_sub_lt
    (hres : ∀ y : E, Tendsto (fun n => qcResolvent (hT n) hlam y) atTop
      (𝓝 (qcResolvent hS hlam y)))
    (w : E) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc (0 : ℝ) t₀,
      ‖qcResolvent hS hlam (S s w) - qcResolvent (hT n) hlam (S s w)‖ < ε := by
  have hinv : (0 : ℝ) ≤ (lam - ω)⁻¹ := by positivity
  have hC : ∀ n : ℕ, ‖qcResolvent (hT n) hlam - qcResolvent hS hlam‖ ≤ 2 * (lam - ω)⁻¹ := by
    intro n
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_qcResolvent_le (hT n) hlam
    have h2 := norm_qcResolvent_le hS hlam
    linarith
  have hK : IsCompact ((fun s : ℝ => S s w) '' Icc 0 t₀) :=
    isCompact_Icc.image_of_continuousOn ((S.continuousOn_apply w).mono fun u hu => hu.1)
  obtain ⟨N, hN⟩ := ContinuousLinearMap.exists_forall_norm_sub_lt_of_isCompact hC hres hK hε
  refine ⟨N, fun n hn s hs => ?_⟩
  rw [norm_sub_rev]
  exact hN n hn _ ⟨s, hs, rfl⟩

/-! ### `Tₙ t Rₙ y → R (S t y)`, first on the domain, then everywhere -/

/-- The core estimate, for `y` in the domain of the generator of `S`. -/
theorem exists_forall_norm_apply_qcResolvent_sub_lt_of_mem
    (hres : ∀ y : E, Tendsto (fun n => qcResolvent (hT n) hlam y) atTop
      (𝓝 (qcResolvent hS hlam y)))
    {y z : E} (hy : S.HasGeneratorAt y z) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) t₀,
      ‖T n t (qcResolvent (hT n) hlam y) - qcResolvent hS hlam (S t y)‖ < ε := by
  set K : ℝ := Real.exp (|ω| * t₀) * t₀ with hKdef
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_forall_norm_qcResolvent_sub_lt hT hS hlam hres (lam • y - z) t₀
    (show (0 : ℝ) < ε / (2 * (K + 1)) by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_forall_norm_qcResolvent_sub_lt hT hS hlam hres y t₀
    (show (0 : ℝ) < ε / 2 by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- The variation-of-constants estimate.
  have hb : ∀ s ∈ Icc (0 : ℝ) t, ‖qcResolvent hS hlam (S s (lam • y - z))
      - qcResolvent (hT n) hlam (S s (lam • y - z))‖ ≤ ε / (2 * (K + 1)) :=
    fun s hs => (hN₁ n hn₁ s ⟨hs.1, hs.2.trans ht.2⟩).le
  have hstep1 := norm_qcResolvent_apply_sub_apply_le (hT n) hS hlam hy ht0 hb
  have hmono : Real.exp (|ω| * t) * (ε / (2 * (K + 1))) * t ≤ K * (ε / (2 * (K + 1))) := by
    have h1 : Real.exp (|ω| * t) ≤ Real.exp (|ω| * t₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ω))
    have h2 : (0 : ℝ) ≤ ε / (2 * (K + 1)) := by positivity
    have h3 : Real.exp (|ω| * t) * (ε / (2 * (K + 1))) * t
        ≤ Real.exp (|ω| * t₀) * (ε / (2 * (K + 1))) * t₀ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right h1 h2) ht.2 ht0 (by positivity)
    calc Real.exp (|ω| * t) * (ε / (2 * (K + 1))) * t
        ≤ Real.exp (|ω| * t₀) * (ε / (2 * (K + 1))) * t₀ := h3
      _ = K * (ε / (2 * (K + 1))) := by rw [hKdef]; ring
  have hhalf : K * (ε / (2 * (K + 1))) ≤ ε / 2 := by
    have hrw : K * (ε / (2 * (K + 1))) = K * ε / (2 * (K + 1)) := by ring
    rw [hrw, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hstep1' : ‖qcResolvent (hT n) hlam (S t y) - T n t (qcResolvent (hT n) hlam y)‖ ≤ ε / 2 :=
    le_trans hstep1 (le_trans hmono hhalf)
  have hstep2 : ‖qcResolvent hS hlam (S t y) - qcResolvent (hT n) hlam (S t y)‖ < ε / 2 :=
    hN₂ n hn₂ t ht
  have esplit : T n t (qcResolvent (hT n) hlam y) - qcResolvent hS hlam (S t y)
      = -(qcResolvent (hT n) hlam (S t y) - T n t (qcResolvent (hT n) hlam y))
        - (qcResolvent hS hlam (S t y) - qcResolvent (hT n) hlam (S t y)) := by abel
  rw [esplit]
  calc ‖-(qcResolvent (hT n) hlam (S t y) - T n t (qcResolvent (hT n) hlam y))
        - (qcResolvent hS hlam (S t y) - qcResolvent (hT n) hlam (S t y))‖
      ≤ ‖qcResolvent (hT n) hlam (S t y) - T n t (qcResolvent (hT n) hlam y)‖
        + ‖qcResolvent hS hlam (S t y) - qcResolvent (hT n) hlam (S t y)‖ := by
        rw [sub_eq_add_neg]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_neg]
    _ < ε := by linarith

/-- The same estimate for **every** vector `y`, by density of `D(A)` together with the uniform
bounds `‖Tₙ t‖ ≤ exp (|ω| t₀)` and `‖Rₙ‖ ≤ (lam - ω)⁻¹`. -/
theorem exists_forall_norm_apply_qcResolvent_sub_lt
    (hres : ∀ y : E, Tendsto (fun n => qcResolvent (hT n) hlam y) atTop
      (𝓝 (qcResolvent hS hlam y)))
    (y : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) t₀,
      ‖T n t (qcResolvent (hT n) hlam y) - qcResolvent hS hlam (S t y)‖ < ε := by
  have hCs0 : (0 : ℝ) < Real.exp (|ω| * t₀) := Real.exp_pos _
  have hCr0 : (0 : ℝ) < (lam - ω)⁻¹ := inv_pos.mpr (by linarith)
  set Cs : ℝ := Real.exp (|ω| * t₀) with hCsdef
  set Cr : ℝ := (lam - ω)⁻¹ with hCrdef
  have hP : (0 : ℝ) < Cs * Cr + 1 := by positivity
  obtain ⟨y', hy'mem, hy'⟩ :
      ∃ y' : E, y' ∈ S.genDomain ∧ ‖y - y'‖ < ε / (3 * (Cs * Cr + 1)) := by
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.mp (S.dense_genDomain y)
      (ε / (3 * (Cs * Cr + 1))) (by positivity)
    exact ⟨v, hv, by rwa [← dist_eq_norm]⟩
  obtain ⟨z', hz'⟩ := hy'mem
  obtain ⟨N, hN⟩ := exists_forall_norm_apply_qcResolvent_sub_lt_of_mem hT hS hlam hres hz' ht₀
    (show (0 : ℝ) < ε / 3 by positivity)
  refine ⟨N, fun n hn t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have hTb : ‖T n t‖ ≤ Cs := norm_le_of_isQuasiContraction (hT n) ht0 ht.2
  have hSb : ‖S t‖ ≤ Cs := norm_le_of_isQuasiContraction hS ht0 ht.2
  have hprod : Cs * Cr * ‖y - y'‖ < ε / 3 := by
    have h1 : Cs * Cr * ‖y - y'‖ ≤ (Cs * Cr + 1) * ‖y - y'‖ := by
      nlinarith [norm_nonneg (y - y')]
    have h2 : (Cs * Cr + 1) * ‖y - y'‖ < (Cs * Cr + 1) * (ε / (3 * (Cs * Cr + 1))) :=
      mul_lt_mul_of_pos_left hy' hP
    have h3 : (Cs * Cr + 1) * (ε / (3 * (Cs * Cr + 1))) = ε / 3 := by field_simp
    linarith
  have e1 : T n t (qcResolvent (hT n) hlam (y - y'))
      = T n t (qcResolvent (hT n) hlam y) - T n t (qcResolvent (hT n) hlam y') := by simp
  have e2 : qcResolvent hS hlam (S t (y' - y))
      = qcResolvent hS hlam (S t y') - qcResolvent hS hlam (S t y) := by simp
  have esplit : T n t (qcResolvent (hT n) hlam y) - qcResolvent hS hlam (S t y)
      = T n t (qcResolvent (hT n) hlam (y - y'))
        + (T n t (qcResolvent (hT n) hlam y') - qcResolvent hS hlam (S t y'))
        + qcResolvent hS hlam (S t (y' - y)) := by rw [e1, e2]; abel
  have hyy : ‖y' - y‖ = ‖y - y'‖ := by rw [← norm_neg]; congr 1; abel
  have b1 : ‖T n t (qcResolvent (hT n) hlam (y - y'))‖ ≤ Cs * (Cr * ‖y - y'‖) :=
    ((T n t).le_opNorm _).trans
      (mul_le_mul hTb (norm_qcResolvent_apply_le (hT n) hlam _) (norm_nonneg _) hCs0.le)
  have b2 : ‖T n t (qcResolvent (hT n) hlam y') - qcResolvent hS hlam (S t y')‖ < ε / 3 :=
    hN n hn t ht
  have b3 : ‖qcResolvent hS hlam (S t (y' - y))‖ ≤ Cr * (Cs * ‖y - y'‖) := by
    refine (norm_qcResolvent_apply_le hS hlam _).trans (mul_le_mul_of_nonneg_left ?_ hCr0.le)
    refine ((S t).le_opNorm _).trans ?_
    rw [hyy]
    exact mul_le_mul_of_nonneg_right hSb (norm_nonneg _)
  have hr1 : Cs * (Cr * ‖y - y'‖) = Cs * Cr * ‖y - y'‖ := by ring
  have hr2 : Cr * (Cs * ‖y - y'‖) = Cs * Cr * ‖y - y'‖ := by ring
  rw [esplit]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add b1 le_rfl)) b3)) ?_
  rw [hr1, hr2]
  linarith

/-- **Convergence on the range of the limit resolvent**, uniformly on compact time intervals.
The range of `R(lam)` is exactly `D(A)`, which is dense; this is the last step before the
density argument. -/
theorem exists_forall_norm_apply_qcResolvent_sub_apply_lt
    (hres : ∀ y : E, Tendsto (fun n => qcResolvent (hT n) hlam y) atTop
      (𝓝 (qcResolvent hS hlam y)))
    (y : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) t₀,
      ‖T n t (qcResolvent hS hlam y) - S t (qcResolvent hS hlam y)‖ < ε := by
  have hCs0 : (0 : ℝ) < Real.exp (|ω| * t₀) := Real.exp_pos _
  set Cs : ℝ := Real.exp (|ω| * t₀) with hCsdef
  obtain ⟨N₁, hN₁⟩ := exists_forall_norm_apply_qcResolvent_sub_lt hT hS hlam hres y ht₀
    (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ‖qcResolvent hS hlam y - qcResolvent (hT n) hlam y‖ < ε / (2 * Cs) := by
    have h0 : Tendsto (fun n => ‖qcResolvent (hT n) hlam y - qcResolvent hS hlam y‖) atTop
        (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp (hres y)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * Cs) by positivity)))
    exact ⟨N, fun n hn => by rw [norm_sub_rev]; exact hN n hn⟩
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have hTb : ‖T n t‖ ≤ Cs := norm_le_of_isQuasiContraction (hT n) ht0 ht.2
  have hcomm : S t (qcResolvent hS hlam y) = qcResolvent hS hlam (S t y) :=
    apply_qcResolvent hS hlam ht0 y
  have e1 : T n t (qcResolvent hS hlam y - qcResolvent (hT n) hlam y)
      = T n t (qcResolvent hS hlam y) - T n t (qcResolvent (hT n) hlam y) := by simp
  have esplit : T n t (qcResolvent hS hlam y) - S t (qcResolvent hS hlam y)
      = T n t (qcResolvent hS hlam y - qcResolvent (hT n) hlam y)
        + (T n t (qcResolvent (hT n) hlam y) - qcResolvent hS hlam (S t y)) := by
    rw [e1, hcomm]; abel
  have b1 : ‖T n t (qcResolvent hS hlam y - qcResolvent (hT n) hlam y)‖ < ε / 2 := by
    refine lt_of_le_of_lt ((T n t).le_opNorm _) ?_
    have hb := hN₂ n (le_trans (le_max_right _ _) hn)
    have hlt : ‖T n t‖ * ‖qcResolvent hS hlam y - qcResolvent (hT n) hlam y‖
        ≤ Cs * ‖qcResolvent hS hlam y - qcResolvent (hT n) hlam y‖ :=
      mul_le_mul_of_nonneg_right hTb (norm_nonneg _)
    have hlt2 : Cs * ‖qcResolvent hS hlam y - qcResolvent (hT n) hlam y‖ < Cs * (ε / (2 * Cs)) :=
      mul_lt_mul_of_pos_left hb hCs0
    have he : Cs * (ε / (2 * Cs)) = ε / 2 := by field_simp
    linarith
  have b2 : ‖T n t (qcResolvent (hT n) hlam y) - qcResolvent hS hlam (S t y)‖ < ε / 2 :=
    hN₁ n (le_trans (le_max_left _ _) hn) t ht
  rw [esplit]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-! ### The theorem -/

/-- **The Trotter–Kato approximation theorem** (Engel–Nagel Thm. III.4.8, `(a) ⟹ (c)`;
Pazy Thm. 3.4.2), in its uniform-on-compacts form.

If `Tₙ` and `S` are `ω`-quasi-contraction `C₀`-semigroups and the resolvents `R(lam, Aₙ)`
converge strongly to `R(lam, A)` for **one** `lam > ω`, then `Tₙ t x → S t x` uniformly for
`t` in every compact interval `[0, t₀]`. -/
theorem exists_forall_norm_apply_sub_lt
    (hres : ∀ y : E, Tendsto (fun n => qcResolvent (hT n) hlam y) atTop
      (𝓝 (qcResolvent hS hlam y)))
    (x : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) t₀, ‖T n t x - S t x‖ < ε := by
  have hCs0 : (0 : ℝ) < Real.exp (|ω| * t₀) := Real.exp_pos _
  set Cs : ℝ := Real.exp (|ω| * t₀) with hCsdef
  obtain ⟨x', hx'mem, hx'⟩ : ∃ x' : E, x' ∈ S.genDomain ∧ ‖x - x'‖ < ε / (3 * (Cs + 1)) := by
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.mp (S.dense_genDomain x)
      (ε / (3 * (Cs + 1))) (by positivity)
    exact ⟨v, hv, by rwa [← dist_eq_norm]⟩
  obtain ⟨z', hz'⟩ := hx'mem
  have hx'eq : qcResolvent hS hlam (lam • x' - z') = x' := qcResolvent_apply_sub hS hlam hz'
  obtain ⟨N, hN⟩ := exists_forall_norm_apply_qcResolvent_sub_apply_lt hT hS hlam hres
    (lam • x' - z') ht₀ (show (0 : ℝ) < ε / 3 by positivity)
  rw [hx'eq] at hN
  refine ⟨N, fun n hn t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have hTb : ‖T n t‖ ≤ Cs := norm_le_of_isQuasiContraction (hT n) ht0 ht.2
  have hSb : ‖S t‖ ≤ Cs := norm_le_of_isQuasiContraction hS ht0 ht.2
  have hprod : Cs * ‖x - x'‖ < ε / 3 := by
    have h1 : Cs * ‖x - x'‖ ≤ (Cs + 1) * ‖x - x'‖ := by nlinarith [norm_nonneg (x - x')]
    have h2 : (Cs + 1) * ‖x - x'‖ < (Cs + 1) * (ε / (3 * (Cs + 1))) :=
      mul_lt_mul_of_pos_left hx' (by positivity)
    have h3 : (Cs + 1) * (ε / (3 * (Cs + 1))) = ε / 3 := by field_simp
    linarith
  have hxx : ‖x' - x‖ = ‖x - x'‖ := by rw [← norm_neg]; congr 1; abel
  have e1 : T n t (x - x') = T n t x - T n t x' := by simp
  have e2 : S t (x' - x) = S t x' - S t x := by simp
  have esplit : T n t x - S t x
      = T n t (x - x') + (T n t x' - S t x') + S t (x' - x) := by rw [e1, e2]; abel
  have b1 : ‖T n t (x - x')‖ ≤ Cs * ‖x - x'‖ :=
    ((T n t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hTb (norm_nonneg _))
  have b2 : ‖T n t x' - S t x'‖ < ε / 3 := hN n hn t ht
  have b3 : ‖S t (x' - x)‖ ≤ Cs * ‖x - x'‖ := by
    refine ((S t).le_opNorm _).trans ?_
    rw [hxx]
    exact mul_le_mul_of_nonneg_right hSb (norm_nonneg _)
  rw [esplit]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add b1 le_rfl)) b3)) ?_
  linarith

/-- **The Trotter–Kato approximation theorem**, pointwise form: strong resolvent convergence
at a single `lam > ω` implies strong convergence of the semigroups at every time `t ≥ 0`. -/
theorem tendsto_apply_of_tendsto_qcResolvent
    (hres : ∀ y : E, Tendsto (fun n => qcResolvent (hT n) hlam y) atTop
      (𝓝 (qcResolvent hS hlam y)))
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => T n t x) atTop (𝓝 (S t x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_forall_norm_apply_sub_lt hT hS hlam hres x ht hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact hN n hn t ⟨ht, le_rfl⟩

end TrotterKato

/-! ### The resolvents as abstract solution operators -/

section AbstractResolvent

variable {T : ℕ → C0Semigroup 𝕜 E} {S : C0Semigroup 𝕜 E} {ω lam : ℝ}
  (hT : ∀ n, (T n).IsQuasiContraction ω) (hS : S.IsQuasiContraction ω) (hlam : ω < lam)
  {Rn : ℕ → E → E} {R : E → E}
  (hRn : ∀ (n : ℕ) (y : E), (T n).HasGeneratorAt (Rn n y) (lam • Rn n y - y))
  (hR : ∀ y : E, S.HasGeneratorAt (R y) (lam • R y - y))

omit hRn hR in
private theorem qcResolvent_eq_of_solves
    (hRn : ∀ (n : ℕ) (y : E), (T n).HasGeneratorAt (Rn n y) (lam • Rn n y - y))
    (hR : ∀ y : E, S.HasGeneratorAt (R y) (lam • R y - y))
    (hres : ∀ y : E, Tendsto (fun n => Rn n y) atTop (𝓝 (R y))) (y : E) :
    Tendsto (fun n => qcResolvent (hT n) hlam y) atTop (𝓝 (qcResolvent hS hlam y)) := by
  have e1 : ∀ (n : ℕ) (z : E), qcResolvent (hT n) hlam z = Rn n z :=
    fun n z => qcResolvent_apply_eq (hT n) hlam (hRn n z)
  have e2 : ∀ z : E, qcResolvent hS hlam z = R z := fun z => qcResolvent_apply_eq hS hlam (hR z)
  simp only [e1, e2]
  exact hres y

include hT hS hlam hRn hR in
/-- **The Trotter–Kato approximation theorem**, with the resolvents supplied as abstract
solution operators: `Rn n y` is the (necessarily unique) `x ∈ D(Aₙ)` with `lam x - Aₙ x = y`,
and likewise `R`.  Existence and uniqueness of such an `x` is `LinearPMap.hille_yosida`. -/
theorem exists_forall_norm_apply_sub_lt_of_tendsto_resolvent
    (hres : ∀ y : E, Tendsto (fun n => Rn n y) atTop (𝓝 (R y)))
    (x : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) t₀, ‖T n t x - S t x‖ < ε :=
  exists_forall_norm_apply_sub_lt hT hS hlam
    (qcResolvent_eq_of_solves hT hS hlam hRn hR hres) x ht₀ hε

include hT hS hlam hRn hR in
/-- **The Trotter–Kato approximation theorem**, pointwise form, with the resolvents supplied
as abstract solution operators. -/
theorem tendsto_apply_of_tendsto_resolvent
    (hres : ∀ y : E, Tendsto (fun n => Rn n y) atTop (𝓝 (R y)))
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => T n t x) atTop (𝓝 (S t x)) :=
  tendsto_apply_of_tendsto_qcResolvent hT hS hlam
    (qcResolvent_eq_of_solves hT hS hlam hRn hR hres) x ht

end AbstractResolvent

end C0Semigroup
