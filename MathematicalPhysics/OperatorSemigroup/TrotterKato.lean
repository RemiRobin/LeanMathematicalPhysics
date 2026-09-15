/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Laplace

/-!
# The Trotter–Kato approximation theorem

Resolvent convergence implies convergence of the semigroups, uniformly on compact time
intervals.  This is the direction `(a) ⟹ (c)` of Engel–Nagel Thm. III.4.8 (Pazy Thm. 3.4.2).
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

/-- The semigroup commutes with its own resolvent. -/
theorem apply_qcResolvent {t : ℝ} (ht : 0 ≤ t) (y : E) :
    T t (qcResolvent hT hlam y) = qcResolvent hT hlam (T t y) :=
  apply_laplace _ hlam ht y

/-- `R(lam) y` lies in the domain of the generator; in particular the range of `R(lam)` is
exactly `D(A)`, which is dense. -/
theorem qcResolvent_mem_genDomain (y : E) : qcResolvent hT hlam y ∈ T.genDomain :=
  ⟨_, hasGeneratorAt_qcResolvent hT hlam y⟩

end C0Semigroup

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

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

end KeyIdentity

end C0Semigroup
