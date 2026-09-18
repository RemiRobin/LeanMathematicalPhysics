/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Laplace

/-!
# Uniqueness of classical solutions, and semigroups intertwined by a bounded map

Two complements to `C0Semigroup.apply_eq_of_generator_eq`, both proved by the same
interpolation `φ s = S (t - s) (f s)`.

## Main results

* `C0Semigroup.eq_apply_of_hasDerivWithinAt` — **uniqueness for the abstract Cauchy problem**:
  if `f : ℝ → E` is continuous on `[0, ∞)`, takes values in the domain of the generator `A` of
  a `C₀`-semigroup `S`, and is right-differentiable with `f' s = A (f s)`, then
  `f t = S t (f 0)`.  `C0Semigroup.apply_eq_of_generator_eq` is the special case
  `f s = T s x`.

* `C0Semigroup.map_apply_eq_of_intertwine` — **two semigroups on different spaces intertwined
  by a bounded map**: if `J : F →L[𝕜] E` maps the graph of the generator of `T` into the graph
  of the generator of `S`, then `J (T t x) = S t (J x)` for every `x` and every `t ≥ 0`.  This
  is the abstract form of "the semigroup on a smaller (Sobolev) space is the restriction of the
  semigroup on the big space".

Neither `J` nor the solution `f` is assumed injective or surjective.
-/

open Filter Topology Set MeasureTheory

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- **Uniqueness for the abstract Cauchy problem.**

If `f` is a classical solution of `f' = A f` on `[0, ∞)`, where `A` is the generator of the
`C₀`-semigroup `S`, then `f t = S t (f 0)`.

The proof is the interpolation of `C0Semigroup.apply_eq_of_generator_eq`: the function
`s ↦ S (t - s) (f s)` has vanishing right derivative on `[0, t)`, because moving `S` backwards
and moving `f` forwards contribute opposite amounts. -/
theorem eq_apply_of_hasDerivWithinAt {S : C0Semigroup 𝕜 E} {f g : ℝ → E}
    (hcontf : ContinuousOn f (Ici 0))
    (hgen : ∀ s : ℝ, 0 ≤ s → S.HasGeneratorAt (f s) (g s))
    (hderivf : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f (g s) (Ici s) s)
    {t : ℝ} (ht : 0 ≤ t) : f t = S t (f 0) := by
  obtain ⟨C, hC0, hC⟩ := S.exists_bound_Icc t
  -- Continuity of the interpolation, by splitting the increment in two.
  have hcont : ContinuousOn (fun s : ℝ => S (t - s) (f s)) (Icc 0 t) := by
    intro s₀ hs₀
    have hfx : ContinuousWithinAt f (Icc 0 t) s₀ := (hcontf.mono fun u hu => hu.1) s₀ hs₀
    have hmaps : Set.MapsTo (fun s : ℝ => t - s) (Icc 0 t) (Ici 0) := fun u hu => by
      simp only [Set.mem_Ici, sub_nonneg]; exact hu.2
    have hSw : ContinuousWithinAt (fun s : ℝ => S (t - s) (f s₀)) (Icc 0 t) s₀ :=
      ((S.continuousOn_apply (f s₀)).comp (continuous_const.sub continuous_id).continuousOn
        hmaps) s₀ hs₀
    have hlim : Tendsto (fun s : ℝ => S (t - s) (f s)) (𝓝[Icc 0 t] s₀)
        (𝓝 (S (t - s₀) (f s₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun s : ℝ => C * ‖f s - f s₀‖
        + ‖S (t - s) (f s₀) - S (t - s₀) (f s₀)‖)
        (Eventually.of_forall fun s => norm_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hmem : t - s ∈ Icc (0 : ℝ) t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have e1 : S (t - s) (f s - f s₀) = S (t - s) (f s) - S (t - s) (f s₀) := by simp
        have e : S (t - s) (f s) - S (t - s₀) (f s₀)
            = S (t - s) (f s - f s₀) + (S (t - s) (f s₀) - S (t - s₀) (f s₀)) := by
          rw [e1]; abel
        rw [e]
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        exact le_trans ((S (t - s)).le_opNorm _)
          (mul_le_mul_of_nonneg_right (hC (t - s) hmem) (norm_nonneg _))
      · have g1 : Tendsto (fun s : ℝ => ‖f s - f s₀‖) (𝓝[Icc 0 t] s₀) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hfx
        have g2 : Tendsto (fun s : ℝ => ‖S (t - s) (f s₀) - S (t - s₀) (f s₀)‖)
            (𝓝[Icc 0 t] s₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hSw
        simpa using (g1.const_mul C).add g2
    exact hlim
  -- The right derivative vanishes.
  have hderiv : ∀ s ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun u : ℝ => S (t - u) (f u)) 0 (Ici s) s := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs.1
    have hst : s < t := hs.2
    have hslope1 : Tendsto (fun u : ℝ => (u - s)⁻¹ • (f u - f s)) (𝓝[>] s) (𝓝 (g s)) := by
      have hderivT := hderivf s hs0
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hderivT
      exact hderivT.congr fun u => slope_def_module _ _ _
    have hgenS : S.HasGeneratorAt (f s) (g s) := hgen s hs0
    have hsub : Tendsto (fun u : ℝ => u - s) (𝓝[>] s) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 (s - s)) :=
          (continuous_sub_right s).tendsto s
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.mpr (Set.mem_Ioi.mp hu)
    have hslope2 : Tendsto (fun u : ℝ => (u - s)⁻¹ • (S (u - s) (f s) - f s)) (𝓝[>] s)
        (𝓝 (g s)) := hgenS.comp hsub
    have hv : Tendsto (fun u : ℝ => (u - s)⁻¹ • (f u - f s)
        - (u - s)⁻¹ • (S (u - s) (f s) - f s)) (𝓝[>] s) (𝓝 0) := by
      simpa using hslope1.sub hslope2
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
    have hzero : Tendsto (fun u : ℝ => S (t - u) ((u - s)⁻¹ • (f u - f s)
        - (u - s)⁻¹ • (S (u - s) (f s) - f s))) (𝓝[>] s) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun u : ℝ => C * ‖(u - s)⁻¹ • (f u - f s)
        - (u - s)⁻¹ • (S (u - s) (f s) - f s)‖)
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
    have hsplit : S (t - s) (f s) = S (t - u) (S (u - s) (f s)) := by
      rw [← S.apply_add htu hus, show t - u + (u - s) = t - s from by ring]
    rw [slope_def_module]
    have e1 : S (t - u) ((u - s)⁻¹ • (f u - f s)
        - (u - s)⁻¹ • (S (u - s) (f s) - f s))
        = (u - s)⁻¹ • (S (t - u) (f u) - S (t - u) (f s))
          - (u - s)⁻¹ • (S (t - u) (S (u - s) (f s)) - S (t - u) (f s)) := by
      have d1 : S (t - u) ((u - s)⁻¹ • (f u - f s))
          = (u - s)⁻¹ • (S (t - u) (f u) - S (t - u) (f s)) := by
        rw [ContinuousLinearMap.map_smul_of_tower]
        congr 1
        simp
      have d2 : S (t - u) ((u - s)⁻¹ • (S (u - s) (f s) - f s))
          = (u - s)⁻¹ • (S (t - u) (S (u - s) (f s)) - S (t - u) (f s)) := by
        rw [ContinuousLinearMap.map_smul_of_tower]
        congr 1
        simp
      have d3 : S (t - u) ((u - s)⁻¹ • (f u - f s)
          - (u - s)⁻¹ • (S (u - s) (f s) - f s))
          = S (t - u) ((u - s)⁻¹ • (f u - f s))
            - S (t - u) ((u - s)⁻¹ • (S (u - s) (f s) - f s)) := by simp
      rw [d3, d1, d2]
    rw [e1, hsplit]
    module
  have hconst := constant_of_has_deriv_right_zero hcont hderiv t (Set.right_mem_Icc.mpr ht)
  simpa using hconst

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]

/-- **A bounded map intertwining the generators intertwines the semigroups.**

If `J : F →L[𝕜] E` sends the graph of the generator of `T` into the graph of the generator of
`S`, then `J ∘ T t = S t ∘ J` for every `t ≥ 0`.  The domain of the generator of `T` is dense
and both sides are bounded, so it suffices to check this on that domain, where
`u ↦ J (T u x)` is a classical solution of the Cauchy problem for `S`. -/
theorem map_apply_eq_of_intertwine {T : C0Semigroup 𝕜 F} {S : C0Semigroup 𝕜 E} (J : F →L[𝕜] E)
    (hJ : ∀ x y : F, T.HasGeneratorAt x y → S.HasGeneratorAt (J x) (J y))
    (x : F) {t : ℝ} (ht : 0 ≤ t) : J (T t x) = S t (J x) := by
  have key : ∀ z ∈ (T.genDomain : Set F), J (T t z) = S t (J z) := by
    rintro z ⟨y, hy⟩
    have hcontf : ContinuousOn (fun u : ℝ => J (T u z)) (Ici 0) :=
      J.continuous.comp_continuousOn (T.continuousOn_apply z)
    have hgen : ∀ s : ℝ, 0 ≤ s → S.HasGeneratorAt (J (T s z)) (J (T s y)) :=
      fun s hs => hJ _ _ (HasGeneratorAt.apply T hy hs)
    have hderivf : ∀ s : ℝ, 0 ≤ s →
        HasDerivWithinAt (fun u : ℝ => J (T u z)) (J (T s y)) (Ici s) s := by
      intro s hs
      have hd := T.hasDerivWithinAt_apply hy hs
      have hJd := ((J.restrictScalars ℝ).hasFDerivAt).comp_hasDerivWithinAt s hd
      simpa [Function.comp_def] using hJd
    have h := eq_apply_of_hasDerivWithinAt (S := S) hcontf hgen hderivf ht
    simpa using h
  have hcont1 : Continuous fun z : F => J (T t z) := J.continuous.comp (T t).continuous
  have hcont2 : Continuous fun z : F => S t (J z) := (S t).continuous.comp J.continuous
  exact congrFun (Continuous.ext_on T.dense_genDomain hcont1 hcont2 key) x

end C0Semigroup
