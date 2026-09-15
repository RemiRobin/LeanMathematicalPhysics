/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Defs
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Exponential boundedness of a `C₀`-semigroup

Strong continuity at `0` is a pointwise assumption, but it forces a *uniform* bound:
every `C₀`-semigroup satisfies `‖T t‖ ≤ M * exp (w * t)` for some constants.  This is the
first nontrivial theorem of the subject, and everything else rests on it.

The proof is the classical one.  Uniform boundedness (Banach–Steinhaus) upgrades "each orbit
converges, hence is bounded" to "the operator norms are bounded on a small interval `[0, δ]`";
the semigroup law then propagates that bound to all of `[0, ∞)` at the cost of an exponential.

## Main results

* `C0Semigroup.exists_bound_near_zero`
* `C0Semigroup.exists_exp_bound`
-/

open Filter Topology Set

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] (T : C0Semigroup 𝕜 E)

/-- A `C₀`-semigroup is uniformly bounded on some interval `[0, δ]` with `δ > 0`. -/
theorem exists_bound_near_zero :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) δ, ‖T t‖ ≤ M := by
  by_contra hcon
  push Not at hcon
  -- If no such interval exists, pick `t n ∈ [0, 1/(n+1)]` with `‖T (t n)‖ > n`.
  choose t ht hTt using fun n : ℕ => hcon (1 / (n + 1)) (by positivity) (n : ℝ)
  -- The times `t n` tend to `0` from the right.
  have htend : Tendsto t atTop (𝓝[≥] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (ht n).1⟩
    exact squeeze_zero (fun n => (ht n).1) (fun n => (ht n).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- Each orbit converges, hence is bounded: the hypothesis of Banach–Steinhaus.
  have hptwise : ∀ x : E, ∃ C : ℝ, ∀ n : ℕ, ‖T (t n) x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := (((T.tendsto_zero x).comp htend).norm).bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  -- Banach–Steinhaus contradicts `‖T (t n)‖ > n`.
  obtain ⟨C, hC⟩ := banach_steinhaus hptwise
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact absurd (hC n) (by linarith [hTt n])

/-- **Every `C₀`-semigroup is exponentially bounded**: there are `M ≥ 1` and `w : ℝ` with
`‖T t‖ ≤ M * exp (w * t)` for every `t ≥ 0`. -/
theorem exists_exp_bound :
    ∃ M w : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ M * Real.exp (w * t) := by
  obtain ⟨δ, hδ, M₀, hM₀⟩ := T.exists_bound_near_zero
  set M : ℝ := max M₀ 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hbound : ∀ s ∈ Icc (0 : ℝ) δ, ‖T s‖ ≤ M := fun s hs => (hM₀ s hs).trans (le_max_left _ _)
  -- `‖T δ ^ n‖ ≤ M ^ n`, by induction.
  have hpow : ∀ n : ℕ, ‖(T δ) ^ n‖ ≤ M ^ n := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
        calc ‖(T δ) ^ (n + 1)‖ = ‖(T δ) ^ n * T δ‖ := by rw [pow_succ]
          _ ≤ ‖(T δ) ^ n‖ * ‖T δ‖ := norm_mul_le _ _
          _ ≤ M ^ n * M :=
              mul_le_mul ih (hbound δ ⟨hδ.le, le_refl δ⟩) (norm_nonneg _) (pow_nonneg hMpos.le n)
          _ = M ^ (n + 1) := (pow_succ M n).symm
  refine ⟨M, Real.log M / δ, hM1, fun t ht => ?_⟩
  -- Write `t = n * δ + r` with `n = ⌊t / δ⌋` and `r ∈ [0, δ]`.
  set n : ℕ := ⌊t / δ⌋₊ with hn
  have hfloor_le : (n : ℝ) ≤ t / δ := Nat.floor_le (by positivity)
  have hlt_floor : t / δ < n + 1 := Nat.lt_floor_add_one _
  have hnδ : (n : ℝ) * δ ≤ t := by
    have := mul_le_mul_of_nonneg_right hfloor_le hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  have hr : t - (n : ℝ) * δ ∈ Icc (0 : ℝ) δ := by
    refine ⟨by linarith, ?_⟩
    have := mul_lt_mul_of_pos_right hlt_floor hδ
    rw [div_mul_cancel₀ _ hδ.ne'] at this
    linarith
  -- Split the semigroup and bound each factor.
  have hsplit : T t = (T δ) ^ n * T (t - (n : ℝ) * δ) := by
    have hts : t = (n : ℝ) * δ + (t - (n : ℝ) * δ) := by ring
    rw [hts, T.map_add_mul (mul_nonneg (Nat.cast_nonneg n) hδ.le) hr.1,
      T.map_pow hδ.le n, add_sub_cancel_left]
  -- `M ^ n ≤ exp (w * t)`, because `n ≤ t / δ` and `log M ≥ 0`.
  have hMn : M ^ n ≤ Real.exp (Real.log M / δ * t) := by
    have hexp : M ^ n = Real.exp ((n : ℝ) * Real.log M) := by
      rw [Real.exp_nat_mul, Real.exp_log hMpos]
    rw [hexp]
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) * Real.log M ≤ (t / δ) * Real.log M :=
      mul_le_mul_of_nonneg_right hfloor_le hlog
    calc (n : ℝ) * Real.log M ≤ (t / δ) * Real.log M := this
      _ = Real.log M / δ * t := by ring
  calc ‖T t‖ = ‖(T δ) ^ n * T (t - (n : ℝ) * δ)‖ := by rw [hsplit]
    _ ≤ ‖(T δ) ^ n‖ * ‖T (t - (n : ℝ) * δ)‖ := norm_mul_le _ _
    _ ≤ M ^ n * M :=
        mul_le_mul (hpow n) (hbound _ hr) (norm_nonneg _) (pow_nonneg hMpos.le n)
    _ ≤ Real.exp (Real.log M / δ * t) * M := mul_le_mul_of_nonneg_right hMn hMpos.le
    _ = M * Real.exp (Real.log M / δ * t) := mul_comm _ _

/-- A `C₀`-semigroup is uniformly bounded on every compact time interval `[0, b]`. -/
theorem exists_bound_Icc (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) b, ‖T t‖ ≤ C := by
  obtain ⟨M, w, hM1, hMw⟩ := T.exists_exp_bound
  have hM0 : (0 : ℝ) ≤ M := by linarith
  refine ⟨M * Real.exp (|w| * max b 0), by positivity, fun t ht => ?_⟩
  have h1 : w * t ≤ |w| * t := mul_le_mul_of_nonneg_right (le_abs_self w) ht.1
  have h2 : |w| * t ≤ |w| * max b 0 :=
    mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left b 0)) (abs_nonneg w)
  exact (hMw t ht.1).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h1.trans h2)) hM0)

/-- **Strong continuity propagates**: continuity of the orbits at `0` forces every orbit
`t ↦ T t x` to be continuous on all of `[0, ∞)`.

The key estimate is that on both sides of a time `t₀`, the increment is controlled by the
increment at `0`: `‖T t x - T t₀ x‖ ≤ C * ‖T |t - t₀| x - x‖`, where `C` bounds the semigroup
on `[0, t₀]`. -/
theorem continuousOn_apply (x : E) : ContinuousOn (fun t : ℝ => T t x) (Ici 0) := by
  intro t₀ ht₀
  have ht₀' : (0 : ℝ) ≤ t₀ := ht₀
  obtain ⟨C, hC0, hC⟩ := T.exists_bound_Icc t₀
  -- The two-sided estimate.
  have key : ∀ t : ℝ, 0 ≤ t → ‖T t x - T t₀ x‖ ≤ C * ‖T |t - t₀| x - x‖ := by
    intro t ht
    rcases le_total t₀ t with h | h
    · have habs : |t - t₀| = t - t₀ := abs_of_nonneg (by linarith)
      have hsplit : T t x = T t₀ (T (t - t₀) x) := by
        conv_lhs => rw [show t = t₀ + (t - t₀) by ring]
        rw [T.apply_add ht₀' (by linarith)]
      rw [habs, hsplit, ← map_sub]
      exact ((T t₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC t₀ ⟨ht₀', le_refl t₀⟩) (norm_nonneg _))
    · have habs : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (by linarith)]; ring
      have hsplit : T t₀ x = T t (T (t₀ - t) x) := by
        conv_lhs => rw [show t₀ = t + (t₀ - t) by ring]
        rw [T.apply_add ht (by linarith)]
      rw [habs, ← norm_neg, neg_sub, hsplit, ← map_sub]
      exact ((T t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC t ⟨ht, h⟩) (norm_nonneg _))
  -- Now an `ε`-`δ` argument, feeding on strong continuity at `0`.
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0 := T.tendsto_zero x
  rw [Metric.tendsto_nhdsWithin_nhds] at h0
  obtain ⟨η, hη, hηb⟩ := h0 (ε / (C + 1)) (by positivity)
  refine ⟨η, hη, fun {t} ht hdist => ?_⟩
  have ht' : (0 : ℝ) ≤ t := ht
  have habs0 : |t - t₀| ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (abs_nonneg _)
  have hd : dist |t - t₀| 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_abs, ← Real.dist_eq]
    exact hdist
  have hsmall : ‖T |t - t₀| x - x‖ < ε / (C + 1) := by
    have := hηb habs0 hd
    rwa [dist_eq_norm] at this
  rw [dist_eq_norm]
  calc ‖T t x - T t₀ x‖ ≤ C * ‖T |t - t₀| x - x‖ := key t ht'
    _ ≤ C * (ε / (C + 1)) := by
        exact mul_le_mul_of_nonneg_left hsmall.le hC0
    _ < ε := by
        rw [mul_div_assoc'] at *
        rw [div_lt_iff₀ (by linarith)]
        nlinarith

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
