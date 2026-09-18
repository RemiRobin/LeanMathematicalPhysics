/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A compact operator turns strong convergence into norm convergence

If `‖A i‖ ≤ 1` and `A i u → 0` for every `u` in a closed set `E` containing the range of a
compact operator `C`, then `‖A i ∘L C‖ → 0`.  The proof is the usual finite `ε`-net of
`C '' closedBall 0 1`, whose centres may be chosen inside the (closed) set `E`.

This is a general fact about compact operators on a Banach space; it would fit in Mathlib
next to `IsCompactOperator`.
-/

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Strong convergence to `0`, composed with a compact operator, is norm convergence.** -/
theorem tendsto_opNorm_comp_of_isCompactOperator {ι : Type*} {l : Filter ι}
    {A : ι → H →L[ℂ] H} {C : H →L[ℂ] H} {E : Set H} (hEclosed : IsClosed E)
    (hCE : ∀ u : H, C u ∈ E) (hC : IsCompactOperator C) (hbd : ∀ᶠ i in l, ‖A i‖ ≤ 1)
    (hstrong : ∀ u ∈ E, Tendsto (fun i => A i u) l (𝓝 0)) :
    Tendsto (fun i => ‖A i ∘L C‖) l (𝓝 0) := by
  have hKcpt : IsCompact (closure (⇑C '' Metric.closedBall 0 1)) :=
    hC.isCompact_closure_image_closedBall 1
  set K := closure (⇑C '' Metric.closedBall 0 1) with hK
  have hKE : K ⊆ E := by
    refine hEclosed.closure_subset_iff.mpr ?_
    rintro _ ⟨u, -, rfl⟩
    exact hCE u
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  -- a finite `η`-net of `K` with centres in `K`
  obtain ⟨t, htK, htfin, htcover⟩ :
      ∃ t ⊆ K, t.Finite ∧ K ⊆ ⋃ y ∈ t, Metric.ball y η :=
    hKcpt.elim_finite_subcover_image (b := K) (c := fun y => Metric.ball y η)
      (fun _ _ => Metric.isOpen_ball) (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hη0))
  have hev : ∀ᶠ i in l, ∀ y ∈ t, ‖A i y‖ < η := by
    refine (htfin.eventually_all).2 fun y hy => ?_
    have h := hstrong y (hKE (htK hy))
    rw [NormedAddGroup.tendsto_nhds_zero] at h
    exact h η hη0
  filter_upwards [hev, hbd] with i hi hbdi
  have key : ∀ x : H, ‖A i (C x)‖ ≤ (2 * η) * ‖x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨x', hnx', hxx⟩ : ∃ x' : H, ‖x'‖ = 1 ∧ x = (‖x‖ : ℂ) • x' := by
      refine ⟨(‖x‖⁻¹ : ℂ) • x, ?_, ?_⟩
      · rw [norm_smul]
        simp [inv_mul_cancel₀ hx0.ne']
      · rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hx0.ne', Complex.ofReal_one, one_smul]
    have hmem : C x' ∈ K := subset_closure ⟨x', by simp [hnx'], rfl⟩
    obtain ⟨y, hy, hylt⟩ : ∃ y ∈ t, C x' ∈ Metric.ball y η := by simpa using htcover hmem
    have hdist : ‖C x' - y‖ < η := by simpa [dist_eq_norm] using hylt
    have h1 : ‖A i (C x' - y)‖ ≤ η := by
      refine ((A i).le_opNorm _).trans ?_
      nlinarith [hbdi, norm_nonneg (C x' - y), norm_nonneg (A i)]
    have h2 : ‖A i (C x')‖ ≤ 2 * η := by
      have heq : A i (C x') = A i (C x' - y) + A i y := by rw [← map_add]; congr 1; abel
      rw [heq]
      have := hi y hy
      linarith [norm_add_le (A i (C x' - y)) (A i y)]
    calc ‖A i (C x)‖ = ‖x‖ * ‖A i (C x')‖ := by
          conv_lhs => rw [hxx]
          simp [norm_smul]
      _ ≤ ‖x‖ * (2 * η) := by gcongr
      _ = 2 * η * ‖x‖ := by ring
  have hle : ‖A i ∘L C‖ ≤ 2 * η :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) key
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc ‖A i ∘L C‖ ≤ 2 * η := hle
    _ < ε := by rw [hη]; linarith
