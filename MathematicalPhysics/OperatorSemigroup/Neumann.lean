/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.LumerPhillips
import Mathlib.Topology.MetricSpace.Contracting

/-!
# One range condition suffices

The Lumer–Phillips hypothesis asks that `lam - (A - ω)` have dense range.  Checking that for
*every* `lam > 0` would be painful; this file shows one `lam` is enough.

The mechanism is a Neumann series.  If `μ - A` is surjective then for `ν` near `μ` the equation
`ν u - A u = z` rearranges to a fixed-point problem `v = z - (ν - μ) R(μ) v`, whose map is a
contraction as soon as `|ν - μ| ‖R(μ)‖ < 1`, i.e. `|ν - μ| < μ - ω`.  Surjectivity therefore
spreads over an interval of radius `μ - ω` around `μ`, and iterating reaches all of `(ω, ∞)`.

The resolvent is used only as a *function* here (via `resFun`), not as a bounded operator, so
none of the bundling in `Resolvent.lean` is needed — and no circularity arises, since that file
assumes the range condition at every `lam`.

## Main results

* `LinearPMap.surjAt_of_surjAt` — surjectivity spreads over `|ν - μ| < μ - ω`.
* `LinearPMap.isMQuasiDissipative_of_dense_quasiRange` — **one range condition suffices**.
-/

open Filter Topology Set
open scoped NNReal

namespace LinearPMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- `μ - A` is surjective onto `E`. -/
def SurjAt (A : E →ₗ.[𝕜] E) (μ : ℝ) : Prop := ∀ z : E, ∃ u : A.domain, μ • (u : E) - A u = z

variable {A : E →ₗ.[𝕜] E} {ω : ℝ}

/-- The solution of the resolvent equation, as a plain function. -/
noncomputable def resFun {μ : ℝ} (hs : A.SurjAt μ) (z : E) : A.domain := (hs z).choose

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
lemma resFun_spec {μ : ℝ} (hs : A.SurjAt μ) (z : E) :
    μ • ((resFun hs z : E)) - A (resFun hs z) = z := (hs z).choose_spec

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
lemma resFun_eq (hA : A.IsQuasiDissipative ω) {μ : ℝ} (hμ : ω < μ) (hs : A.SurjAt μ)
    {z : E} {u : A.domain} (hu : μ • (u : E) - A u = z) : (u : E) = (resFun hs z : E) :=
  LinearPMap.injOn_of_isQuasiDissipative hA hμ (hu.trans (resFun_spec hs z).symm)

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
lemma resFun_sub (hA : A.IsQuasiDissipative ω) {μ : ℝ} (hμ : ω < μ) (hs : A.SurjAt μ) (z w : E) :
    ((resFun hs (z - w) : E)) = (resFun hs z : E) - (resFun hs w : E) := by
  refine (resFun_eq hA hμ hs (u := resFun hs z - resFun hs w) ?_).symm.trans rfl
  have h1 := resFun_spec hs z
  have h2 := resFun_spec hs w
  rw [show ((resFun hs z - resFun hs w : A.domain) : E)
      = (resFun hs z : E) - (resFun hs w : E) from rfl, A.map_sub]
  linear_combination (norm := module) h1 - h2

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
lemma norm_resFun_le (hA : A.IsQuasiDissipative ω) {μ : ℝ} (hμ : ω < μ) (hs : A.SurjAt μ)
    (z : E) : (μ - ω) * ‖(resFun hs z : E)‖ ≤ ‖z‖ := by
  have hb := hA (μ - ω) (by linarith) (resFun hs z)
  rwa [sub_add_cancel, resFun_spec hs z] at hb

omit [IsScalarTower ℝ 𝕜 E] in
/-- **Surjectivity spreads.**  If `μ - A` is surjective then so is `ν - A` for every `ν` with
`|ν - μ| < μ - ω`, by a contraction-mapping argument. -/
theorem surjAt_of_surjAt (hA : A.IsQuasiDissipative ω) {μ : ℝ} (hμ : ω < μ) (hs : A.SurjAt μ)
    {ν : ℝ} (hν : |ν - μ| < μ - ω) : A.SurjAt ν := by
  intro z
  have hlam : (0 : ℝ) < μ - ω := by linarith
  set K : ℝ≥0 := ⟨|ν - μ| / (μ - ω), by positivity⟩ with hKdef
  have hK1 : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    change |ν - μ| / (μ - ω) < 1
    rw [div_lt_one hlam]
    exact hν
  set Ψ : E → E := fun v => z - (ν - μ) • ((resFun hs v : E)) with hΨ
  have hcontr : ContractingWith K Ψ := by
    refine ⟨hK1, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e : Ψ v - Ψ w = -((ν - μ) • ((resFun hs (v - w) : E))) := by
      rw [hΨ, resFun_sub hA hμ hs]
      module
    rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
    have hb := norm_resFun_le hA hμ hs (v - w)
    change |ν - μ| * ‖(resFun hs (v - w) : E)‖ ≤ |ν - μ| / (μ - ω) * ‖v - w‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith [abs_nonneg (ν - μ), norm_nonneg ((resFun hs (v - w) : E))]
  set v := ContractingWith.fixedPoint Ψ hcontr with hv
  have hfix : Ψ v = v := hcontr.fixedPoint_isFixedPt
  refine ⟨resFun hs v, ?_⟩
  have h1 := resFun_spec hs v
  have hsplit : ν • ((resFun hs v : E)) - A (resFun hs v)
      = (μ • ((resFun hs v : E)) - A (resFun hs v)) + (ν - μ) • ((resFun hs v : E)) := by
    module
  rw [hsplit, h1]
  have hfix' : z - (ν - μ) • ((resFun hs v : E)) = v := hfix
  linear_combination (norm := module) -hfix'

omit [IsScalarTower ℝ 𝕜 E] in
/-- **Surjectivity at one point propagates to all of `(ω, ∞)`.**  Iterating
`surjAt_of_surjAt` along `ν_{n+1} = ν_n + (ν_n - ω)/2`, whose distance to `ω` grows like
`(3/2)ⁿ`, reaches every point above `ω`. -/
theorem surjAt_of_lt (hA : A.IsQuasiDissipative ω) {μ : ℝ} (hμ : ω < μ) (hs : A.SurjAt μ)
    {ν : ℝ} (hν : ω < ν) : A.SurjAt ν := by
  have hlam : (0 : ℝ) < μ - ω := by linarith
  set sq : ℕ → ℝ := fun n => ω + (3 / 2 : ℝ) ^ n * (μ - ω) with hsq
  have hsqpos : ∀ n, ω < sq n := by
    intro n
    have hp : (0 : ℝ) < (3 / 2 : ℝ) ^ n := by positivity
    simp only [hsq]
    nlinarith
  have hstep : ∀ n, A.SurjAt (sq n) := by
    intro n
    induction n with
    | zero => simpa [hsq] using hs
    | succ n ih =>
        refine surjAt_of_surjAt hA (hsqpos n) ih ?_
        have e : sq (n + 1) - sq n = (sq n - ω) / 2 := by simp only [hsq]; ring
        rw [e, abs_of_pos (by linarith [hsqpos n])]
        linarith [hsqpos n]
  obtain ⟨n, hn⟩ : ∃ n, ν < sq n := by
    have hgrow : Filter.Tendsto sq Filter.atTop Filter.atTop := by
      simp only [hsq]
      refine Filter.tendsto_atTop_add_const_left _ _ ?_
      exact Filter.Tendsto.atTop_mul_const hlam
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact (hgrow.eventually_gt_atTop ν).exists
  refine surjAt_of_surjAt hA (hsqpos n) (hstep n) ?_
  rw [abs_of_nonpos (by linarith)]
  linarith

omit [IsScalarTower ℝ 𝕜 E] in
/-- **One range condition suffices.**  A closed, densely defined, `ω`-quasi dissipative
operator whose range condition holds at a *single* `lam > 0` is `ω`-m-dissipative — and hence,
by `IsMQuasiDissipative.exists_c0Semigroup`, generates an `ω`-quasi contraction semigroup.

This is the form of Lumer–Phillips one actually applies. -/
theorem isMQuasiDissipative_of_dense_quasiRange (hA : A.IsQuasiDissipative ω)
    (hcl : A.IsClosed) (hdom : Dense (A.domain : Set E))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hr : Dense (A.quasiRange ω lam₀)) :
    A.IsMQuasiDissipative ω := by
  have hs0 : A.SurjAt (lam₀ + ω) := fun z =>
    LinearPMap.exists_of_dense_quasiRange hA hcl hlam₀ hr z
  refine ⟨hA, hcl, hdom, fun lam hlam => ?_⟩
  have hs : A.SurjAt (lam + ω) := surjAt_of_lt hA (by linarith) hs0 (by linarith)
  have huniv : A.quasiRange ω lam = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true, LinearPMap.quasiRange, Set.mem_range]
    exact hs z
  rw [huniv]
  exact dense_univ

/-- **Lumer–Phillips, in the form one applies it.**  A closed, densely defined, `ω`-quasi
dissipative operator with dense range at a single `lam > 0` generates an `ω`-quasi contraction
`C₀`-semigroup, and is exactly its generator. -/
theorem exists_c0Semigroup_of_dense_quasiRange (hA : A.IsQuasiDissipative ω)
    (hcl : A.IsClosed) (hdom : Dense (A.domain : Set E))
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hr : Dense (A.quasiRange ω lam₀)) :
    ∃ T : C0Semigroup 𝕜 E, T.IsQuasiContraction ω ∧ T.generator = A :=
  (isMQuasiDissipative_of_dense_quasiRange hA hcl hdom hlam₀ hr).exists_c0Semigroup

end LinearPMap
