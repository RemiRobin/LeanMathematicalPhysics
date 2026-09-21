/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Dissipative

/-!
# The resolvent of an m-dissipative operator

`MathematicalPhysics.OperatorSemigroup.Dissipative` shows that for a closed, `ω`-quasi
dissipative operator with dense range, `μ - A` is a bijection from `D(A)` onto `E` for every
`μ > ω`, with `(μ - ω) ‖u‖ ≤ ‖(μ - A) u‖`.  Here that inverse is packaged as an honest
bounded operator

`R(μ) : E →L[𝕜] E`,   `‖R(μ)‖ ≤ (μ - ω)⁻¹`,

which is the object the Hille–Yosida machinery actually manipulates: the Yosida approximation
is `A_μ = μ² R(μ) - μ`, and the semigroup is built as `lim_{μ → ∞} exp(t A_μ)`.

## Main definitions

* `LinearPMap.IsMQuasiDissipative` — the standing hypothesis of Lumer–Phillips, bundled.
* `LinearPMap.IsMQuasiDissipative.resolvent` — `R(μ) : E →L[𝕜] E`.

## Main results

* `resolvent_apply_mem`, `sub_resolvent` — `R(μ) z ∈ D(A)` and `μ R(μ) z - A (R(μ) z) = z`.
* `norm_resolvent_le` — `‖R(μ)‖ ≤ (μ - ω)⁻¹`.
-/

open Filter Topology Set

namespace LinearPMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- `A` is **`ω`-m-dissipative**: closed, densely defined, `ω`-quasi dissipative, and
`lam - (A - ω)` has dense range for every `lam > 0`.

This uses the densely-defined convention. In general Banach spaces, m-dissipativity
(dissipativity and surjectivity of a positive resolvent shift) need not imply a dense
domain; `denseDomain` is an additional restriction here, appropriate for C₀ generation.
Requiring dense range for
*every* `lam` rather than for one is a convenience only:
`Neumann.isMQuasiDissipative_of_dense_quasiRange` discharges it from a single `lam`, so nothing
is lost by assuming the stronger form here. -/
structure IsMQuasiDissipative (ω : ℝ) (A : E →ₗ.[𝕜] E) : Prop where
  /-- `A` is `ω`-quasi dissipative. -/
  quasiDissipative : A.IsQuasiDissipative ω
  /-- `A` is closed. -/
  isClosed : A.IsClosed
  /-- `A` is densely defined. -/
  denseDomain : Dense (A.domain : Set E)
  /-- The range condition, for every positive shift. -/
  denseRange : ∀ lam : ℝ, 0 < lam → Dense (A.quasiRange ω lam)

namespace IsMQuasiDissipative

variable {A : E →ₗ.[𝕜] E} {ω : ℝ} (h : IsMQuasiDissipative ω A) {μ : ℝ} (hμ : ω < μ)

omit [IsScalarTower ℝ 𝕜 E] in
include h hμ in
/-- For `μ > ω` the resolvent equation `μ u - A u = z` has exactly one solution. -/
theorem existsUnique_eq (z : E) : ∃! u : A.domain, μ • (u : E) - A u = z := by
  have hlam : 0 < μ - ω := by linarith
  have key := LinearPMap.existsUnique_resolvent h.quasiDissipative h.isClosed hlam
    (h.denseRange _ hlam) z
  rwa [show μ - ω + ω = μ from by ring] at key

include h hμ in
/-- The solution of the resolvent equation, as an element of the domain. -/
noncomputable def resolventDom (z : E) : A.domain := (h.existsUnique_eq hμ z).exists.choose

omit [IsScalarTower ℝ 𝕜 E] in
lemma resolventDom_spec (z : E) :
    μ • ((h.resolventDom hμ z : E)) - A (h.resolventDom hμ z) = z :=
  (h.existsUnique_eq hμ z).exists.choose_spec

omit [IsScalarTower ℝ 𝕜 E] in
/-- Anything solving the resolvent equation *is* the resolvent. -/
lemma resolventDom_eq {z : E} {u : A.domain} (hu : μ • (u : E) - A u = z) :
    u = h.resolventDom hμ z :=
  (h.existsUnique_eq hμ z).unique hu (h.resolventDom_spec hμ z)

omit [IsScalarTower ℝ 𝕜 E] in
lemma resolventDom_add (z w : E) :
    h.resolventDom hμ (z + w) = h.resolventDom hμ z + h.resolventDom hμ w := by
  refine (h.resolventDom_eq hμ ?_).symm
  have hz := h.resolventDom_spec hμ z
  have hw := h.resolventDom_spec hμ w
  rw [show ((h.resolventDom hμ z + h.resolventDom hμ w : A.domain) : E)
      = (h.resolventDom hμ z : E) + (h.resolventDom hμ w : E) from rfl, A.map_add, smul_add]
  linear_combination (norm := module) hz + hw

lemma resolventDom_smul (c : 𝕜) (z : E) :
    h.resolventDom hμ (c • z) = c • h.resolventDom hμ z := by
  refine (h.resolventDom_eq hμ ?_).symm
  have hz := h.resolventDom_spec hμ z
  rw [show ((c • h.resolventDom hμ z : A.domain) : E) = c • (h.resolventDom hμ z : E) from rfl,
    A.map_smul, smul_comm, ← smul_sub, hz]

omit [IsScalarTower ℝ 𝕜 E] in
lemma norm_resolventDom_le (z : E) : (μ - ω) * ‖(h.resolventDom hμ z : E)‖ ≤ ‖z‖ := by
  have hlam : (0 : ℝ) < μ - ω := by linarith
  have hspec : (μ - ω + ω) • ((h.resolventDom hμ z : E)) - A (h.resolventDom hμ z) = z := by
    rw [show μ - ω + ω = μ from by ring]
    exact h.resolventDom_spec hμ z
  exact LinearPMap.norm_le_of_resolvent h.quasiDissipative hlam hspec

include h hμ in
/-- The **resolvent** `R(μ) = (μ - A)⁻¹`, as a bounded operator on `E`. -/
noncomputable def resolvent : E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun z => (h.resolventDom hμ z : E)
      map_add' := fun z w => by rw [h.resolventDom_add hμ]; rfl
      map_smul' := fun c z => by rw [h.resolventDom_smul hμ]; rfl }
    (μ - ω)⁻¹ (fun z => by
      have hlam : (0 : ℝ) < μ - ω := by linarith
      have hb := h.norm_resolventDom_le hμ z
      change ‖(h.resolventDom hμ z : E)‖ ≤ (μ - ω)⁻¹ * ‖z‖
      rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
      exact hb)

@[simp] lemma resolvent_apply (z : E) : h.resolvent hμ z = (h.resolventDom hμ z : E) := rfl

/-- The resolvent lands in the domain of `A`. -/
lemma resolvent_apply_mem (z : E) : h.resolvent hμ z ∈ A.domain := (h.resolventDom hμ z).2

/-- `R(μ)` really inverts `μ - A`. -/
lemma sub_resolvent (z : E) :
    μ • (h.resolvent hμ z) - A (h.resolventDom hμ z) = z := h.resolventDom_spec hμ z

/-- **`‖R(μ)‖ ≤ (μ - ω)⁻¹`.**  This is the Hille–Yosida resolvent estimate. -/
lemma norm_resolvent_le : ‖h.resolvent hμ‖ ≤ (μ - ω)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### The resolvent approximates the identity

`μ R(μ) → 1` strongly as `μ → ∞`.  On the domain this is quantitative and elementary; the
general case then follows by density, since `‖μ R(μ)‖ ≤ μ/(μ - ω)` stays bounded.
-/

/-- **The resolvent commutes past `A`**: for `x` in the domain, `μ R(μ) x - x = R(μ) (A x)`. -/
lemma smul_resolvent_sub (x : A.domain) :
    μ • h.resolvent hμ (x : E) - (x : E) = h.resolvent hμ (A x) := by
  have hspec : μ • ((h.resolventDom hμ (x : E) : E)) - A (h.resolventDom hμ (x : E)) = (x : E) :=
    h.resolventDom_spec hμ (x : E)
  have hw : ((μ : 𝕜) • h.resolventDom hμ (x : E) - x : A.domain)
      = h.resolventDom hμ (A x) := by
    refine h.resolventDom_eq hμ ?_
    rw [show ((((μ : 𝕜) • h.resolventDom hμ (x : E) - x : A.domain)) : E)
        = (μ : 𝕜) • ((h.resolventDom hμ (x : E) : E)) - (x : E) from rfl,
      A.map_sub, A.map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have e : μ • (μ • ((h.resolventDom hμ (x : E) : E)) - (x : E))
          - (μ • A (h.resolventDom hμ (x : E)) - A x)
        = μ • (μ • ((h.resolventDom hμ (x : E) : E)) - A (h.resolventDom hμ (x : E)))
          - μ • (x : E) + A x := by module
    rw [e, hspec]
    module
  have := congrArg (fun v : A.domain => (v : E)) hw
  simpa using this

/-- **`μ R(μ) x → x` on the domain**, quantitatively: the error is at most `‖A x‖/(μ - ω)`. -/
theorem norm_smul_resolvent_sub_le (x : A.domain) :
    ‖μ • h.resolvent hμ (x : E) - (x : E)‖ ≤ (μ - ω)⁻¹ * ‖A x‖ := by
  rw [h.smul_resolvent_sub hμ x]
  calc ‖h.resolvent hμ (A x)‖ ≤ ‖h.resolvent hμ‖ * ‖A x‖ := (h.resolvent hμ).le_opNorm _
    _ ≤ (μ - ω)⁻¹ * ‖A x‖ :=
        mul_le_mul_of_nonneg_right (h.norm_resolvent_le hμ) (norm_nonneg _)

/-! ### The resolvent as a total function of `μ`

`resolvent` depends on the proof `hμ : ω < μ`, so `fun μ => resolvent hμ` is not a function of
`μ` and no `Tendsto` statement can mention it.  `res` is the same operator extended by `0` to
`μ ≤ ω`, which fixes that.
-/

include h in
/-- The resolvent as a total function of `μ`, junk (zero) below `ω`. -/
noncomputable def res (μ : ℝ) : E →L[𝕜] E := if hμ : ω < μ then h.resolvent hμ else 0

lemma res_of_lt {μ : ℝ} (hμ : ω < μ) : h.res μ = h.resolvent hμ := dif_pos hμ

lemma norm_res_le {μ : ℝ} (hμ : ω < μ) : ‖h.res μ‖ ≤ (μ - ω)⁻¹ := by
  rw [h.res_of_lt hμ]; exact h.norm_resolvent_le hμ

lemma norm_res_apply_le {μ : ℝ} (hμ : ω < μ) (z : E) :
    ‖h.res μ z‖ ≤ (μ - ω)⁻¹ * ‖z‖ := by
  rw [h.res_of_lt hμ]
  exact le_trans ((h.resolvent hμ).le_opNorm z)
    (mul_le_mul_of_nonneg_right (h.norm_resolvent_le hμ) (norm_nonneg _))

/-- The uniform bound `‖μ R(μ)‖ ≤ 2` once `μ` is past `ω + |ω|`.  This is what lets the
convergence `μ R(μ) → 1` be extended from the domain to all of `E`. -/
lemma norm_smul_res_le {μ : ℝ} (hμ : ω < μ) (hω : ω + |ω| ≤ μ) (z : E) :
    ‖μ • h.res μ z‖ ≤ 2 * ‖z‖ := by
  have hlam : (0 : ℝ) < μ - ω := by linarith
  have hμnn : (0 : ℝ) ≤ μ := by cases abs_cases ω <;> linarith
  have h1 := h.norm_res_apply_le hμ z
  have h2 : μ * (μ - ω)⁻¹ ≤ 2 := by
    rw [mul_inv_le_iff₀ hlam]
    cases abs_cases ω <;> linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμnn]
  calc μ * ‖h.res μ z‖ ≤ μ * ((μ - ω)⁻¹ * ‖z‖) :=
        mul_le_mul_of_nonneg_left h1 hμnn
    _ = (μ * (μ - ω)⁻¹) * ‖z‖ := by ring
    _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **`μ R(μ) z → z` for every `z`**, by density of the domain and the uniform bound. -/
theorem tendsto_smul_res (z : E) :
    Filter.Tendsto (fun μ : ℝ => μ • h.res μ z) Filter.atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Approximate `z` from the domain.
  obtain ⟨x, hx⟩ : ∃ x : A.domain, ‖(x : E) - z‖ < ε / 4 := by
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp (h.denseDomain z) (ε / 4) (by positivity)
    exact ⟨⟨w, hw⟩, by rw [← dist_eq_norm, dist_comm]; exact hwd⟩
  refine ⟨max (ω + |ω| + 1) (ω + 1 + 4 * (‖A x‖ + 1) / ε), fun μ hμM => ?_⟩
  have hM1 : ω + |ω| + 1 ≤ μ := le_trans (le_max_left _ _) hμM
  have hM2 : ω + 1 + 4 * (‖A x‖ + 1) / ε ≤ μ := le_trans (le_max_right _ _) hμM
  have hμω : ω < μ := by cases abs_cases ω <;> linarith
  have hlam : (0 : ℝ) < μ - ω := by linarith
  -- Split into three pieces.
  have hsplit : μ • h.res μ z - z
      = μ • h.res μ (z - (x : E)) + (μ • h.res μ (x : E) - (x : E)) + ((x : E) - z) := by
    have hms : h.res μ (z - (x : E)) = h.res μ z - h.res μ (x : E) := by simp
    rw [hms, smul_sub]
    abel
  have hb1 : ‖μ • h.res μ (z - (x : E))‖ ≤ 2 * ‖z - (x : E)‖ :=
    h.norm_smul_res_le hμω (by linarith) _
  have hb2 : ‖μ • h.res μ (x : E) - (x : E)‖ ≤ (μ - ω)⁻¹ * ‖A x‖ := by
    rw [h.res_of_lt hμω]
    exact h.norm_smul_resolvent_sub_le hμω x
  have hzx : ‖z - (x : E)‖ < ε / 4 := by rwa [← norm_neg, neg_sub]
  have hb3 : (μ - ω)⁻¹ * ‖A x‖ < ε / 4 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hlam]
    have hpos : (0 : ℝ) < ε := hε
    have : 4 * (‖A x‖ + 1) / ε ≤ μ - ω := by linarith
    rw [div_le_iff₀ hpos] at this
    nlinarith [norm_nonneg (A x)]
  rw [dist_eq_norm, hsplit]
  calc ‖μ • h.res μ (z - (x : E)) + (μ • h.res μ (x : E) - (x : E)) + ((x : E) - z)‖
      ≤ ‖μ • h.res μ (z - (x : E))‖ + ‖μ • h.res μ (x : E) - (x : E)‖ + ‖(x : E) - z‖ :=
        le_trans (norm_add_le _ _) (by gcongr; exact norm_add_le _ _)
    _ < ε := by
        have := hb1; have := hb2; have := hb3; have := hzx; have := hx
        linarith

/-! ### The first resolvent identity -/

/-- `R(μ)` is a left inverse of `μ - A` on the domain. -/
lemma resolvent_apply_sub {μ : ℝ} (hμ : ω < μ) (u : A.domain) :
    h.res μ (μ • (u : E) - A u) = (u : E) := by
  rw [h.res_of_lt hμ, h.resolvent_apply]
  exact congrArg (fun v : A.domain => (v : E))
    (h.resolventDom_eq hμ (z := μ • (u : E) - A u) rfl).symm

/-- **The first resolvent identity** `R(μ) - R(ν) = (ν - μ) R(μ) R(ν)`. -/
theorem res_sub_res {μ ν : ℝ} (hμ : ω < μ) (hν : ω < ν) (z : E) :
    h.res μ z - h.res ν z = (ν - μ) • h.res μ (h.res ν z) := by
  set u : A.domain := h.resolventDom hν z with hu
  have hspec : ν • (u : E) - A u = z := h.resolventDom_spec hν z
  have hres : h.res ν z = (u : E) := by rw [h.res_of_lt hν, h.resolvent_apply]
  -- Decompose `z` so that `R μ` can be applied to a resolvent equation for `μ`.
  have hz : z = (μ • (u : E) - A u) + (ν - μ) • (u : E) := by
    rw [← hspec]; module
  have hadd : h.res μ z = (u : E) + (ν - μ) • h.res μ (u : E) := by
    conv_lhs => rw [hz]
    have e : h.res μ ((μ • (u : E) - A u) + (ν - μ) • (u : E))
        = h.res μ (μ • (u : E) - A u) + h.res μ ((ν - μ) • (u : E)) := by simp
    rw [e, h.resolvent_apply_sub hμ u, ContinuousLinearMap.map_smul_of_tower]
  rw [hadd, hres]
  abel

/-- Resolvents at different points commute. -/
theorem commute_res {μ ν : ℝ} (hμ : ω < μ) (hν : ω < ν) :
    Commute (h.res μ) (h.res ν) := by
  rcases eq_or_ne μ ν with rfl | hne
  · exact Commute.refl _
  · have hsub : (ν - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine ContinuousLinearMap.ext fun z => ?_
    have e1 := h.res_sub_res hμ hν z
    have e2 := h.res_sub_res hν hμ z
    have key : (ν - μ) • h.res μ (h.res ν z) = (ν - μ) • h.res ν (h.res μ z) := by
      rw [← e1, show (ν - μ) = -(μ - ν) by ring, neg_smul, ← e2]
      abel
    have := smul_right_injective E hsub key
    exact this

/-! ### The Yosida approximation -/

include h in
/-- The **Yosida approximation** `A_μ = μ² R(μ) - μ`, a *bounded* operator which converges
strongly to `A` on the domain.  The whole point is that `exp(t A_μ)` makes sense. -/
noncomputable def yosida (μ : ℝ) : E →L[𝕜] E :=
  μ • (μ • h.res μ - 1)

lemma yosida_apply (μ : ℝ) (z : E) : h.yosida μ z = μ • (μ • h.res μ z - z) := by
  simp [yosida]

/-- On the domain the Yosida approximation is `A_μ x = μ R(μ) (A x)`. -/
lemma yosida_apply_dom {μ : ℝ} (hμ : ω < μ) (x : A.domain) :
    h.yosida μ (x : E) = μ • h.res μ (A x) := by
  rw [h.yosida_apply, h.res_of_lt hμ, h.smul_resolvent_sub hμ x]

/-- **`A_μ x → A x` as `μ → ∞`**, for `x` in the domain.  This is the sense in which the
bounded operators `A_μ` approximate the unbounded `A`. -/
theorem tendsto_yosida (x : A.domain) :
    Filter.Tendsto (fun μ : ℝ => h.yosida μ (x : E)) Filter.atTop (𝓝 (A x)) := by
  refine (h.tendsto_smul_res (A x)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop ω] with μ hμ
  exact (h.yosida_apply_dom hμ x).symm

/-- **The Yosida approximations at different points commute.**  This is what allows the
interpolation `s ↦ exp(s A_μ) exp((t-s) A_ν)` to be differentiated. -/
theorem commute_yosida {μ ν : ℝ} (hμ : ω < μ) (hν : ω < ν) :
    Commute (h.yosida μ) (h.yosida ν) := by
  have hc : Commute (μ • h.res μ) (ν • h.res ν) :=
    ((h.commute_res hμ hν).smul_left μ).smul_right ν
  have h1 : Commute (μ • h.res μ - 1) (ν • h.res ν - 1) :=
    (hc.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  exact (h1.smul_left μ).smul_right ν

end IsMQuasiDissipative

end LinearPMap
