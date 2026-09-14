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

This is exactly the hypothesis of the Lumer–Phillips theorem.  Requiring dense range for
*every* `lam` rather than for one is a temporary convenience: `dense_quasiRange_of_dense_quasiRange`
(still open) says one suffices. -/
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

end IsMQuasiDissipative

end LinearPMap
