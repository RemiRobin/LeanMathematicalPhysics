/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Small general-purpose analysis lemmas

A holding place for statements that use nothing of this library and would fit in Mathlib as
they stand.  Everything here is about a complex inner-product space.

## Main results

* `abs_re_inner_le` — `|Re ⟪x, y⟫| ≤ ‖x‖ ‖y‖`, the real form of Cauchy–Schwarz.
* `two_abs_re_inner_le` — the weighted ("Peter–Paul") form `2 |Re ⟪x, y⟫| ≤ t ‖x‖² + t⁻¹ ‖y‖²`.
* `inner_star_apply` — `⟪u, A⋆ x⟫ = ⟪A u, x⟫` for a bounded operator.
* `HilbertBasis.hasSum_inner_repr` — Parseval, `⟪x, y⟫ = ∑ conj xₙ · yₙ`.
* `exists_continuousLinearMap_of_dense_injective` — a densely defined bounded linear map
  extends to a bounded operator.
* `gronwall_le` — the elementary Gronwall inequality `g' ≤ c₁ - c₂ g`.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The basic Cauchy–Schwarz bound for the real part of an inner product. -/
theorem abs_re_inner_le (x y : E) : |(inner ℂ x y : ℂ).re| ≤ ‖x‖ * ‖y‖ :=
  le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) x y)

/-- Cauchy–Schwarz with a weight: `2|Re⟪x,y⟫| ≤ t‖x‖² + t⁻¹‖y‖²` for every `t > 0`. -/
theorem two_abs_re_inner_le (x y : E) {t : ℝ} (ht : 0 < t) :
    2 * |(inner ℂ x y : ℂ).re| ≤ t * ‖x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by
  have h := abs_re_inner_le x y
  have h0 : 0 ≤ t * (‖x‖ - t⁻¹ * ‖y‖) ^ 2 := by positivity
  have hexp : t * (‖x‖ - t⁻¹ * ‖y‖) ^ 2
      = t * ‖x‖ ^ 2 - 2 * (‖x‖ * ‖y‖) + t⁻¹ * ‖y‖ ^ 2 := by
    field_simp
    ring
  linarith [h, h0, hexp]

/-- `⟪u, A⋆ x⟫ = ⟪A u, x⟫`. -/
theorem inner_star_apply [CompleteSpace E] (A : E →L[ℂ] E) (u x : E) :
    (inner ℂ u (star A x) : ℂ) = inner ℂ (A u) x := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **Parseval**: `⟪x, y⟫ = ∑ᵢ conj (xᵢ) · yᵢ` in the coordinates of a Hilbert basis. -/
theorem HilbertBasis.hasSum_inner_repr [CompleteSpace E] {ι : Type*} (c : HilbertBasis ι ℂ E)
    (x y : E) :
    HasSum (fun i => (starRingEnd ℂ) (c.repr x i) * c.repr y i) (inner ℂ x y) := by
  have heq : (fun i => inner ℂ x (c i) * inner ℂ (c i) y)
      = fun i => (starRingEnd ℂ) (c.repr x i) * c.repr y i := by
    funext i
    rw [c.repr_apply_apply x i, c.repr_apply_apply y i, inner_conj_symm]
  rw [← heq]
  exact c.hasSum_inner_mul_inner x y

/-- **A densely defined bounded linear map extends to a bounded operator.**

If `e : G →ₗ[𝕜] E` is injective with dense range and `f : G →ₗ[𝕜] F` satisfies
`‖f z‖ ≤ c ‖e z‖`, then there is a `T : E →L[𝕜] F` with `T (e z) = f z`. -/
theorem exists_continuousLinearMap_of_dense_injective {𝕜 : Type*} [RCLike 𝕜]
    {G E F : Type*} [AddCommGroup G] [Module 𝕜 G]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F]
    (e : G →ₗ[𝕜] E) (hinj : Function.Injective e) (hdense : Dense (Set.range e))
    (f : G →ₗ[𝕜] F) {c : ℝ} (hc : ∀ z, ‖f z‖ ≤ c * ‖e z‖) :
    ∃ T : E →L[𝕜] F, ∀ z, T (e z) = f z := by
  classical
  set R : Submodule 𝕜 E := LinearMap.range e with hR
  set ee : G ≃ₗ[𝕜] R := LinearEquiv.ofInjective e hinj with hee
  set g : R →ₗ[𝕜] F := f ∘ₗ (ee.symm : R →ₗ[𝕜] G) with hg
  have hcoe : ∀ y : R, e (ee.symm y) = (y : E) := by
    intro y
    exact congrArg Subtype.val (ee.apply_symm_apply y)
  have hgb : ∀ y : R, ‖g y‖ ≤ c * ‖y‖ := by
    intro y
    have h := hc (ee.symm y)
    rwa [hcoe y] at h
  have hdenseR : DenseRange (Submodule.subtypeL R) := by
    have hrange : Set.range (Submodule.subtypeL R) = (R : Set E) := by
      ext z
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
    have hcoeR : ((R : Submodule 𝕜 E) : Set E) = Set.range e := by
      ext z; simp [hR]
    rw [DenseRange, hrange, hcoeR]
    exact hdense
  refine ⟨(g.mkContinuous c hgb).extend (Submodule.subtypeL R), fun z => ?_⟩
  have h := ContinuousLinearMap.extend_eq (e := Submodule.subtypeL R)
    (g.mkContinuous c hgb) hdenseR isUniformEmbedding_subtype_val.isUniformInducing (ee z)
  have hz : (Submodule.subtypeL R) (ee z) = e z := rfl
  rw [hz] at h
  rw [h]
  simp only [LinearMap.mkContinuous_apply, hg, LinearMap.comp_apply]
  exact congrArg f (ee.symm_apply_apply z)

/-- **Gronwall, elementary form.**  If `g` is continuous on `[0, ∞)`, differentiable on
`(0, ∞)` with `g' s ≤ c₁ - c₂ g s` and `c₂ > 0`, then

`g t ≤ e^{-c₂ t} g 0 + (c₁/c₂) (1 - e^{-c₂ t})`.

The proof is that `s ↦ e^{c₂ s} (g s - c₁/c₂)` has nonpositive derivative. -/
theorem gronwall_le {g g' : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hcont : ContinuousOn g (Set.Ici 0))
    (hderiv : ∀ s : ℝ, 0 < s → HasDerivAt g (g' s) s)
    (hle : ∀ s : ℝ, 0 < s → g' s ≤ c₁ - c₂ * g s)
    {t : ℝ} (ht : 0 ≤ t) :
    g t ≤ Real.exp (-(c₂ * t)) * g 0 + (c₁ / c₂) * (1 - Real.exp (-(c₂ * t))) := by
  set h : ℝ → ℝ := fun s => Real.exp (c₂ * s) * (g s - c₁ / c₂) with hh
  have hhderiv : ∀ s : ℝ, 0 < s →
      HasDerivAt h (Real.exp (c₂ * s) * (c₂ * (g s - c₁ / c₂) + g' s)) s := by
    intro s hs
    have he : HasDerivAt (fun u : ℝ => Real.exp (c₂ * u)) (Real.exp (c₂ * s) * c₂) s := by
      simpa using ((hasDerivAt_id s).const_mul c₂).exp
    have hg : HasDerivAt (fun u : ℝ => g u - c₁ / c₂) (g' s) s := (hderiv s hs).sub_const _
    have hmul := he.mul hg
    have heq : Real.exp (c₂ * s) * (c₂ * (g s - c₁ / c₂) + g' s)
        = Real.exp (c₂ * s) * c₂ * (g s - c₁ / c₂) + Real.exp (c₂ * s) * g' s := by ring
    rw [heq]
    exact hmul
  have hhcont : ContinuousOn h (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcont.sub continuousOn_const)
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hhcont ?_ ?_
    · intro s hs
      rw [hint] at hs
      exact ((hhderiv s hs).differentiableAt).differentiableWithinAt
    · intro s hs
      rw [hint] at hs
      have hs0 : (0 : ℝ) < s := hs
      rw [(hhderiv s hs0).deriv]
      have h1 := hle s hs0
      have h2 : c₂ * (g s - c₁ / c₂) + g' s ≤ 0 := by
        have : c₂ * (c₁ / c₂) = c₁ := by field_simp
        nlinarith [h1]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) h2
  have hkey : h t ≤ h 0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rw [hh] at hkey
  simp only [mul_zero, Real.exp_zero, one_mul] at hkey
  have hep : (0 : ℝ) < Real.exp (c₂ * t) := Real.exp_pos _
  have hinv : Real.exp (-(c₂ * t)) = (Real.exp (c₂ * t))⁻¹ := by
    rw [Real.exp_neg]
  have hle2 : g t - c₁ / c₂ ≤ (Real.exp (c₂ * t))⁻¹ * (g 0 - c₁ / c₂) := by
    rw [le_inv_mul_iff₀ hep]
    linarith [hkey]
  rw [hinv]
  nlinarith [hle2, hep]
