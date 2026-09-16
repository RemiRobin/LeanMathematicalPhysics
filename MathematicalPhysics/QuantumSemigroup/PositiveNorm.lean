/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Defs
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# A positive map on `ℬ(H)` attains its norm at the identity

Placeholder docstring.
-/

open scoped InnerProductSpace ComplexOrder

namespace OperatorPositiveMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)}

/-! ### A C⋆-algebra lemma: a two-sided order bound bounds the norm -/

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If `-r ≤ a ≤ r` for a real scalar `r ≥ 0`, then `‖a‖ ≤ r`.  The proof multiplies the two
positive elements `r - a` and `r + a`, which commute, to get `a ^ 2 ≤ r ^ 2`. -/
lemma norm_le_of_neg_algebraMap_le {a : A} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : -(algebraMap ℝ A r) ≤ a) (h₂ : a ≤ algebraMap ℝ A r) : ‖a‖ ≤ r := by
  have hp : 0 ≤ algebraMap ℝ A r - a := sub_nonneg.2 h₂
  have hq : 0 ≤ algebraMap ℝ A r + a := by
    rw [← sub_neg_eq_add, sub_nonneg]; exact neg_le.1 (by simpa using h₁)
  have ha : IsSelfAdjoint a := by
    have := (IsSelfAdjoint.of_nonneg hp).neg.add
      (IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all r))
    simpa using this
  have h0 : Commute (algebraMap ℝ A r) a := Algebra.commutes r a
  have hcomm : Commute (algebraMap ℝ A r - a) (algebraMap ℝ A r + a) :=
    ((Commute.refl (algebraMap ℝ A r)).sub_left h0.symm).add_right (h0.sub_left (Commute.refl a))
  have key : a * a ≤ algebraMap ℝ A (r * r) := by
    have h := hcomm.mul_nonneg hp hq
    have e : (algebraMap ℝ A r - a) * (algebraMap ℝ A r + a)
        = algebraMap ℝ A (r * r) - a * a := by
      have h0' : algebraMap ℝ A r * a = a * algebraMap ℝ A r := Algebra.commutes r a
      rw [map_mul, sub_mul, mul_add, mul_add, h0']
      abel
    rw [e, sub_nonneg] at h
    exact h
  have hnn : 0 ≤ a * a := by
    have h := star_mul_self_nonneg a
    rwa [ha.star_eq] at h
  have hnorm : ‖a * a‖ ≤ r * r :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hnn).2 key
  have hsq : ‖a‖ * ‖a‖ ≤ r * r := by
    rwa [show a * a = star a * a by rw [ha.star_eq], CStarRing.norm_star_mul_self] at hnorm
  nlinarith [norm_nonneg a]

/-- If `-c ≤ a ≤ c` with `0 ≤ c`, then `‖a‖ ≤ ‖c‖`. -/
lemma norm_le_norm_of_neg_le_of_le {a c : A} (hc : 0 ≤ c) (h₁ : -c ≤ a) (h₂ : a ≤ c) :
    ‖a‖ ≤ ‖c‖ := by
  have hcr : c ≤ algebraMap ℝ A ‖c‖ := IsSelfAdjoint.le_algebraMap_norm_self (.of_nonneg hc)
  exact norm_le_of_neg_algebraMap_le (norm_nonneg c) ((neg_le_neg hcr).trans h₁) (h₂.trans hcr)

end CStar

/-! ### Positive maps on `ℬ(H)` -/

/-- A linear map on `ℬ(H)` is *positive* when it maps the positive cone into itself. -/
def IsPositiveMap (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ V : H →L[ℂ] H, 0 ≤ V → 0 ≤ Φ V

namespace IsPositiveMap

/-- A positive map, bundled as a `PositiveLinearMap`, so that Mathlib's API applies. -/
def toPositiveLinearMap (hΦ : IsPositiveMap Φ) : (H →L[ℂ] H) →ₚ[ℂ] (H →L[ℂ] H) where
  toLinearMap := (Φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
  monotone' := fun V W hVW => by
    have h := hΦ (W - V) (sub_nonneg.2 hVW)
    have e : Φ (W - V) = Φ W - Φ V := by simp
    rw [e, sub_nonneg] at h
    exact h

@[simp]
lemma coe_toPositiveLinearMap (hΦ : IsPositiveMap Φ) : ⇑hΦ.toPositiveLinearMap = ⇑Φ := rfl

lemma map_mono (hΦ : IsPositiveMap Φ) {V W : H →L[ℂ] H} (hVW : V ≤ W) : Φ V ≤ Φ W :=
  hΦ.toPositiveLinearMap.monotone' hVW

lemma one_nonneg (hΦ : IsPositiveMap Φ) : 0 ≤ Φ 1 := hΦ 1 zero_le_one

/-- `‖Φ V‖ ≤ ‖Φ 1‖ ‖V‖` for **positive** `V`.  This is Mathlib's
`PositiveLinearMap.norm_apply_le_of_nonneg`, specialised. -/
theorem norm_map_le_of_nonneg (hΦ : IsPositiveMap Φ) {V : H →L[ℂ] H} (hV : 0 ≤ V) :
    ‖Φ V‖ ≤ ‖Φ 1‖ * ‖V‖ :=
  PositiveLinearMap.norm_apply_le_of_nonneg hΦ.toPositiveLinearMap V hV

end IsPositiveMap

omit [CompleteSpace H] in
/-- `0 ≤ algebraMap ℝ ℬ(H) s` for `0 ≤ s`. -/
lemma algebraMap_nonneg {s : ℝ} (hs : 0 ≤ s) :
    (0 : H →L[ℂ] H) ≤ algebraMap ℝ (H →L[ℂ] H) s := by
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ),
    ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (Complex.zero_le_real.2 hs)

omit [CompleteSpace H] in
/-- `‖algebraMap ℝ ℬ(H) s‖ ≤ |s|`; equality needs `H` nontrivial, which we do not assume. -/
lemma norm_algebraMap_le (s : ℝ) : ‖algebraMap ℝ (H →L[ℂ] H) s‖ ≤ |s| := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs]
  calc |s| * ‖(1 : H →L[ℂ] H)‖ ≤ |s| * 1 := by
        gcongr
        simpa [ContinuousLinearMap.one_def] using
          ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    _ = |s| := mul_one _

namespace IsPositiveMap

/-- **The self-adjoint case, with the sharp constant.**  If `V` is self-adjoint then
`-‖V‖ ≤ V ≤ ‖V‖`, so `-Φ ‖V‖ ≤ Φ V ≤ Φ ‖V‖`, and a two-sided order bound bounds the norm. -/
theorem norm_map_le_of_isSelfAdjoint (hΦ : IsPositiveMap Φ) {V : H →L[ℂ] H}
    (hV : IsSelfAdjoint V) : ‖Φ V‖ ≤ ‖Φ 1‖ * ‖V‖ := by
  set A : H →L[ℂ] H := algebraMap ℝ (H →L[ℂ] H) ‖V‖ with hA
  have hAnn : (0 : H →L[ℂ] H) ≤ A := algebraMap_nonneg (norm_nonneg V)
  have hub : V ≤ A := hV.le_algebraMap_norm_self
  have hlb : -A ≤ V := hV.neg_algebraMap_norm_le_self
  have hcn : 0 ≤ Φ A := hΦ A hAnn
  have h₂ : Φ V ≤ Φ A := hΦ.map_mono hub
  have h₁ : -(Φ A) ≤ Φ V := by
    have h := hΦ.map_mono hlb
    have e : Φ (-A) = -(Φ A) := by simp
    rwa [e] at h
  refine (norm_le_norm_of_neg_le_of_le hcn h₁ h₂).trans ?_
  refine (hΦ.norm_map_le_of_nonneg hAnn).trans ?_
  have hAn : ‖A‖ ≤ ‖V‖ := by
    simpa [hA, abs_of_nonneg (norm_nonneg V)] using norm_algebraMap_le (H := H) ‖V‖
  exact mul_le_mul_of_nonneg_left hAn (norm_nonneg _)

/-- **The general case, with a factor `2`.**  Splitting `V` into real and imaginary parts
costs a factor two; removing it is exactly the Russo–Dye corollary. -/
theorem norm_map_le_two_mul_mul (hΦ : IsPositiveMap Φ) (V : H →L[ℂ] H) :
    ‖Φ V‖ ≤ 2 * ‖Φ 1‖ * ‖V‖ := by
  have hsplit : (realPart V : H →L[ℂ] H) + Complex.I • (imaginaryPart V : H →L[ℂ] H) = V :=
    realPart_add_I_smul_imaginaryPart V
  have e : Φ V = Φ (realPart V : H →L[ℂ] H) + Complex.I • Φ (imaginaryPart V : H →L[ℂ] H) := by
    conv_lhs => rw [← hsplit]
    simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hr := hΦ.norm_map_le_of_isSelfAdjoint (realPart V).2
  have hi := hΦ.norm_map_le_of_isSelfAdjoint (imaginaryPart V).2
  have hrn : ‖(realPart V : H →L[ℂ] H)‖ ≤ ‖V‖ := realPart.norm_le V
  have hin : ‖(imaginaryPart V : H →L[ℂ] H)‖ ≤ ‖V‖ := imaginaryPart.norm_le V
  have hΦ1 : (0 : ℝ) ≤ ‖Φ 1‖ := norm_nonneg _
  rw [norm_smul, Complex.norm_I, one_mul]
  nlinarith [norm_nonneg (Φ (realPart V : H →L[ℂ] H)),
    norm_nonneg (Φ (imaginaryPart V : H →L[ℂ] H))]

end IsPositiveMap

end OperatorPositiveMap
