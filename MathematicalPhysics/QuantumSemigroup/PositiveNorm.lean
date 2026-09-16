/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Defs
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# A positive map on `ℬ(H)` and its norm at the identity

The fact this file is about: for a linear `Φ : ℬ(H) → ℬ(H)` sending the positive cone into
itself, `‖Φ‖ = ‖Φ 1‖`, and in particular `‖Φ V‖ ≤ ‖Φ 1‖ ‖V‖` for **every** `V`.  Only the
inequality is needed downstream: it turns a bound on the positive cone into a bound on the whole
space *with the same constant*, which is what the rest of the development is blocked on.

## What is proved here, and what is not

Three classical routes exist.  Here is exactly how far each one gets with the Mathlib of this
project.

**(a) Russo–Dye** (Paulsen, *Completely Bounded Maps and Operator Algebras*, Cor. 2.9).  Mathlib
has `PositiveLinearMap.norm_apply_le_of_nonneg`, which is the statement *restricted to the
positive cone*, with the sharp constant.  From it we get here, with the same constant:

* `IsPositiveMap.norm_map_le_of_nonneg` — `0 ≤ V`;
* `IsPositiveMap.norm_map_le_of_isSelfAdjoint` — `V` self-adjoint;
* `IsPositiveMap.norm_map_le_two_mul_mul` — arbitrary `V`, but with a factor `2`.

Removing that factor `2` is *exactly* the Russo–Dye corollary, and it is **not proved here**.
Mathlib has `CStarAlgebra.exists_sum_four_unitary` and `CStarAlgebra.span_unitary` (the unitaries
span), but **not** the Russo–Dye theorem itself — that the closed unit ball is the closed convex
hull of the unitaries — and not the fact that a positive map on a commutative C⋆-algebra is
completely positive.  Both are needed for the sharp constant on general `V`, and both are
substantial theorems.  There is no `RussoDye` anywhere in Mathlib.

**(b) Kadison–Schwarz, via the `2 × 2` trick.**  This *is* proved here, at the price of an extra
hypothesis: `IsTwoPositive`.  `IsTwoPositive.opNorm_eq_norm_map_one` gives `‖Φ‖ = ‖Φ 1‖` and
`IsTwoPositive.norm_map_le` gives `‖Φ V‖ ≤ ‖Φ 1‖ ‖V‖`, both with the sharp constant, for every
`V`.  The `2 × 2` matrices are not built as operators on `H ⊕ H`; a matrix `[[X, Y], [Y⋆, Z]]` is
represented by its quadratic form, `IsPosForm X Y Z`, which is all the argument ever uses.
Mathlib does have `CStarMatrix` and `CompletelyPositiveMap`, but `CompletelyPositiveMapClass` is
phrased for *all* `n` at once and carries no norm estimate, so it is not usable as the `n = 2`
hypothesis here.

**(c) The elementary route for Kraus-type maps.**  `isTwoPositive_of_eq_sum_sandwich` shows that
any `Φ` with `Φ V = ∑ i ∈ s, (A i)⋆ V (A i)` is 2-positive — the image quadratic form at `(u, v)`
is the sum of the original ones at `(A i u, A i v)` — so `norm_map_le_of_eq_sum_sandwich` gives
`‖Φ V‖ ≤ ‖Φ 1‖ ‖V‖` for such maps with **no** extra hypothesis.  This is the concrete case that
motivated the file, and it is unconditional.  `isTwoPositive_of_inner_eq_integral` does the
same for an integral of 2-positive maps *presented weakly*, through its matrix elements;
`isTwoPositive_of_eq_integral` is the Bochner special case, deduced from it, and
`norm_map_le_of_eq_integral_sandwich` specialises that to `Φ V = ∫ t, w t • (A t)⋆ V (A t) ∂μ`
with `w ≥ 0` — take `μ = volume.restrict (Ioi 0)` for the weighted integral over `Ioi 0`.

**Which integral lemma to reach for.**  `isTwoPositive_of_eq_integral` and
`norm_map_le_of_eq_integral_sandwich` require `Integrable (fun t => F t V) μ` in the *operator
norm* of `ℬ(H)`.  A merely strongly continuous family does not satisfy this — for a
`C₀`-semigroup `P`, `t ↦ (P t)⋆ V (P t)` need not be norm measurable, the operator-norm
topology on `ℬ(H)` not being separable — so the dual of a resolvent, which is a weak-⋆
integral, is out of their reach.  Use `isTwoPositive_of_inner_eq_integral` there.

## Main results

* `IsPositiveMap.norm_map_le_of_isSelfAdjoint`, `IsPositiveMap.norm_map_le_two_mul_mul`.
* `IsTwoPositive.norm_map_le`, `IsTwoPositive.opNorm_eq_norm_map_one`.
* `isTwoPositive_of_eq_sum_sandwich`, `norm_map_le_of_eq_sum_sandwich`.
* `isTwoPositive_of_inner_eq_integral` — the weak (matrix-element) integral hypothesis, which
  subsumes `isTwoPositive_of_eq_integral` and `norm_map_le_of_eq_integral_sandwich`.
* **The algebra of 2-positivity**: `IsTwoPositive.comp`, `isTwoPositive_one`,
  `IsTwoPositive.add`, `IsTwoPositive.sum`, `IsTwoPositive.smul_of_nonneg`,
  `IsTwoPositive.pow` and `isTwoPositive_of_tendsto`.  `IsPosForm` is a *non-strict*
  inequality between four matrix elements, so each of these is that inequality for sums,
  scalar multiples or limits, and nothing more.  They are what a norm-convergent Neumann
  series of composites needs; `MathematicalPhysics/TraceClass/Duality.lean` transports them
  through `TraceClassOp.dualMapL`.

## Flagged for a better home

`norm_le_of_neg_algebraMap_le` and `norm_le_norm_of_neg_le_of_le` ("`-c ≤ a ≤ c` with `0 ≤ c`
implies `‖a‖ ≤ ‖c‖`") are statements about an arbitrary unital C⋆-algebra with nothing to do with
`ℬ(H)`.  They belong next to `CStarAlgebra.norm_le_norm_of_nonneg_of_le` in
`Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean`; Mathlib has the
`0 ≤ a ≤ b` version but not the two-sided one.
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

/-! ### Two-positivity and the Kadison–Schwarz bound -/

omit [CompleteSpace H] in
/-- A nonnegative complex number is the cast of its real part. -/
lemma ofReal_re_of_nonneg {w : ℂ} (hw : (0 : ℂ) ≤ w) : ((RCLike.re w : ℝ) : ℂ) = w :=
  Complex.ext (by simp) (by simpa using ((RCLike.nonneg_iff (K := ℂ)).1 hw).2.symm)

omit [CompleteSpace H] in
/-- `⟪w, w⟫ ≥ 0` as a complex number, for the `ComplexOrder`. -/
lemma zero_le_inner_self (w : H) : (0 : ℂ) ≤ inner ℂ w w := by
  rw [RCLike.nonneg_iff]
  exact ⟨inner_self_nonneg, by simp [← Complex.ofReal_pow]⟩

variable {X Y Z : H →L[ℂ] H}

/-- `IsPosForm X Y Z` says that the `2 × 2` operator matrix `[[X, Y], [Y⋆, Z]]`, read as an
operator on `H ⊕ H`, is positive: its quadratic form at `(u, v)` is `≥ 0`.  Writing the
off-diagonal entries as `Y` and `Y⋆` is not a restriction — positivity forces it. -/
def IsPosForm (X Y Z : H →L[ℂ] H) : Prop :=
  ∀ u v : H, (0 : ℂ) ≤ inner ℂ u (X u) + inner ℂ u (Y v) + inner ℂ (Y v) u + inner ℂ v (Z v)

omit [CompleteSpace H] in
/-- The top-left entry of a positive `2 × 2` operator matrix is positive. -/
lemma IsPosForm.nonneg_left (h : IsPosForm X Y Z) : 0 ≤ X :=
  nonneg_of_forall_inner_nonneg fun u => by simpa using h u 0

omit [CompleteSpace H] in
/-- The bottom-right entry of a positive `2 × 2` operator matrix is positive. -/
lemma IsPosForm.nonneg_right (h : IsPosForm X Y Z) : 0 ≤ Z :=
  nonneg_of_forall_inner_nonneg fun v => by simpa using h 0 v

omit [CompleteSpace H] in
/-- A positive operator gives a positive diagonal `2 × 2` matrix. -/
lemma isPosForm_diagonal (hX : 0 ≤ X) : IsPosForm X 0 0 := fun u _ => by
  simpa using ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hX).inner_nonneg_right u

/-- The matrix `[[1, a], [a⋆, a⋆ a]]` is positive: its form at `(u, v)` is `‖u + a v‖ ^ 2`.
This is the whole mechanism of the Kadison–Schwarz inequality. -/
lemma isPosForm_one_star_mul_self (a : H →L[ℂ] H) : IsPosForm 1 a (star a * a) := by
  intro u v
  have h1 : inner ℂ u ((1 : H →L[ℂ] H) u) = inner ℂ u u := by simp
  have h2 : inner ℂ v ((star a * a) v) = inner ℂ (a v) (a v) := by
    rw [mul_apply_eq_comp]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right a v (a v)
  rw [h1, h2, ← inner_add_add_self]
  exact zero_le_inner_self _

/-- **Cauchy–Schwarz for a positive `2 × 2` operator matrix**: `|⟪u, Y v⟫| ^ 2` is bounded by
the product of the two diagonal quadratic forms. -/
lemma IsPosForm.norm_inner_sq_le (h : IsPosForm X Y Z) (u v : H) :
    ‖inner ℂ u (Y v)‖ ^ 2
      ≤ RCLike.re (inner ℂ u (X u)) * RCLike.re (inner ℂ v (Z v)) := by
  set z : ℂ := inner ℂ u (Y v) with hzdef
  set A : ℝ := RCLike.re (inner ℂ u (X u)) with hAdef
  set C : ℝ := RCLike.re (inner ℂ v (Z v)) with hCdef
  have hA0 : 0 ≤ A := re_inner_nonneg_of_nonneg h.nonneg_left u
  have hC0 : 0 ≤ C := re_inner_nonneg_of_nonneg h.nonneg_right v
  have hXu : inner ℂ u (X u) = (A : ℂ) :=
    (ofReal_re_of_nonneg
      (((ContinuousLinearMap.nonneg_iff_isPositive _).1 h.nonneg_left).inner_nonneg_right u)).symm
  have hZv : inner ℂ v (Z v) = (C : ℂ) :=
    (ofReal_re_of_nonneg
      (((ContinuousLinearMap.nonneg_iff_isPositive _).1 h.nonneg_right).inner_nonneg_right v)).symm
  have key : ∀ t : ℝ, 0 ≤ A - 2 * (t * ‖z‖ ^ 2) + t ^ 2 * ‖z‖ ^ 2 * C := by
    intro t
    set lam : ℂ := -(t : ℂ) * (starRingEnd ℂ) z with hlam
    have hzz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hll : (starRingEnd ℂ) lam * lam = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam]
      norm_cast
      simp [Complex.norm_real, mul_pow, sq_abs]
    have e1 : inner ℂ u (Y (lam • v)) = lam * z := by
      rw [map_smul, inner_smul_right]
    have e2 : inner ℂ (Y (lam • v)) u = (starRingEnd ℂ) (lam * z) := by
      rw [← e1, inner_conj_symm]
    have e3 : inner ℂ (lam • v) (Z (lam • v))
        = ((starRingEnd ℂ) lam * lam) * inner ℂ v (Z v) := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    have e4 : lam * z = ((-(t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [hlam, mul_assoc, hzz]; push_cast; ring
    have hh := h u (lam • v)
    rw [hXu, e1, e2, e3, hZv, hll, e4, Complex.conj_ofReal] at hh
    have ecast : ((A : ℂ) + ((-(t * ‖z‖ ^ 2) : ℝ) : ℂ) + ((-(t * ‖z‖ ^ 2) : ℝ) : ℂ)
        + ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * (C : ℂ))
        = ((A - 2 * (t * ‖z‖ ^ 2) + t ^ 2 * ‖z‖ ^ 2 * C : ℝ) : ℂ) := by push_cast; ring
    rw [ecast] at hh
    exact Complex.zero_le_real.1 hh
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz0
  · rw [← hz0]
    simpa using mul_nonneg hA0 hC0
  · rcases eq_or_lt_of_le hC0 with hC1 | hC1
    · exfalso
      have hzs : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
      have hk := key ((A + 1) / ‖z‖ ^ 2)
      rw [← hC1] at hk
      rw [div_mul_cancel₀ _ (ne_of_gt hzs)] at hk
      simp only [mul_zero] at hk
      linarith
    · have hk := key C⁻¹
      have hCne : C ≠ 0 := ne_of_gt hC1
      have hrw : C⁻¹ ^ 2 * ‖z‖ ^ 2 * C = C⁻¹ * ‖z‖ ^ 2 := by field_simp
      rw [hrw] at hk
      have hle : ‖z‖ ^ 2 * C⁻¹ ≤ A := by linarith
      have h2 := mul_le_mul_of_nonneg_right hle hC1.le
      rw [mul_assoc, inv_mul_cancel₀ hCne, mul_one] at h2
      exact h2

/-- A **2-positive** map: it carries positive `2 × 2` operator matrices to positive ones.
This is strictly stronger than `IsPositiveMap` (see `IsTwoPositive.isPositiveMap`), and it is
what the Kadison–Schwarz route to `‖Φ‖ = ‖Φ 1‖` needs. -/
def IsTwoPositive (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ X Y Z : H →L[ℂ] H, IsPosForm X Y Z → IsPosForm (Φ X) (Φ Y) (Φ Z)

namespace IsTwoPositive

omit [CompleteSpace H] in
lemma isPositiveMap (h : IsTwoPositive Φ) : IsPositiveMap Φ := fun V hV =>
  (h V 0 0 (isPosForm_diagonal hV)).nonneg_left

/-- **Kadison–Schwarz.**  A 2-positive map attains its norm at the identity: the `2 × 2`
matrix `[[1, a], [a⋆, a⋆ a]]` is positive, so its image is, and Cauchy–Schwarz for the image
gives `|⟪u, Φ a v⟫| ^ 2 ≤ ⟪u, Φ 1 u⟫ ⟪v, Φ (a⋆ a) v⟫ ≤ ‖Φ 1‖ ^ 2 ‖a‖ ^ 2 ‖u‖ ^ 2 ‖v‖ ^ 2`. -/
theorem norm_map_le (h : IsTwoPositive Φ) (a : H →L[ℂ] H) : ‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖ := by
  have hpos := h.isPositiveMap
  have hform := h 1 a (star a * a) (isPosForm_one_star_mul_self a)
  have hstar : (0 : H →L[ℂ] H) ≤ star a * a := star_mul_self_nonneg a
  have hna : ‖Φ (star a * a)‖ ≤ ‖Φ 1‖ * (‖a‖ * ‖a‖) := by
    have := hpos.norm_map_le_of_nonneg hstar
    rwa [CStarRing.norm_star_mul_self] at this
  -- the two diagonal quadratic forms
  have hdiag : ∀ (T : H →L[ℂ] H) (w : H), RCLike.re (inner ℂ w (T w)) ≤ ‖T‖ * ‖w‖ ^ 2 := by
    intro T w
    calc RCLike.re (inner ℂ w (T w)) ≤ ‖inner ℂ w (T w)‖ := RCLike.re_le_norm _
      _ ≤ ‖w‖ * ‖T w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖T‖ * ‖w‖) := by gcongr; exact T.le_opNorm w
      _ = ‖T‖ * ‖w‖ ^ 2 := by ring
  have hbil : ∀ u v : H, ‖inner ℂ u (Φ a v)‖ ≤ ‖Φ 1‖ * ‖a‖ * ‖u‖ * ‖v‖ := by
    intro u v
    have h1 : RCLike.re (inner ℂ u ((Φ 1) u)) ≤ ‖Φ 1‖ * ‖u‖ ^ 2 := hdiag _ _
    have h2 : RCLike.re (inner ℂ v ((Φ (star a * a)) v)) ≤ (‖Φ 1‖ * (‖a‖ * ‖a‖)) * ‖v‖ ^ 2 :=
      (hdiag _ _).trans (by have := norm_nonneg v; nlinarith [sq_nonneg ‖v‖])
    have h3 := hform.norm_inner_sq_le u v
    have h4 : ‖inner ℂ u (Φ a v)‖ ^ 2 ≤ (‖Φ 1‖ * ‖a‖ * ‖u‖ * ‖v‖) ^ 2 := by
      refine h3.trans ?_
      have hA := re_inner_nonneg_of_nonneg hform.nonneg_left u
      have hC := re_inner_nonneg_of_nonneg hform.nonneg_right v
      nlinarith [norm_nonneg (Φ 1), norm_nonneg a, sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h4
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hw : ‖inner ℂ (Φ a v) ((Φ a) v)‖ = ‖(Φ a) v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [norm_pow]
  have h5 := hbil ((Φ a) v) v
  rw [hw] at h5
  rcases eq_or_lt_of_le (norm_nonneg ((Φ a) v)) with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- A 2-positive map has operator norm at most `‖Φ 1‖`. -/
theorem opNorm_le (h : IsTwoPositive Φ) : ‖Φ‖ ≤ ‖Φ 1‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) h.norm_map_le

/-- **A 2-positive map attains its norm at the identity**: `‖Φ‖ = ‖Φ 1‖`. -/
theorem opNorm_eq_norm_map_one [Nontrivial H] (h : IsTwoPositive Φ) : ‖Φ‖ = ‖Φ 1‖ := by
  refine le_antisymm h.opNorm_le ?_
  have h1 : ‖(1 : H →L[ℂ] H)‖ = 1 := by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := H)]
  have h2 := Φ.le_opNorm 1
  rwa [h1, mul_one] at h2

end IsTwoPositive

/-! ### The algebra of 2-positivity

`IsPosForm` is a *non-strict* inequality between matrix elements, so the set of 2-positive
maps is a closed convex cone stable under composition: every proof in this section is the
corresponding statement about the four matrix elements, and nothing else.  These are the
facts a Neumann series of composites needs; they are transported to dual maps in
`MathematicalPhysics/TraceClass/Duality.lean`. -/

omit [CompleteSpace H] in
/-- A sum of two positive `2 × 2` operator matrices is positive. -/
theorem IsPosForm.add {X' Y' Z' : H →L[ℂ] H} (h : IsPosForm X Y Z) (h' : IsPosForm X' Y' Z') :
    IsPosForm (X + X') (Y + Y') (Z + Z') := by
  intro u v
  have e : inner ℂ u ((X + X') u) + inner ℂ u ((Y + Y') v) + inner ℂ ((Y + Y') v) u
      + inner ℂ v ((Z + Z') v)
      = (inner ℂ u (X u) + inner ℂ u (Y v) + inner ℂ (Y v) u + inner ℂ v (Z v))
        + (inner ℂ u (X' u) + inner ℂ u (Y' v) + inner ℂ (Y' v) u + inner ℂ v (Z' v)) := by
    simp only [add_apply, inner_add_right, inner_add_left]
    ring
  rw [e]
  exact add_nonneg (h u v) (h' u v)

omit [CompleteSpace H] in
/-- A finite sum of positive `2 × 2` operator matrices is positive. -/
theorem IsPosForm.sum {κ : Type*} {s : Finset κ} {X Y Z : κ → H →L[ℂ] H}
    (h : ∀ i ∈ s, IsPosForm (X i) (Y i) (Z i)) :
    IsPosForm (∑ i ∈ s, X i) (∑ i ∈ s, Y i) (∑ i ∈ s, Z i) := by
  intro u v
  simp only [sum_apply, inner_sum, sum_inner]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i hi => h i hi u v

omit [CompleteSpace H] in
/-- **2-positivity is stable under composition.**  `(Φ ∘L Ψ) W = Φ (Ψ W)`, so the image of a
positive `2 × 2` matrix is obtained by applying `Ψ` and then `Φ`. -/
theorem IsTwoPositive.comp {Ψ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} (hΦ : IsTwoPositive Φ)
    (hΨ : IsTwoPositive Ψ) : IsTwoPositive (Φ ∘L Ψ) :=
  fun X Y Z h => hΦ (Ψ X) (Ψ Y) (Ψ Z) (hΨ X Y Z h)

omit [CompleteSpace H] in
/-- **The identity is 2-positive.** -/
theorem isTwoPositive_one : IsTwoPositive (1 : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :=
  fun _ _ _ h => h

/-- **2-positivity is stable under addition.** -/
theorem IsTwoPositive.add {Ψ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} (hΦ : IsTwoPositive Φ)
    (hΨ : IsTwoPositive Ψ) : IsTwoPositive (Φ + Ψ) :=
  fun X Y Z h => (hΦ X Y Z h).add (hΨ X Y Z h)

/-- **2-positivity is stable under finite sums.** -/
theorem IsTwoPositive.sum {κ : Type*} {s : Finset κ}
    {Φ : κ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} (h : ∀ i ∈ s, IsTwoPositive (Φ i)) :
    IsTwoPositive (∑ i ∈ s, Φ i) := by
  intro X Y Z hXYZ
  have e : ∀ W : H →L[ℂ] H, (∑ i ∈ s, Φ i) W = ∑ i ∈ s, Φ i W := fun W => by
    simp only [sum_apply]
  rw [e X, e Y, e Z]
  exact IsPosForm.sum fun i hi => h i hi X Y Z hXYZ

/-- **Iterates of a 2-positive map are 2-positive.** -/
theorem IsTwoPositive.pow (hΦ : IsTwoPositive Φ) : ∀ n : ℕ, IsTwoPositive (Φ ^ n)
  | 0 => by rw [pow_zero]; exact isTwoPositive_one
  | n + 1 => by
      rw [pow_succ, ContinuousLinearMap.mul_def]
      exact (hΦ.pow n).comp hΦ

/-! ### Sums of sandwiches are 2-positive -/

variable {ι : Type*}

/-- A finite sum of sandwiches `V ↦ ∑ i, (A i)⋆ V (A i)` is 2-positive: the quadratic form of
the image matrix at `(u, v)` is the sum of the quadratic forms of the original matrix at the
points `(A i u, A i v)`. -/
theorem isTwoPositive_of_eq_sum_sandwich {s : Finset ι} {A : ι → H →L[ℂ] H}
    (hΦ : ∀ V, Φ V = ∑ i ∈ s, star (A i) * V * A i) : IsTwoPositive Φ := by
  have key₁ : ∀ (W : H →L[ℂ] H) (x y : H),
      inner ℂ x ((Φ W) y) = ∑ i ∈ s, inner ℂ (A i x) (W (A i y)) := by
    intro W x y
    rw [hΦ]
    simp only [sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right (A i) x (W (A i y))
  have key₂ : ∀ (W : H →L[ℂ] H) (x y : H),
      inner ℂ ((Φ W) x) y = ∑ i ∈ s, inner ℂ (W (A i x)) (A i y) := by
    intro W x y
    rw [hΦ]
    simp only [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left (A i) y (W (A i x))
  intro X Y Z hXYZ u v
  rw [key₁ X u u, key₁ Y u v, key₂ Y v u, key₁ Z v v, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => hXYZ (A i u) (A i v)

/-- **Route (c), unconditionally**: for a map of the form `V ↦ ∑ i, (A i)⋆ V (A i)` — the
Kraus form of a quantum channel's dual — one has `‖Φ V‖ ≤ ‖Φ 1‖ ‖V‖` with no extra
hypothesis. -/
theorem norm_map_le_of_eq_sum_sandwich {s : Finset ι} {A : ι → H →L[ℂ] H}
    (hΦ : ∀ V, Φ V = ∑ i ∈ s, star (A i) * V * A i) (V : H →L[ℂ] H) :
    ‖Φ V‖ ≤ ‖Φ 1‖ * ‖V‖ :=
  (isTwoPositive_of_eq_sum_sandwich hΦ).norm_map_le V

/-! ### The sandwich as a bundled map, and integrals of 2-positive maps -/

/-- The sandwich `V ↦ A⋆ V A`, as a continuous linear map on `ℬ(H)`. -/
noncomputable def sandwichCLM (A : H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H) (star A) A

@[simp]
lemma sandwichCLM_apply (A V : H →L[ℂ] H) : sandwichCLM A V = star A * V * A := rfl

/-- A single sandwich is 2-positive. -/
theorem isTwoPositive_sandwichCLM (A : H →L[ℂ] H) : IsTwoPositive (sandwichCLM A) :=
  isTwoPositive_of_eq_sum_sandwich (s := ({0} : Finset ℕ)) (A := fun _ => A) (by simp)

omit [CompleteSpace H] in
/-- A nonnegative multiple of a 2-positive map is 2-positive. -/
theorem IsTwoPositive.smul_of_nonneg (h : IsTwoPositive Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsTwoPositive (r • Φ) := by
  intro X Y Z hXYZ u v
  have hsum := h X Y Z hXYZ u v
  have e : ∀ (T : H →L[ℂ] H) (x y : H), inner ℂ x (((r • Φ) T) y) = (r : ℂ) * inner ℂ x ((Φ T) y) :=
    fun T x y => by
      rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, inner_smul_right]
      rfl
  have e' : ∀ (T : H →L[ℂ] H) (x y : H),
      inner ℂ (((r • Φ) T) y) x = (r : ℂ) * inner ℂ ((Φ T) y) x :=
    fun T x y => by
      rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, inner_smul_left]
      simp
  rw [e, e, e', e, ← mul_add, ← mul_add, ← mul_add]
  exact mul_nonneg (Complex.zero_le_real.2 hr) hsum

/-! ### The matrix-element functionals -/

/-- The form `T ↦ ⟪x, T y⟫` as a continuous linear functional on `ℬ(H)`. -/
noncomputable def innerApplyCLM (x y : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)

omit [CompleteSpace H] in
@[simp]
lemma innerApplyCLM_apply (x y : H) (T : H →L[ℂ] H) :
    innerApplyCLM x y T = inner ℂ x (T y) := rfl

/-! ### 2-positivity is closed under pointwise limits -/

omit [CompleteSpace H] in
/-- **2-positivity passes to pointwise limits.**  `IsPosForm` is a *non-strict* inequality
between matrix elements, and each matrix element `T ↦ ⟪x, T y⟫` is continuous on `ℬ(H)`; so
the defining inequalities of `IsPosForm (Φ X) (Φ Y) (Φ Z)` are limits of the corresponding
inequalities for `Φ n`.  Only convergence *at each point of `ℬ(H)`* is needed, not convergence
in the operator norm of `ℬ(H) →L ℬ(H)`.

This is the `ℬ(H)`-side mirror of `TraceClassOp.isTwoPositive_dualMapL_of_tendsto`. -/
theorem isTwoPositive_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {Φn : ι → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} (hTwo : ∀ n, IsTwoPositive (Φn n))
    (hconv : ∀ V : H →L[ℂ] H, Filter.Tendsto (fun n => Φn n V) l (nhds (Φ V))) :
    IsTwoPositive Φ := by
  intro X Y Z hXYZ u v
  have hterm : ∀ (W : H →L[ℂ] H) (x y : H),
      Filter.Tendsto (fun n => inner ℂ x (Φn n W y)) l (nhds (inner ℂ x (Φ W y))) := by
    intro W x y
    have h := ((innerApplyCLM x y).continuous.tendsto _).comp (hconv W)
    simpa only [Function.comp_def, innerApplyCLM_apply] using h
  have hconj : ∀ (W : H →L[ℂ] H) (x y : H),
      Filter.Tendsto (fun n => inner ℂ (Φn n W y) x) l (nhds (inner ℂ (Φ W y) x)) := by
    intro W x y
    have h := (Complex.continuous_conj.tendsto _).comp (hterm W x y)
    simpa only [Function.comp_def, inner_conj_symm] using h
  have hsum : Filter.Tendsto (fun n => inner ℂ u (Φn n X u) + inner ℂ u (Φn n Y v)
      + inner ℂ (Φn n Y v) u + inner ℂ v (Φn n Z v)) l
      (nhds (inner ℂ u (Φ X u) + inner ℂ u (Φ Y v) + inner ℂ (Φ Y v) u
        + inner ℂ v (Φ Z v))) :=
    (((hterm X u u).add (hterm Y u v)).add (hconj Y u v)).add (hterm Z v v)
  have hnn : ∀ n, (0 : ℂ) ≤ inner ℂ u (Φn n X u) + inner ℂ u (Φn n Y v)
      + inner ℂ (Φn n Y v) u + inner ℂ v (Φn n Z v) := fun n => hTwo n X Y Z hXYZ u v
  rw [RCLike.nonneg_iff]
  constructor
  · refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hsum) ?_
    filter_upwards with n using (RCLike.nonneg_iff.1 (hnn n)).1
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hsum) ?_
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with n using ((RCLike.nonneg_iff.1 (hnn n)).2).symm

section Integral

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

omit [CompleteSpace H] in
/-- **2-positivity passes to weak integrals.**  If the matrix elements of `Φ` are the
integrals of the matrix elements of a family of 2-positive maps `F t`, then `Φ` is 2-positive.
**This is the version to reach for.**  Its Bochner counterpart
`isTwoPositive_of_eq_integral` asks for `Integrable (fun t => F t V) μ` *in the operator norm
of `ℬ(H)`*, which a merely strongly continuous family cannot supply: for a `C₀`-semigroup `P`,
`t ↦ (P t)⋆ V (P t)` need not even be norm measurable, the operator-norm topology on `ℬ(H)`
not being separable.  The weak hypothesis below is all the proof ever used, and it is what the
dual of a resolvent — a weak-⋆ integral, not a Bochner integral — actually satisfies.
`isTwoPositive_of_eq_integral` is deduced from it. -/
theorem isTwoPositive_of_inner_eq_integral
    {F : α → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)} (hF : ∀ t, IsTwoPositive (F t))
    (hint : ∀ (W : H →L[ℂ] H) (x y : H), Integrable (fun t => inner ℂ x (F t W y)) μ)
    (hΦ : ∀ (W : H →L[ℂ] H) (x y : H),
      inner ℂ x (Φ W y) = ∫ t, inner ℂ x (F t W y) ∂μ) :
    IsTwoPositive Φ := by
  intro X Y Z hXYZ u v
  have hconj : ∀ (W : H →L[ℂ] H) (x y : H),
      inner ℂ (Φ W y) x = ∫ t, inner ℂ (F t W y) x ∂μ := by
    intro W x y
    have h1 : inner ℂ (Φ W y) x = (starRingEnd ℂ) (inner ℂ x (Φ W y)) :=
      (inner_conj_symm (𝕜 := ℂ) (Φ W y) x).symm
    rw [h1, hΦ W x y, ← integral_conj]
    exact integral_congr_ae (.of_forall fun t => inner_conj_symm (𝕜 := ℂ) (F t W y) x)
  rw [hΦ X u u, hΦ Y u v, hconj Y u v, hΦ Z v v]
  have i1 := hint X u u
  have i2 := hint Y u v
  have i3 : Integrable (fun t => inner ℂ (F t Y v) u) μ := by
    have h := (Complex.conjCLE.toContinuousLinearMap).integrable_comp (hint Y u v)
    refine h.congr (.of_forall fun t => ?_)
    simp
  have i4 := hint Z v v
  have j2 : Integrable (fun t => inner ℂ u (F t X u) + inner ℂ u (F t Y v)) μ := i1.add i2
  have j3 : Integrable (fun t => inner ℂ u (F t X u) + inner ℂ u (F t Y v)
      + inner ℂ (F t Y v) u) μ := j2.add i3
  have hsplit : (∫ t, inner ℂ u (F t X u) ∂μ) + (∫ t, inner ℂ u (F t Y v) ∂μ)
      + (∫ t, inner ℂ (F t Y v) u ∂μ) + (∫ t, inner ℂ v (F t Z v) ∂μ)
      = ∫ t, (inner ℂ u (F t X u) + inner ℂ u (F t Y v)
          + inner ℂ (F t Y v) u + inner ℂ v (F t Z v)) ∂μ := by
    rw [integral_add j3 i4, integral_add j2 i3, integral_add i1 i2]
  rw [hsplit]
  have hg : ∀ t, (0 : ℂ) ≤ inner ℂ u (F t X u) + inner ℂ u (F t Y v)
      + inner ℂ (F t Y v) u + inner ℂ v (F t Z v) := fun t => hF t X Y Z hXYZ u v
  have hgi : Integrable (fun t => inner ℂ u (F t X u) + inner ℂ u (F t Y v)
      + inner ℂ (F t Y v) u + inner ℂ v (F t Z v)) μ := j3.add i4
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← integral_re hgi]
    exact integral_nonneg fun t => (RCLike.nonneg_iff.1 (hg t)).1
  · rw [← integral_im hgi]
    have hz : (fun t => RCLike.im (inner ℂ u (F t X u) + inner ℂ u (F t Y v)
        + inner ℂ (F t Y v) u + inner ℂ v (F t Z v))) = fun _ => (0 : ℝ) :=
      funext fun t => (RCLike.nonneg_iff.1 (hg t)).2
    rw [hz, integral_zero]

/-- **2-positivity passes to Bochner integrals.**  The special case of
`isTwoPositive_of_inner_eq_integral` in which the operator-valued integral itself converges in
the norm of `ℬ(H)`.  Taking `μ` to be `volume.restrict (Ioi 0)` and `F t` a weighted sandwich
gives the integral form of route (c); see `norm_map_le_of_eq_integral_sandwich`.

Beware that this hypothesis is strictly stronger than it looks: a strongly continuous family
`F` does **not** satisfy it, so for the dual of a `C₀`-semigroup resolvent use
`isTwoPositive_of_inner_eq_integral` directly. -/
theorem isTwoPositive_of_eq_integral {F : α → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)}
    (hF : ∀ t, IsTwoPositive (F t))
    (hint : ∀ V : H →L[ℂ] H, Integrable (fun t => F t V) μ)
    (hΦ : ∀ V, Φ V = ∫ t, F t V ∂μ) : IsTwoPositive Φ :=
  isTwoPositive_of_inner_eq_integral hF
    (fun W x y => (innerApplyCLM x y).integrable_comp (hint W))
    (fun W x y => by rw [hΦ]; exact ((innerApplyCLM x y).integral_comp_comm (hint W)).symm)

/-- **Route (c) for an integral of sandwiches.**  With `μ = volume.restrict (Ioi 0)` this is
`Φ V = ∫ t in Ioi 0, w t • (A t)⋆ V (A t)`. -/
theorem norm_map_le_of_eq_integral_sandwich {w : α → ℝ} {A : α → H →L[ℂ] H}
    (hw : ∀ t, 0 ≤ w t)
    (hint : ∀ V : H →L[ℂ] H, Integrable (fun t => w t • (star (A t) * V * A t)) μ)
    (hΦ : ∀ V, Φ V = ∫ t, w t • (star (A t) * V * A t) ∂μ) (V : H →L[ℂ] H) :
    ‖Φ V‖ ≤ ‖Φ 1‖ * ‖V‖ :=
  (isTwoPositive_of_eq_integral (F := fun t => w t • sandwichCLM (A t))
    (fun t => (isTwoPositive_sandwichCLM (A t)).smul_of_nonneg (hw t))
    (by simpa using hint) (by simpa using hΦ)).norm_map_le V

end Integral

end OperatorPositiveMap
