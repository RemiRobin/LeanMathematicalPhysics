/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.Misc

/-!
# Variational block bounds for unbounded diagonal energies

The diagonal entries in a Hamiltonian block decomposition are often unbounded.  Their quadratic
forms are nevertheless real-valued on a form domain, while the off-diagonal coupling admits a
pointwise norm estimate.  The results below use exactly that data: the diagonal energies are
arbitrary functions and no everywhere-defined diagonal operator is introduced.

The types `E` and `F` may themselves be form domains (for example, linear subspaces equipped with
their inherited inner products).  The coupling need not be bounded; only its value at the vector
under consideration has to be controlled.
-/

open scoped InnerProductSpace

namespace VariationalBoundsUnbounded

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Embedded form-domain block bound.**  The lower form domain `G` is kept separate from its
ambient Hilbert space `F`.  Thus `b x` only has to be an ambient vector, while the lower-domain
vector `y` enters the mixed term through `ι y`.  No algebraic or topological structure on `G` is
required by this pointwise estimate. -/
theorem blockForm_lower_bound_on_domain
    {G : Type*} (qA : E → ℝ) (qD : G → ℝ) (ι : G → F) (b : E → F)
    (thetaTerm : E → ℝ) {d R : ℝ}
    (hD : ∀ y : G, d * ‖ι y‖ ^ 2 ≤ qD y)
    (hb : ∀ x : E, ‖b x‖ ^ 2 ≤ thetaTerm x) (hR : R < d) (x : E) (y : G) :
    qA x - thetaTerm x / (d - R) + R * ‖ι y‖ ^ 2 ≤
      qA x + 2 * RCLike.re (inner ℂ (b x) (ι y)) + qD y := by
  have hgap : 0 < d - R := sub_pos.mpr hR
  have hgapInv : 0 < (d - R)⁻¹ := inv_pos.mpr hgap
  have hyoung := two_abs_re_inner_le (b x) (ι y) hgapInv
  rw [inv_inv] at hyoung
  have hweighted :
      2 * |RCLike.re (inner ℂ (b x) (ι y))| ≤
        (d - R)⁻¹ * thetaTerm x + (d - R) * ‖ι y‖ ^ 2 := by
    calc
      2 * |RCLike.re (inner ℂ (b x) (ι y))|
          ≤ (d - R)⁻¹ * ‖b x‖ ^ 2 + (d - R) * ‖ι y‖ ^ 2 := hyoung
      _ ≤ (d - R)⁻¹ * thetaTerm x + (d - R) * ‖ι y‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hb x) hgapInv.le) le_rfl
  have hcross :
      -2 * RCLike.re (inner ℂ (b x) (ι y)) ≤
        (d - R)⁻¹ * thetaTerm x + (d - R) * ‖ι y‖ ^ 2 := by
    have habs : -RCLike.re (inner ℂ (b x) (ι y)) ≤
        |RCLike.re (inner ℂ (b x) (ι y))| := neg_le_abs _
    linarith
  have hDy := hD y
  rw [div_eq_inv_mul]
  linarith

/-- **Form-domain block bound.**  Let `qA` and `qD` be arbitrary diagonal energy forms and let
`b` be an arbitrary coupling.  If `qD y ≥ d ‖y‖²` and the coupling obeys
`‖b x‖² ≤ θ(x)`, then, for `R < d`,

`qA(x) + 2 Re⟪b x,y⟫ + qD(y) ≥ qA(x) - θ(x)/(d-R) + R ‖y‖²`.

No linearity or global boundedness of `b` is needed.  This pointwise formulation applies directly
on domains of closed or unbounded quadratic forms. -/
theorem blockForm_lower_bound_of_norm_sq_le
    (qA : E → ℝ) (qD : F → ℝ) (b : E → F) (thetaTerm : E → ℝ)
    {d R : ℝ} (hD : ∀ y : F, d * ‖y‖ ^ 2 ≤ qD y)
    (hb : ∀ x : E, ‖b x‖ ^ 2 ≤ thetaTerm x) (hR : R < d) (x : E) (y : F) :
    qA x - thetaTerm x / (d - R) + R * ‖y‖ ^ 2 ≤
      qA x + 2 * RCLike.re (inner ℂ (b x) y) + qD y := by
  have hgap : 0 < d - R := sub_pos.mpr hR
  have hgapInv : 0 < (d - R)⁻¹ := inv_pos.mpr hgap
  have hyoung := two_abs_re_inner_le (b x) y hgapInv
  rw [inv_inv] at hyoung
  have hweighted :
      2 * |RCLike.re (inner ℂ (b x) y)| ≤
        (d - R)⁻¹ * thetaTerm x + (d - R) * ‖y‖ ^ 2 := by
    calc
      2 * |RCLike.re (inner ℂ (b x) y)|
          ≤ (d - R)⁻¹ * ‖b x‖ ^ 2 + (d - R) * ‖y‖ ^ 2 := hyoung
      _ ≤ (d - R)⁻¹ * thetaTerm x + (d - R) * ‖y‖ ^ 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hb x) hgapInv.le) le_rfl
  have hcross :
      -2 * RCLike.re (inner ℂ (b x) y) ≤
        (d - R)⁻¹ * thetaTerm x + (d - R) * ‖y‖ ^ 2 := by
    have habs : -RCLike.re (inner ℂ (b x) y) ≤
        |RCLike.re (inner ℂ (b x) y)| := neg_le_abs _
    linarith
  have hDy := hD y
  rw [div_eq_inv_mul]
  linarith

/-- The form-domain estimate with a bounded linear coupling.  The diagonal energies remain
arbitrary, so this is suitable when only the off-diagonal block is bounded. -/
theorem blockForm_lower_bound_of_opNorm
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (qA : E → ℝ) (qD : F → ℝ) (B : E →L[ℂ] F)
    {d v R : ℝ} (hD : ∀ y : F, d * ‖y‖ ^ 2 ≤ qD y)
    (hB : ‖B‖ ≤ v) (hR : R < d) (x : E) (y : F) :
    qA x - (v ^ 2 * ‖x‖ ^ 2) / (d - R) + R * ‖y‖ ^ 2 ≤
      qA x + 2 * RCLike.re (inner ℂ (B x) y) + qD y := by
  apply blockForm_lower_bound_of_norm_sq_le qA qD B (fun z ↦ v ^ 2 * ‖z‖ ^ 2)
    hD _ hR x y
  intro z
  have hz : ‖B z‖ ≤ v * ‖z‖ :=
    (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg z))
  calc
    ‖B z‖ ^ 2 ≤ (v * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    _ = v ^ 2 * ‖z‖ ^ 2 := by ring

/-- A scalar bookkeeping lemma for the common `κ^(3/2)` error.  If a numerator is `O(κ)` and
the available gap is at least `c / √κ`, then their quotient is bounded by a constant times
`κ √κ`. -/
theorem quotient_le_const_mul_kappa_sqrt
    {kappa theta C c gap : ℝ} (hkappa : 0 ≤ kappa) (hC : 0 ≤ C)
    (hc : 0 < c) (hgap : 0 < gap) (htheta : theta ≤ C * kappa)
    (hscale : c ≤ gap * √kappa) :
    theta / gap ≤ (C / c) * kappa * √kappa := by
  have hfactor : 0 ≤ C * kappa / c := div_nonneg (mul_nonneg hC hkappa) hc.le
  have hscaled : C * kappa ≤ ((C / c) * kappa * √kappa) * gap := by
    calc
      C * kappa = (C * kappa / c) * c := by field_simp
      _ ≤ (C * kappa / c) * (gap * √kappa) :=
        mul_le_mul_of_nonneg_left hscale hfactor
      _ = ((C / c) * kappa * √kappa) * gap := by ring
  exact (div_le_iff₀ hgap).2 (htheta.trans hscaled)

/-- Form bound with the coupling loss replaced by its explicit `O(κ^(3/2))` estimate. -/
theorem blockForm_lower_bound_kappa_sqrt
    (qA : E → ℝ) (qD : F → ℝ) (b : E → F) (thetaTerm : E → ℝ)
    {d R kappa C c : ℝ} (hD : ∀ y : F, d * ‖y‖ ^ 2 ≤ qD y)
    (hb : ∀ x : E, ‖b x‖ ^ 2 ≤ thetaTerm x) (hR : R < d)
    (hkappa : 0 ≤ kappa) (hC : 0 ≤ C) (hc : 0 < c)
    (htheta : ∀ x : E, thetaTerm x ≤ C * kappa)
    (hscale : c ≤ (d - R) * √kappa) (x : E) (y : F) :
    qA x - (C / c) * kappa * √kappa + R * ‖y‖ ^ 2 ≤
      qA x + 2 * RCLike.re (inner ℂ (b x) y) + qD y := by
  have hbase := blockForm_lower_bound_of_norm_sq_le qA qD b thetaTerm hD hb hR x y
  have hloss := quotient_le_const_mul_kappa_sqrt hkappa hC hc (sub_pos.mpr hR)
    (htheta x) hscale
  linarith

/-- The scalar estimate used in the Born--Oppenheimer eigenvalue error: a coefficient of order
`κ` times a level excess of order `√κ`, plus an `O(κ²)` term, is `O(κ √κ)` for `κ ≤ 1`. -/
theorem mul_excess_add_sq_le_const_mul_kappa_sqrt
    {kappa theta excess Ctheta Cexcess c : ℝ}
    (hkappa : 0 ≤ kappa) (hkappaOne : kappa ≤ 1)
    (hexcess0 : 0 ≤ excess) (hCtheta : 0 ≤ Ctheta) (hc : 0 ≤ c)
    (htheta : theta ≤ Ctheta * kappa)
    (hexcess : excess ≤ Cexcess * √kappa) :
    theta * excess + c * kappa ^ 2 ≤
      (Ctheta * Cexcess + c) * kappa * √kappa := by
  have hsqrt0 : 0 ≤ √kappa := Real.sqrt_nonneg _
  have hsqrtSq : √kappa ^ 2 = kappa := Real.sq_sqrt hkappa
  have hkappaSqrt : kappa ≤ √kappa := by
    nlinarith
  have hproduct : theta * excess ≤
      (Ctheta * kappa) * (Cexcess * √kappa) :=
    mul_le_mul htheta hexcess hexcess0 (mul_nonneg hCtheta hkappa)
  have hsquare : c * kappa ^ 2 ≤ c * (kappa * √kappa) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hkappaSqrt hkappa) hc
  calc
    theta * excess + c * kappa ^ 2
        ≤ (Ctheta * kappa) * (Cexcess * √kappa) + c * (kappa * √kappa) :=
          add_le_add hproduct hsquare
    _ = (Ctheta * Cexcess + c) * kappa * √kappa := by ring

end VariationalBoundsUnbounded
