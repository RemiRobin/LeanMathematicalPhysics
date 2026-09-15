/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Defs
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Polar decomposition of a bounded operator

Mathlib knows `|T| = √(T⋆T)` through the continuous functional calculus, but it has no
**polar decomposition** `T = U |T|`.  This file supplies one, in the form that trace-class
theory needs: a contraction `polar T` with `polar T * |T| = T`.

## The construction

Everything follows from the single identity `‖ |T| x ‖ = ‖T x‖` (`norm_cfcAbs_apply`), which
in turn is just `|T|² = T⋆T` read inside an inner product.  It says that

`|T| x ↦ T x`

is a well-defined *isometry* on the range of `|T|`: well defined because `|T| x = |T| y`
forces `‖T (x - y)‖ = ‖ |T| (x - y)‖ = 0`.  Mathlib's `LinearMap.extendOfNorm` packages
exactly this — "a linear map with a norm bound relative to a dense map extends continuously" —
so the only real work is to name the space on which the extension lives and to prove that
`|T|` has dense range in it.

That space is `polarSupport T = (ker |T|)ᗮ`.  Taking the orthogonal complement of the kernel
rather than the closure of the range is a small but decisive convenience: it is closed and
carries an orthogonal projection by instance search, and the density statement becomes a
two-line computation instead of a closure manipulation.  (The two subspaces are of course
equal, `|T|` being self-adjoint.)

Composing the extension with the orthogonal projection onto `polarSupport T` yields
`polar T : H →L[ℂ] H`, a partial isometry supported on `(ker T)ᗮ` and vanishing on `ker T`.

## Main results

* `norm_cfcAbs_apply` — `‖ |T| x ‖ = ‖T x‖`.
* `ker_cfcAbs` — `ker |T| = ker T`.
* `polar_mul_abs` — **`polar T * |T| = T`**, the polar decomposition.
* `norm_polar_le` — `‖polar T‖ ≤ 1`.
* `polar_star_mul` — **`(polar T)⋆ T = |T|`**, the decomposition read backwards.  This is what
  makes the supremum in the variational formula for `‖T‖₁` *attained*.
* `hsSum_eq_hsSum'`, `hsSum_mul_left_le`, `hsSum_mul_right_le` — the Hilbert–Schmidt sum is
  basis independent for every bounded operator, and shrinks under composition with a
  contraction on either side.
* `tsum_enorm_inner_sandwich_le_traceNorm` — `∑ᵢ ‖⟪eᵢ, Q T R eᵢ⟫‖ ≤ ‖T‖₁` for any two
  contractions `Q, R`, with the one-sided `tsum_enorm_inner_comp_le_traceNorm` and the bare
  `tsum_enorm_inner_le_traceNorm` — the absolute convergence of the trace of a trace-class
  operator — as special cases.  This is the first dividend of the decomposition, and every
  later estimate on `‖·‖₁` goes through it.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

/-! ### `|T|` and `T` have the same pointwise norms -/

/-- `|T|` is self-adjoint, being nonnegative. -/
lemma isSelfAdjoint_cfcAbs (T : H →L[ℂ] H) : IsSelfAdjoint (CFC.abs T) :=
  IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)

/-- `|T| (|T| x) = T⋆ (T x)`: the operator identity `|T|² = T⋆T` applied to a vector. -/
lemma cfcAbs_cfcAbs_apply (T : H →L[ℂ] H) (x : H) :
    CFC.abs T (CFC.abs T x) = ContinuousLinearMap.adjoint T (T x) := by
  have h1 : CFC.abs T (CFC.abs T x) = (CFC.abs T * CFC.abs T) x := rfl
  rw [h1, CFC.abs_mul_abs, ContinuousLinearMap.star_eq_adjoint]
  rfl

/-- The vectors `|T| x` and `T x` have the same inner product with themselves.  Moving one
factor of the self-adjoint `|T|` across the inner product turns `⟪|T|x, |T|x⟫` into
`⟪x, |T|² x⟫ = ⟪x, T⋆T x⟫ = ⟪Tx, Tx⟫`. -/
theorem inner_cfcAbs_self (T : H →L[ℂ] H) (x : H) :
    (inner ℂ (CFC.abs T x) (CFC.abs T x) : ℂ) = inner ℂ (T x) (T x) := by
  rw [← ContinuousLinearMap.adjoint_inner_left (CFC.abs T), (isSelfAdjoint_cfcAbs T).adjoint_eq,
    cfcAbs_cfcAbs_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **`‖ |T| x ‖ = ‖T x‖`.**  The identity on which the whole polar decomposition rests. -/
theorem norm_cfcAbs_apply (T : H →L[ℂ] H) (x : H) : ‖CFC.abs T x‖ = ‖T x‖ := by
  have h := inner_cfcAbs_self T x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖CFC.abs T x‖ ^ 2 = ‖T x‖ ^ 2 := by exact_mod_cast h
  have := congrArg Real.sqrt h'
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

/-- **`ker |T| = ker T`**, immediate from `norm_cfcAbs_apply`. -/
theorem ker_cfcAbs (T : H →L[ℂ] H) :
    LinearMap.ker (CFC.abs T).toLinearMap = LinearMap.ker T.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [← norm_eq_zero (a := CFC.abs T x), ← norm_eq_zero (a := T x), norm_cfcAbs_apply]

/-! ### The support of the polar decomposition -/

/-- The subspace on which `polar T` acts isometrically: `(ker |T|)ᗮ`, which is also the
closure of the range of `|T|` and, by `ker_cfcAbs`, equals `(ker T)ᗮ`. -/
noncomputable def polarSupport (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.ker (CFC.abs T).toLinearMap)ᗮ

/-- `polarSupport T` is an orthogonal complement, hence closed, hence complete.  Instance
search cannot see through the definition on its own, so it is restated here. -/
instance (T : H →L[ℂ] H) : CompleteSpace (polarSupport T) :=
  inferInstanceAs (CompleteSpace ((LinearMap.ker (CFC.abs T).toLinearMap)ᗮ : Submodule ℂ H))

/-- Likewise `polarSupport T` carries an orthogonal projection, being an orthogonal
complement in a complete space. -/
instance (T : H →L[ℂ] H) : (polarSupport T).HasOrthogonalProjection :=
  inferInstanceAs (((LinearMap.ker (CFC.abs T).toLinearMap)ᗮ :
    Submodule ℂ H).HasOrthogonalProjection)

/-- Since `ker |T| = ker T`, the support of the polar decomposition is `(ker T)ᗮ`. -/
theorem polarSupport_eq_ker_orthogonal (T : H →L[ℂ] H) :
    polarSupport T = (LinearMap.ker T.toLinearMap)ᗮ := by
  rw [polarSupport, ker_cfcAbs]

/-- `|T| x` lies in `polarSupport T`: it is orthogonal to `ker |T|` because `|T|` is
self-adjoint. -/
lemma cfcAbs_apply_mem_polarSupport (T : H →L[ℂ] H) (x : H) :
    CFC.abs T x ∈ polarSupport T := by
  rw [polarSupport, Submodule.mem_orthogonal]
  intro y hy
  have hy' : CFC.abs T y = 0 := by simpa using hy
  rw [← ContinuousLinearMap.adjoint_inner_left (CFC.abs T),
    (isSelfAdjoint_cfcAbs T).adjoint_eq, hy', inner_zero_left]

/-- `|T|`, viewed as a linear map into `polarSupport T`.  This is the dense map along which
the isometry `|T| x ↦ T x` gets extended. -/
noncomputable def cfcAbsToSupport (T : H →L[ℂ] H) : H →ₗ[ℂ] polarSupport T :=
  LinearMap.codRestrict _ (CFC.abs T).toLinearMap (cfcAbs_apply_mem_polarSupport T)

/-- `cfcAbsToSupport T` is `|T|` with a restricted codomain, so it has the same values. -/
lemma coe_cfcAbsToSupport_apply (T : H →L[ℂ] H) (x : H) :
    (cfcAbsToSupport T x : H) = CFC.abs T x := rfl

/-- **`|T|` has dense range in `(ker |T|)ᗮ`.**

A vector `z` of `polarSupport T` orthogonal to every `|T| x` satisfies `⟪x, |T| z⟫ = 0` for
all `x`, hence `|T| z = 0`; but then `z` lies in `ker |T|` *and* in its orthogonal
complement, so `z = 0`.  Vanishing of the orthogonal complement is density. -/
theorem denseRange_cfcAbsToSupport (T : H →L[ℂ] H) : DenseRange (cfcAbsToSupport T) := by
  have hcoe : Set.range (cfcAbsToSupport T) = ↑(LinearMap.range (cfcAbsToSupport T)) :=
    (LinearMap.coe_range _).symm
  rw [DenseRange, hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  -- `z` is orthogonal to the range of `|T|`, so `|T| z = 0`.
  have hz' : ∀ x : H, (inner ℂ (CFC.abs T x) (z : H) : ℂ) = 0 := by
    intro x
    have := (Submodule.mem_orthogonal _ _).mp hz (cfcAbsToSupport T x)
      (LinearMap.mem_range_self _ x)
    rwa [Submodule.coe_inner, coe_cfcAbsToSupport_apply] at this
  have habs : CFC.abs T (z : H) = 0 := by
    have h := hz' (CFC.abs T (z : H))
    rw [← (isSelfAdjoint_cfcAbs T).adjoint_eq, ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_cfcAbs T).adjoint_eq] at h
    exact inner_self_eq_zero.mp h
  -- So `z` lies in `ker |T| ⊓ (ker |T|)ᗮ = ⊥`.
  have hmem : (z : H) ∈ LinearMap.ker (CFC.abs T).toLinearMap := by simpa using habs
  have := (Submodule.mem_orthogonal _ _).mp z.2 (z : H) hmem
  exact Submodule.coe_eq_zero.mp (inner_self_eq_zero.mp this)

/-! ### The partial isometry -/

/-- The isometry `|T| x ↦ T x`, extended continuously to all of `polarSupport T`.

The norm hypothesis of `LinearMap.extendOfNorm` is `‖T x‖ ≤ 1 * ‖ |T| x ‖`, which is
`norm_cfcAbs_apply` with room to spare (it is an equality). -/
noncomputable def polarRestrict (T : H →L[ℂ] H) : polarSupport T →L[ℂ] H :=
  LinearMap.extendOfNorm T.toLinearMap (cfcAbsToSupport T)

/-- The norm bound feeding `LinearMap.extendOfNorm`, stated once for reuse. -/
lemma norm_apply_le_one_mul_cfcAbsToSupport (T : H →L[ℂ] H) (x : H) :
    ‖T x‖ ≤ 1 * ‖cfcAbsToSupport T x‖ := by
  rw [one_mul, Submodule.coe_norm, coe_cfcAbsToSupport_apply, norm_cfcAbs_apply]

/-- On the range of `|T|`, the extension is what it was built from: `|T| x ↦ T x`. -/
lemma polarRestrict_apply_cfcAbs (T : H →L[ℂ] H) (x : H) :
    polarRestrict T (cfcAbsToSupport T x) = T x :=
  LinearMap.extendOfNorm_eq (denseRange_cfcAbsToSupport T)
    ⟨1, norm_apply_le_one_mul_cfcAbsToSupport T⟩ x

/-- The extension is a contraction, the bound `1` passing to the limit. -/
lemma norm_polarRestrict_le (T : H →L[ℂ] H) : ‖polarRestrict T‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_cfcAbsToSupport T) zero_le_one
    (norm_apply_le_one_mul_cfcAbsToSupport T)

/-- **The partial isometry of the polar decomposition.**

It is the isometry `|T| x ↦ T x` on `(ker |T|)ᗮ`, extended by zero on `ker |T|` by
precomposing with the orthogonal projection. -/
noncomputable def polar (T : H →L[ℂ] H) : H →L[ℂ] H :=
  polarRestrict T ∘L (polarSupport T).orthogonalProjectionOnto

/-- `polar T` undoes `|T|`: `polar T (|T| x) = T x`.  The projection acts as the identity on
`|T| x`, which already lies in `polarSupport T`. -/
theorem polar_apply_cfcAbs (T : H →L[ℂ] H) (x : H) : polar T (CFC.abs T x) = T x := by
  have hproj : (polarSupport T).orthogonalProjectionOnto (CFC.abs T x) = cfcAbsToSupport T x := by
    have := (polarSupport T).orthogonalProjectionOnto_mem_subspace_eq_self (cfcAbsToSupport T x)
    rwa [coe_cfcAbsToSupport_apply] at this
  rw [polar, ContinuousLinearMap.comp_apply, hproj, polarRestrict_apply_cfcAbs]

/-- **The polar decomposition `T = U |T|`.** -/
theorem polar_mul_abs (T : H →L[ℂ] H) : polar T * CFC.abs T = T := by
  ext x
  exact polar_apply_cfcAbs T x

/-- `polar T` is a contraction. -/
theorem norm_polar_le (T : H →L[ℂ] H) : ‖polar T‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h := mul_le_mul (norm_polarRestrict_le T)
    (polarSupport T).orthogonalProjectionOnto_norm_le
    (norm_nonneg (polarSupport T).orthogonalProjectionOnto) zero_le_one
  simpa using h

/-! ### Absolute convergence of the trace -/

/-- The Hilbert–Schmidt sum of `A⋆` in one basis equals that of `A` in any other.  The proof
is the one of `hsSum_eq_hsSum`, with the adjoint doing explicitly what self-adjointness did
implicitly there; taking `c = b` it says `∑ᵢ ‖A⋆ eᵢ‖² = ∑ᵢ ‖A eᵢ‖²` for *every* bounded `A`. -/
theorem hsSum_adjoint (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    hsSum (ContinuousLinearMap.adjoint A) c = hsSum A b := by
  have hnorm : ∀ (i : ι) (j : κ),
      ‖inner ℂ (b i) (ContinuousLinearMap.adjoint A (c j))‖₊ = ‖inner ℂ (c j) (A (b i))‖₊ := by
    intro i j
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply]
    exact nnnorm_star _
  calc hsSum (ContinuousLinearMap.adjoint A) c
      = ∑' (j : κ) (i : ι), (‖inner ℂ (b i) (ContinuousLinearMap.adjoint A (c j))‖₊ : ℝ≥0∞) ^ 2 :=
        hsSum_eq_tsum_tsum _ c b
    _ = ∑' (j : κ) (i : ι), (‖inner ℂ (c j) (A (b i))‖₊ : ℝ≥0∞) ^ 2 :=
        tsum_congr fun j => tsum_congr fun i => by rw [hnorm i j]
    _ = ∑' (i : ι) (j : κ), (‖inner ℂ (c j) (A (b i))‖₊ : ℝ≥0∞) ^ 2 := ENNReal.tsum_comm
    _ = hsSum A b := (hsSum_eq_tsum_tsum A b c).symm

/-- The square root of `|T|`, the operator through which the trace splits by Cauchy–Schwarz. -/
noncomputable def absSqrt (T : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (CFC.abs T)

/-- `√|T| · √|T| = |T|`, legitimate because `|T|` is nonnegative. -/
lemma absSqrt_mul_absSqrt (T : H →L[ℂ] H) : absSqrt T * absSqrt T = CFC.abs T :=
  CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg T)

/-- `√|T|` is self-adjoint, being nonnegative. -/
lemma isSelfAdjoint_absSqrt (T : H →L[ℂ] H) : IsSelfAdjoint (absSqrt T) :=
  isSelfAdjoint_cfcSqrt _

/-- The Hilbert–Schmidt sum of `√|T|` *is* the trace norm of `T`, by definition of `posTrace`. -/
lemma hsSum_absSqrt (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    hsSum (absSqrt T) b = traceNorm T :=
  (posTrace_eq (CFC.abs T) b).symm

/-- The diagonal matrix element of `T` split by Cauchy–Schwarz:
`⟪e, T e⟫ = ⟪√|T| U⋆ e, √|T| e⟫`, where `U = polar T`. -/
lemma inner_diag_eq (T : H →L[ℂ] H) (x : H) :
    (inner ℂ x (T x) : ℂ) =
      inner ℂ (absSqrt T (ContinuousLinearMap.adjoint (polar T) x)) (absSqrt T x) := by
  have h1 : T x = polar T (absSqrt T (absSqrt T x)) := by
    have : (polar T * (absSqrt T * absSqrt T)) x = T x := by
      rw [absSqrt_mul_absSqrt, polar_mul_abs]
    simpa [mul_apply_eq_comp] using this.symm
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left (polar T),
    ← ContinuousLinearMap.adjoint_inner_left (absSqrt T), (isSelfAdjoint_absSqrt T).adjoint_eq]

/-! ### The adjoint form of the polar decomposition -/

/-- Two-vector form of `inner_cfcAbs_self`: `⟪|T| x, |T| y⟫ = ⟪T x, T y⟫`.  The proof is the
one-vector one verbatim: one factor of the self-adjoint `|T|` crosses the inner product and
`|T|² = T⋆T` finishes the job. -/
theorem inner_cfcAbs_cfcAbs (T : H →L[ℂ] H) (x y : H) :
    (inner ℂ (CFC.abs T x) (CFC.abs T y) : ℂ) = inner ℂ (T x) (T y) := by
  rw [← ContinuousLinearMap.adjoint_inner_left (CFC.abs T), (isSelfAdjoint_cfcAbs T).adjoint_eq,
    cfcAbs_cfcAbs_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **`⟪U y, T x⟫ = ⟪y, |T| x⟫`** for `U = polar T`.

On the range of `|T|` this is `⟪T w, T x⟫ = ⟪|T| w, |T| x⟫`, i.e. `inner_cfcAbs_cfcAbs`; both
sides are continuous in `y`, so density of that range in `polarSupport T` extends the
identity to the whole support, and the orthogonal projection takes care of the rest (the
component of `y` in `ker |T|` is killed on the left and is orthogonal to `|T| x` on the
right). -/
theorem inner_polar_apply (T : H →L[ℂ] H) (x y : H) :
    (inner ℂ (polar T y) (T x) : ℂ) = inner ℂ y (CFC.abs T x) := by
  -- Step 1: the identity on the support, by density.
  have key : ∀ p : polarSupport T,
      (inner ℂ (polarRestrict T p) (T x) : ℂ) = inner ℂ (p : H) (CFC.abs T x) := by
    have hg : Continuous fun p : polarSupport T => (inner ℂ (polarRestrict T p) (T x) : ℂ) :=
      (polarRestrict T).continuous.inner continuous_const
    have hh : Continuous fun p : polarSupport T => (inner ℂ (p : H) (CFC.abs T x) : ℂ) :=
      continuous_subtype_val.inner continuous_const
    have hcomp : (fun p : polarSupport T => (inner ℂ (polarRestrict T p) (T x) : ℂ)) ∘
        (cfcAbsToSupport T) = (fun p : polarSupport T => (inner ℂ (p : H) (CFC.abs T x) : ℂ)) ∘
        (cfcAbsToSupport T) := by
      funext w
      simp only [Function.comp_apply, polarRestrict_apply_cfcAbs, coe_cfcAbsToSupport_apply]
      exact (inner_cfcAbs_cfcAbs T w x).symm
    exact fun p => congrFun ((denseRange_cfcAbsToSupport T).equalizer hg hh hcomp) p
  -- Step 2: put the orthogonal projection back in.
  have hproj := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
    (K := polarSupport T) ⟨CFC.abs T x, cfcAbs_apply_mem_polarSupport T x⟩ y
  rw [Submodule.coe_inner] at hproj
  exact (key _).trans hproj

/-- **`U⋆ T = |T|`** for `U = polar T`: the polar decomposition read backwards.

Together with `‖U⋆‖ ≤ 1` this is what makes the variational formula for the trace norm work:
the supremum defining `‖T‖₁` is *attained* at `V = U⋆`. -/
theorem polar_star_mul (T : H →L[ℂ] H) : star (polar T) * T = CFC.abs T := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, inner_polar_apply]

/-- `‖U⋆‖ ≤ 1`, the adjoint being an isometry for the operator norm. -/
theorem norm_star_polar_le (T : H →L[ℂ] H) : ‖star (polar T)‖ ≤ 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]
  exact norm_polar_le T

/-! ### Hilbert–Schmidt sums under composition -/

/-- **The Hilbert–Schmidt sum does not depend on the basis** — for *any* bounded operator, not
only a self-adjoint one.  Apply `hsSum_adjoint` twice, once with the pair `(b, c)` and once
with `(c, c)`: both computations produce `hsSum A⋆ c`. -/
theorem hsSum_eq_hsSum' (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    hsSum A b = hsSum A c :=
  (hsSum_adjoint A b c).symm.trans (hsSum_adjoint A c c)

omit [CompleteSpace H] in
/-- Composing on the left with a contraction can only shrink the Hilbert–Schmidt sum: it
shrinks every term `‖R (A eᵢ)‖`. -/
theorem hsSum_mul_left_le {R A : H →L[ℂ] H} (hR : ‖R‖ ≤ 1) (b : HilbertBasis ι ℂ H) :
    hsSum (R * A) b ≤ hsSum A b := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hle : ‖(R * A) (b i)‖ ≤ ‖A (b i)‖ := by
    refine (R.le_opNorm _).trans ?_
    simpa using mul_le_mul_of_nonneg_right hR (norm_nonneg (A (b i)))
  gcongr
  exact_mod_cast hle

/-- Composing on the **right** with a contraction also shrinks the Hilbert–Schmidt sum.  The
argument is the left one applied to the adjoint: `hsSum` is adjoint-invariant, and
`(A R)⋆ = R⋆ A⋆` composes on the left. -/
theorem hsSum_mul_right_le {A R : H →L[ℂ] H} (hR : ‖R‖ ≤ 1) (b : HilbertBasis ι ℂ H) :
    hsSum (A * R) b ≤ hsSum A b := by
  have hadj : ContinuousLinearMap.adjoint (A * R) =
      ContinuousLinearMap.adjoint R * ContinuousLinearMap.adjoint A := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul]
  have hRadj : ‖ContinuousLinearMap.adjoint R‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  calc hsSum (A * R) b
      = hsSum (ContinuousLinearMap.adjoint (A * R)) b := (hsSum_adjoint _ b b).symm
    _ = hsSum (ContinuousLinearMap.adjoint R * ContinuousLinearMap.adjoint A) b := by rw [hadj]
    _ ≤ hsSum (ContinuousLinearMap.adjoint A) b := hsSum_mul_left_le hRadj b
    _ = hsSum A b := hsSum_adjoint A b b

/-! ### Absolute convergence of the trace -/

/-- `⟪√|T| u, √|T| x⟫ = ⟪u, |T| x⟫`: one factor of the self-adjoint `√|T|` crosses the inner
product and the two factors recombine into `|T|`. -/
lemma inner_absSqrt_absSqrt (T : H →L[ℂ] H) (u x : H) :
    (inner ℂ (absSqrt T u) (absSqrt T x) : ℂ) = inner ℂ u (CFC.abs T x) := by
  have h := ContinuousLinearMap.adjoint_inner_right (absSqrt T) u (absSqrt T x)
  rw [(isSelfAdjoint_absSqrt T).adjoint_eq] at h
  rw [← h]
  congr 1
  have h2 : (absSqrt T * absSqrt T) x = CFC.abs T x := by rw [absSqrt_mul_absSqrt]
  simpa [mul_apply_eq_comp] using h2

/-- The diagonal matrix element of `Q T R` split by Cauchy–Schwarz:
`⟪e, Q T R e⟫ = ⟪√|T| (Q U)⋆ e, √|T| R e⟫`, where `U = polar T`.  Taking `Q = R = 1` recovers
`inner_diag_eq`. -/
lemma inner_sandwich_diag_eq (T Q R : H →L[ℂ] H) (x : H) :
    (inner ℂ x ((Q * T * R) x) : ℂ) =
      inner ℂ ((absSqrt T * ContinuousLinearMap.adjoint (Q * polar T)) x) ((absSqrt T * R) x) := by
  simp only [mul_apply_eq_comp]
  rw [inner_absSqrt_absSqrt, ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp,
    polar_apply_cfcAbs]

/-- **`∑ᵢ ‖⟪eᵢ, Q T R eᵢ⟫‖ ≤ ‖T‖₁`** for any two contractions `Q, R`, in any Hilbert basis.

Write `T = U |T|` and split `|T| = √|T| · √|T|`, so that
`⟪e, Q T R e⟫ = ⟪√|T| (QU)⋆ e, √|T| R e⟫`.  Cauchy–Schwarz and `2ab ≤ a² + b²` bound
`2‖⟪e, Q T R e⟫‖` by the sum of two Hilbert–Schmidt sums: that of `√|T|` composed on the right
with `(QU)⋆`, and that of `√|T|` composed on the right with `R`.  Both are at most the
Hilbert–Schmidt sum of `√|T|` itself, which *is* `‖T‖₁`.

The two free contractions cost nothing here and buy a great deal later: `Q = R = 1` is the
absolute convergence of `tr T`; letting `Q` range over the unit ball gives the `≥` half of the
variational formula for `‖T‖₁`; and `R` gives the ideal property on the right. -/
theorem tsum_enorm_inner_sandwich_le_traceNorm (T : H →L[ℂ] H) {Q R : H →L[ℂ] H}
    (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (b : HilbertBasis ι ℂ H) :
    ∑' i, (‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0∞) ≤ traceNorm T := by
  set S := absSqrt T with hS
  set A := S * ContinuousLinearMap.adjoint (Q * polar T) with hA
  set B := S * R with hB
  -- Pointwise: `2‖⟪eᵢ, Q T R eᵢ⟫‖ ≤ ‖A eᵢ‖² + ‖B eᵢ‖²`, by Cauchy–Schwarz and `2ab ≤ a² + b²`.
  have hpt : ∀ i : ι, 2 * (‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0∞) ≤
      (‖A (b i)‖₊ : ℝ≥0∞) ^ 2 + (‖B (b i)‖₊ : ℝ≥0∞) ^ 2 := by
    intro i
    have hcs : ‖inner ℂ (b i) ((Q * T * R) (b i))‖ ≤ ‖A (b i)‖ * ‖B (b i)‖ := by
      rw [inner_sandwich_diag_eq T Q R (b i), ← hS, ← hA, ← hB]
      exact norm_inner_le_norm _ _
    have hnn : 2 * ‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ ≤ ‖A (b i)‖₊ ^ 2 + ‖B (b i)‖₊ ^ 2 := by
      -- Freeze the matrix element: `push_cast` would otherwise unfold `Q * T * R` inside it.
      set z : ℂ := inner ℂ (b i) ((Q * T * R) (b i)) with hz
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖), hcs]
    calc (2 : ℝ≥0∞) * (‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0∞)
        = ((2 * ‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((‖A (b i)‖₊ ^ 2 + ‖B (b i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hnn
      _ = (‖A (b i)‖₊ : ℝ≥0∞) ^ 2 + (‖B (b i)‖₊ : ℝ≥0∞) ^ 2 := by push_cast; ring
  have hSsum : hsSum S b = traceNorm T := hsSum_absSqrt T b
  -- `∑ᵢ ‖A eᵢ‖² ≤ ∑ᵢ ‖√|T| eᵢ‖² = ‖T‖₁`, because `(QU)⋆` is a contraction.
  have hAsum : hsSum A b ≤ traceNorm T := by
    rw [hA, ← hSsum]
    refine hsSum_mul_right_le ?_ b
    rw [ContinuousLinearMap.adjoint.norm_map]
    refine (norm_mul_le _ _).trans ?_
    simpa using mul_le_mul hQ (norm_polar_le T) (norm_nonneg _) zero_le_one
  have hBsum : hsSum B b ≤ traceNorm T := by
    rw [hB, ← hSsum]
    exact hsSum_mul_right_le hR b
  -- Assemble, then cancel the harmless factor `2`.
  have hmain : 2 * ∑' i, (‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0∞) ≤ 2 * traceNorm T := by
    calc 2 * ∑' i, (‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0∞)
        = ∑' i, 2 * (‖inner ℂ (b i) ((Q * T * R) (b i))‖₊ : ℝ≥0∞) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i, ((‖A (b i)‖₊ : ℝ≥0∞) ^ 2 + (‖B (b i)‖₊ : ℝ≥0∞) ^ 2) :=
          ENNReal.tsum_le_tsum hpt
      _ = hsSum A b + hsSum B b := ENNReal.tsum_add
      _ ≤ traceNorm T + traceNorm T := add_le_add hAsum hBsum
      _ = 2 * traceNorm T := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero (by norm_num)).mp hmain

omit [CompleteSpace H] in
/-- `‖1‖ ≤ 1` for the identity operator, the neutral contraction. -/
theorem norm_one_le_one : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

/-- **`∑ᵢ ‖⟪eᵢ, R T eᵢ⟫‖ ≤ ‖T‖₁`** for a contraction `R` acting on the left: the case
`R := Q`, `R := 1` of `tsum_enorm_inner_sandwich_le_traceNorm`. -/
theorem tsum_enorm_inner_comp_le_traceNorm (T : H →L[ℂ] H) {R : H →L[ℂ] H} (hR : ‖R‖ ≤ 1)
    (b : HilbertBasis ι ℂ H) :
    ∑' i, (‖inner ℂ (b i) ((R * T) (b i))‖₊ : ℝ≥0∞) ≤ traceNorm T := by
  simpa using tsum_enorm_inner_sandwich_le_traceNorm T hR norm_one_le_one b

/-- **The trace of a trace-class operator converges absolutely:**
`∑ᵢ ‖⟪eᵢ, T eᵢ⟫‖ ≤ ‖T‖₁`, in any Hilbert basis.  The case `R = 1` of
`tsum_enorm_inner_comp_le_traceNorm`. -/
theorem tsum_enorm_inner_le_traceNorm (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    ∑' i, (‖inner ℂ (b i) (T (b i))‖₊ : ℝ≥0∞) ≤ traceNorm T := by
  simpa using tsum_enorm_inner_comp_le_traceNorm T norm_one_le_one b

omit [CompleteSpace H] in
/-- The homogeneous form of `hsSum_mul_left_le`: composing on the left with `R` multiplies the
Hilbert–Schmidt sum by at most `‖R‖²`. -/
theorem hsSum_mul_left_le_mul (R A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    hsSum (R * A) b ≤ (‖R‖₊ : ℝ≥0∞) ^ 2 * hsSum A b := by
  rw [hsSum, hsSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hle : ‖(R * A) (b i)‖₊ ≤ ‖R‖₊ * ‖A (b i)‖₊ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact R.le_opNorm (A (b i))
  -- `gcongr` squares `hle`, which it picks up from the context.
  calc (‖(R * A) (b i)‖₊ : ℝ≥0∞) ^ 2 ≤ ((‖R‖₊ * ‖A (b i)‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 := by gcongr
    _ = (‖R‖₊ : ℝ≥0∞) ^ 2 * (‖A (b i)‖₊ : ℝ≥0∞) ^ 2 := by push_cast; ring

/-- The homogeneous form of `hsSum_mul_right_le`, again by passing to the adjoint. -/
theorem hsSum_mul_right_le_mul (A R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    hsSum (A * R) b ≤ (‖R‖₊ : ℝ≥0∞) ^ 2 * hsSum A b := by
  have hadj : ContinuousLinearMap.adjoint (A * R) =
      ContinuousLinearMap.adjoint R * ContinuousLinearMap.adjoint A := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul]
  have hRadj : ‖ContinuousLinearMap.adjoint R‖₊ = ‖R‖₊ := by
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, ContinuousLinearMap.adjoint.norm_map]
  calc hsSum (A * R) b
      = hsSum (ContinuousLinearMap.adjoint (A * R)) b := (hsSum_adjoint _ b b).symm
    _ = hsSum (ContinuousLinearMap.adjoint R * ContinuousLinearMap.adjoint A) b := by rw [hadj]
    _ ≤ (‖ContinuousLinearMap.adjoint R‖₊ : ℝ≥0∞) ^ 2 *
          hsSum (ContinuousLinearMap.adjoint A) b := hsSum_mul_left_le_mul _ _ b
    _ = (‖R‖₊ : ℝ≥0∞) ^ 2 * hsSum A b := by rw [hRadj, hsSum_adjoint A b b]
