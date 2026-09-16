/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Banach
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# The Jordan decomposition of a self-adjoint trace-class operator

For a self-adjoint `T : H →L[ℂ] H` the continuous functional calculus splits `T` into its
positive and negative parts `T⁺` and `T⁻`, and Mathlib already supplies the algebra:

* `CFC.posPart_nonneg`, `CFC.negPart_nonneg` — both parts are positive;
* `CFC.posPart_sub_negPart` — `T⁺ - T⁻ = T`;
* `CFC.posPart_add_negPart` — `T⁺ + T⁻ = |T|`;
* `CFC.posPart_mul_negPart` — `T⁺ T⁻ = 0`.

What is *not* in Mathlib, and what this file adds, is the interaction with the trace.

## Main results

* `IsTraceClass.posPart`, `IsTraceClass.negPart` — the two parts of a trace-class operator are
  trace class.  This is `0 ≤ T⁺ ≤ |T|` plus `posTrace_mono`.
* `traceNorm_eq_posTrace_posPart_add_posTrace_negPart` — **`‖T‖₁ = tr T⁺ + tr T⁻`** for
  self-adjoint `T`, as an unconditional identity in `ℝ≥0∞`.  This is the headline: it turns
  the trace norm of a self-adjoint operator into a *sum of traces of positive operators*, and
  hence into something a positive trace-preserving map can be applied to.
* `traceNorm_star` — `‖T⋆‖₁ = ‖T‖₁`.  Note `|T⋆| ≠ |T|` in general, so this is not a formal
  consequence of the definition; the proof conjugates the diagonal matrix elements of the
  polar factorisation of `T⋆` and reads the result as a *right* multiplication of `T` by a
  contraction.
* `TraceClassOp.posPart`, `TraceClassOp.negPart`,
  `TraceClassOp.norm_eq_trace_posPart_add_trace_negPart` — the same, bundled.
* `TraceClassOp.norm_realPart_le`, `TraceClassOp.norm_imagPart_le` — the Cartesian
  decomposition `T = A + i B` into self-adjoint parts is Mathlib's `ℜ`/`ℑ` (`realPart`,
  `imaginaryPart`) once `StarModule ℂ (TraceClassOp H)` is in scope; what is proved here is
  `‖A‖₁ ≤ ‖T‖₁` and `‖B‖₁ ≤ ‖T‖₁`.

## API added to `TraceClassOp`

`𝓢¹(H)` had no `star` before this file.  We add a `StarAddMonoid (TraceClassOp H)` instance
(the adjoint, which is trace-norm isometric by `traceNorm_star`) together with `toCLM_star`,
`TraceClassOp.norm_star`, conjugate homogeneity (`TraceClassOp.star_smul_complex`, whence the
`StarModule ℂ`, `StarModule ℝ` and `NormedStarGroup` instances) and the action on the rank-one
operators (`star_rankOneTC`, `TraceClassOp.star_mkRankOne`).  The Cartesian decomposition needs
all of it, and so does `TraceClass/SelfAdjoint.lean`, which builds `selfAdjoint (TraceClassOp H)`
on top of these instances.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### The positive and negative parts are trace class -/

/-- For a positive operator the trace norm *is* the positive trace, `|P| = P`. -/
theorem traceNorm_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) : traceNorm P = posTrace P := by
  rw [traceNorm, CFC.abs_of_nonneg _ hP]

/-- `T⁺ ≤ |T|` for self-adjoint `T`: the difference is `T⁻ ≥ 0`. -/
theorem posPart_le_cfcAbs {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : T⁺ ≤ CFC.abs T := by
  calc T⁺ ≤ T⁺ + T⁻ := le_add_of_nonneg_right (CFC.negPart_nonneg T)
    _ = CFC.abs T := CFC.posPart_add_negPart T hT

/-- `T⁻ ≤ |T|` for self-adjoint `T`: the difference is `T⁺ ≥ 0`. -/
theorem negPart_le_cfcAbs {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : T⁻ ≤ CFC.abs T := by
  calc T⁻ ≤ T⁺ + T⁻ := le_add_of_nonneg_left (CFC.posPart_nonneg T)
    _ = CFC.abs T := CFC.posPart_add_negPart T hT

/-- **The positive part of a trace-class operator is trace class**, by `0 ≤ T⁺ ≤ |T|` and
monotonicity of the positive trace.  No self-adjointness hypothesis is needed: for `T` not
self-adjoint the functional calculus returns `T⁺ = 0`. -/
theorem IsTraceClass.posPart {T : H →L[ℂ] H} (hT : IsTraceClass T) : IsTraceClass T⁺ := by
  by_cases hsa : IsSelfAdjoint T
  · rw [IsTraceClass, traceNorm_of_nonneg (CFC.posPart_nonneg T)]
    exact ne_top_of_le_ne_top hT (posTrace_mono (CFC.posPart_nonneg T) (posPart_le_cfcAbs hsa))
  · rw [CFC.posPart_eq_zero_of_not_isSelfAdjoint hsa]
    exact isTraceClass_zero

/-- **The negative part of a trace-class operator is trace class.** -/
theorem IsTraceClass.negPart {T : H →L[ℂ] H} (hT : IsTraceClass T) : IsTraceClass T⁻ := by
  by_cases hsa : IsSelfAdjoint T
  · rw [IsTraceClass, traceNorm_of_nonneg (CFC.negPart_nonneg T)]
    exact ne_top_of_le_ne_top hT (posTrace_mono (CFC.negPart_nonneg T) (negPart_le_cfcAbs hsa))
  · rw [CFC.negPart_eq_zero_of_not_isSelfAdjoint hsa]
    exact isTraceClass_zero

/-! ### The headline identity `‖T‖₁ = tr T⁺ + tr T⁻` -/

/-- **`‖T‖₁ = tr T⁺ + tr T⁻` for self-adjoint `T`**, in `ℝ≥0∞` and with no finiteness
hypothesis: `|T| = T⁺ + T⁻` and the positive trace is additive on positive operators. -/
theorem traceNorm_eq_posTrace_posPart_add_posTrace_negPart {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : traceNorm T = posTrace T⁺ + posTrace T⁻ := by
  rw [traceNorm, ← CFC.posPart_add_negPart T hT,
    posTrace_add (CFC.posPart_nonneg T) (CFC.negPart_nonneg T)]

/-- The `ℂ`-valued reading of the headline identity: for self-adjoint trace-class `T`, the
real number `‖T‖₁` is the sum of the two (real, nonnegative) traces `tr T⁺` and `tr T⁻`. -/
theorem trace_posPart_add_trace_negPart {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (hT : IsTraceClass T) :
    trace T⁺ + trace T⁻ = (((traceNorm T).toReal : ℝ) : ℂ) := by
  have hp : traceNorm T⁺ = posTrace T⁺ := traceNorm_of_nonneg (CFC.posPart_nonneg T)
  have hn : traceNorm T⁻ = posTrace T⁻ := traceNorm_of_nonneg (CFC.negPart_nonneg T)
  have hpfin : posTrace T⁺ ≠ ⊤ := hp ▸ hT.posPart
  have hnfin : posTrace T⁻ ≠ ⊤ := hn ▸ hT.negPart
  rw [trace_of_nonneg (CFC.posPart_nonneg T) hT.posPart,
    trace_of_nonneg (CFC.negPart_nonneg T) hT.negPart,
    traceNorm_eq_posTrace_posPart_add_posTrace_negPart hsa, ENNReal.toReal_add hpfin hnfin]
  push_cast
  ring

/-! ### The trace norm is adjoint-invariant -/

/-- `⟪x, T⋆ x⟫` is the conjugate of `⟪x, T x⟫`. -/
theorem inner_star_diag (X : H →L[ℂ] H) (x : H) :
    (inner ℂ x ((star X) x) : ℂ) = (starRingEnd ℂ) (inner ℂ x (X x)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

/-- **`‖T⋆‖₁ ≤ ‖T‖₁`**, with no trace-class hypothesis.

`|T⋆| = W T⋆` for the contraction `W = (polar T⋆)⋆`, so `‖T⋆‖₁ = ∑ᵢ ‖⟪eᵢ, W T⋆ eᵢ⟫‖`.  Each
diagonal matrix element is conjugated by passing to the adjoint `(W T⋆)⋆ = T W⋆`, which leaves
its modulus untouched; and `∑ᵢ ‖⟪eᵢ, T W⋆ eᵢ⟫‖ ≤ ‖T W⋆‖₁ ≤ ‖T‖₁` because `W⋆` is again a
contraction. -/
theorem traceNorm_star_le (T : H →L[ℂ] H) : traceNorm (star T) ≤ traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  set W := star (polar (star T)) with hWdef
  have hW : ‖star W‖ ≤ 1 := by rw [norm_star]; exact norm_star_polar_le _
  rw [traceNorm_eq_tsum_enorm_inner_polar (star T) b, ← hWdef]
  have hterm : ∀ i, (‖(inner ℂ (b i) ((W * star T) (b i)) : ℂ)‖₊ : ℝ≥0∞) =
      (‖(inner ℂ (b i) ((T * star W) (b i)) : ℂ)‖₊ : ℝ≥0∞) := by
    intro i
    have hstar : star (W * star T) = T * star W := by rw [star_mul, star_star]
    rw [← hstar, inner_star_diag]
    congr 1
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, RCLike.norm_conj]
  rw [tsum_congr hterm]
  calc ∑' i, (‖(inner ℂ (b i) ((T * star W) (b i)) : ℂ)‖₊ : ℝ≥0∞)
      ≤ traceNorm (T * star W) := tsum_enorm_inner_le_traceNorm _ b
    _ ≤ traceNorm T := traceNorm_mul_right_le_of_norm_le_one T hW

/-- **`‖T⋆‖₁ = ‖T‖₁`.**  Apply `traceNorm_star_le` to `T` and to `T⋆`. -/
theorem traceNorm_star (T : H →L[ℂ] H) : traceNorm (star T) = traceNorm T :=
  le_antisymm (traceNorm_star_le T) (by simpa using traceNorm_star_le (star T))

/-- The adjoint of a trace-class operator is trace class. -/
theorem IsTraceClass.star {T : H →L[ℂ] H} (hT : IsTraceClass T) : IsTraceClass (star T) := by
  rwa [IsTraceClass, traceNorm_star]

namespace TraceClassOp

/-! ### The adjoint on `𝓢¹(H)` -/

private theorem star_toCLM_add (S T : TraceClassOp H) :
    star (S.toCLM + T.toCLM) = star S.toCLM + star T.toCLM := star_add _ _

/-- **The adjoint makes `𝓢¹(H)` a star additive monoid.**  It is well defined by
`IsTraceClass.star` and — see `TraceClassOp.norm_star` — isometric for `‖·‖₁`. -/
noncomputable instance : StarAddMonoid (TraceClassOp H) where
  star T := mk (star T.toCLM) T.isTraceClass.star
  star_involutive T := toCLM_injective (star_star T.toCLM)
  star_add S T := toCLM_injective (star_toCLM_add S T)

@[simp] theorem toCLM_star (T : TraceClassOp H) : (star T).toCLM = star T.toCLM := rfl

/-- **The adjoint is a trace-norm isometry of `𝓢¹(H)`.** -/
theorem norm_star (T : TraceClassOp H) : ‖star T‖ = ‖T‖ := by
  rw [norm_def, norm_def, toCLM_star, traceNorm_star]

/-- **`(c T)⋆ = c̅ T⋆`**: the adjoint is conjugate linear on `𝓢¹(H)`.  This is the missing half
of the `StarAddMonoid` structure, and it is what Mathlib's `selfAdjoint` needs to be a
module. -/
theorem star_smul_complex (c : ℂ) (T : TraceClassOp H) :
    star (c • T) = (starRingEnd ℂ) c • star T :=
  toCLM_injective <| by
    rw [toCLM_star, toCLM_smul, toCLM_smul, toCLM_star, star_smul]
    rfl

/-- `𝓢¹(H)` is a **star module over `ℂ`**: this is `star_smul_complex`. -/
instance : StarModule ℂ (TraceClassOp H) := ⟨star_smul_complex⟩

/-- `𝓢¹(H)` is a **star module over `ℝ`**, where `star` acts trivially on scalars.  This is the
instance `selfAdjoint (TraceClassOp H)` needs to carry a real vector space structure. -/
instance : StarModule ℝ (TraceClassOp H) :=
  ⟨fun r T => toCLM_injective <| by
    rw [toCLM_star, toCLM_real_smul, toCLM_real_smul, toCLM_star, star_smul]⟩

/-- `𝓢¹(H)` is a **normed star group**: `TraceClassOp.norm_star` says `star` is isometric. -/
instance : NormedStarGroup (TraceClassOp H) := ⟨fun T => (norm_star T).le⟩

/-- `star |bₘ⟩⟨bₙ| = |bₙ⟩⟨bₘ|`: the adjoint transposes the matrix units of a Hilbert basis. -/
theorem _root_.star_rankOneTC (b : HilbertBasis ι ℂ H) (m n : ι) :
    star (rankOneTC b m n) = rankOneTC b n m :=
  toCLM_injective <| by rw [toCLM_star, toCLM_rankOneTC, toCLM_rankOneTC, star_rankOne]

/-- `star |x⟩⟨y| = |y⟩⟨x|` in `𝓢¹(H)`: `star_rankOneTC` for arbitrary vectors. -/
theorem star_mkRankOne (y x : H) : star (mkRankOne y x) = mkRankOne x y :=
  toCLM_injective <| by rw [toCLM_star, toCLM_mkRankOne, toCLM_mkRankOne, star_rankOne]

/-! ### The bundled Jordan decomposition -/

/-- The **positive part** of `T ∈ 𝓢¹(H)`.  Total: for non-self-adjoint `T` it is `0`. -/
noncomputable def posPart (T : TraceClassOp H) : TraceClassOp H :=
  mk (T.toCLM)⁺ T.isTraceClass.posPart

/-- The **negative part** of `T ∈ 𝓢¹(H)`.  Total: for non-self-adjoint `T` it is `0`. -/
noncomputable def negPart (T : TraceClassOp H) : TraceClassOp H :=
  mk (T.toCLM)⁻ T.isTraceClass.negPart

@[simp] theorem toCLM_posPart (T : TraceClassOp H) : T.posPart.toCLM = (T.toCLM)⁺ := rfl

@[simp] theorem toCLM_negPart (T : TraceClassOp H) : T.negPart.toCLM = (T.toCLM)⁻ := rfl

theorem nonneg_posPart (T : TraceClassOp H) : 0 ≤ T.posPart.toCLM := CFC.posPart_nonneg _

theorem nonneg_negPart (T : TraceClassOp H) : 0 ≤ T.negPart.toCLM := CFC.negPart_nonneg _

/-- **`T = T₊ - T₋`** on `𝓢¹(H)`, for self-adjoint `T`. -/
theorem posPart_sub_negPart {T : TraceClassOp H} (hT : IsSelfAdjoint T.toCLM) :
    T.posPart - T.negPart = T :=
  toCLM_injective <| by
    rw [toCLM_sub, toCLM_posPart, toCLM_negPart, CFC.posPart_sub_negPart _ hT]

/-- **`T₊ T₋ = 0`**: the two parts are orthogonal. -/
theorem posPart_mul_negPart (T : TraceClassOp H) :
    T.posPart.toCLM * T.negPart.toCLM = 0 := CFC.posPart_mul_negPart _

/-- The trace norm of the positive part is the trace of the positive part. -/
theorem norm_posPart (T : TraceClassOp H) : ‖T.posPart‖ = (posTrace (T.toCLM)⁺).toReal := by
  rw [norm_def, toCLM_posPart, traceNorm_of_nonneg (CFC.posPart_nonneg T.toCLM)]

theorem norm_negPart (T : TraceClassOp H) : ‖T.negPart‖ = (posTrace (T.toCLM)⁻).toReal := by
  rw [norm_def, toCLM_negPart, traceNorm_of_nonneg (CFC.negPart_nonneg T.toCLM)]

/-- **`‖T‖₁ = ‖T₊‖₁ + ‖T₋‖₁`** for self-adjoint `T ∈ 𝓢¹(H)`. -/
theorem norm_eq_norm_posPart_add_norm_negPart {T : TraceClassOp H}
    (hT : IsSelfAdjoint T.toCLM) : ‖T‖ = ‖T.posPart‖ + ‖T.negPart‖ := by
  have hp : posTrace (T.toCLM)⁺ ≠ ⊤ := by
    rw [← traceNorm_of_nonneg (CFC.posPart_nonneg T.toCLM)]; exact T.isTraceClass.posPart
  have hn : posTrace (T.toCLM)⁻ ≠ ⊤ := by
    rw [← traceNorm_of_nonneg (CFC.negPart_nonneg T.toCLM)]; exact T.isTraceClass.negPart
  rw [norm_def, traceNorm_eq_posTrace_posPart_add_posTrace_negPart hT, ENNReal.toReal_add hp hn,
    norm_posPart, norm_negPart]

/-- **`‖T‖₁ = tr T₊ + tr T₋`** for self-adjoint `T ∈ 𝓢¹(H)`, the bundled headline. -/
theorem norm_eq_trace_posPart_add_trace_negPart {T : TraceClassOp H}
    (hT : IsSelfAdjoint T.toCLM) :
    ((‖T‖ : ℝ) : ℂ) = trace T.posPart.toCLM + trace T.negPart.toCLM := by
  rw [toCLM_posPart, toCLM_negPart,
    trace_of_nonneg (CFC.posPart_nonneg T.toCLM) T.isTraceClass.posPart,
    trace_of_nonneg (CFC.negPart_nonneg T.toCLM) T.isTraceClass.negPart,
    norm_eq_norm_posPart_add_norm_negPart hT, norm_posPart, norm_negPart]
  push_cast
  ring

/-! ### The Cartesian decomposition `T = A + i B` -/

/-! With the `StarModule ℂ` instance above, **Mathlib's `ℜ` and `ℑ` apply to `𝓢¹(H)`
verbatim**: `realPart T = (T + T⋆)/2` and `imaginaryPart T = (T - T⋆)/(2i)`, both landing in
`selfAdjoint (TraceClassOp H)`, with `realPart_add_I_smul_imaginaryPart : ℜ T + i ℑ T = T`.
This file adds only what Mathlib does not have: the readings through `toCLM` and the two
trace-norm bounds `‖ℜ T‖₁ ≤ ‖T‖₁`, `‖ℑ T‖₁ ≤ ‖T‖₁`. -/

@[simp] theorem toCLM_realPart (T : TraceClassOp H) :
    ((_root_.realPart T : TraceClassOp H)).toCLM
      = (2 : ℝ)⁻¹ • (T.toCLM + star T.toCLM) := by
  rw [realPart_apply_coe, toCLM_real_smul, toCLM_add, toCLM_star]

@[simp] theorem toCLM_imagPart (T : TraceClassOp H) :
    ((_root_.imaginaryPart T : TraceClassOp H)).toCLM
      = -Complex.I • (2 : ℝ)⁻¹ • (T.toCLM - star T.toCLM) := by
  rw [imaginaryPart_apply_coe, toCLM_smul, toCLM_real_smul, toCLM_sub, toCLM_star]

/-- The underlying operator of `ℜ T` is self-adjoint: `star` on `𝓢¹(H)` is the adjoint. -/
theorem isSelfAdjoint_realPart (T : TraceClassOp H) :
    IsSelfAdjoint ((_root_.realPart T : TraceClassOp H)).toCLM := by
  have h := congrArg toCLM (_root_.realPart T).2.star_eq
  rwa [toCLM_star] at h

/-- The underlying operator of `ℑ T` is self-adjoint. -/
theorem isSelfAdjoint_imagPart (T : TraceClassOp H) :
    IsSelfAdjoint ((_root_.imaginaryPart T : TraceClassOp H)).toCLM := by
  have h := congrArg toCLM (_root_.imaginaryPart T).2.star_eq
  rwa [toCLM_star] at h

/-- **`‖ℜ T‖₁ ≤ ‖T‖₁`** for `ℜ T = (T + T⋆)/2`: the adjoint is an isometry (`norm_star`). -/
theorem norm_realPart_le (T : TraceClassOp H) :
    ‖(_root_.realPart T : TraceClassOp H)‖ ≤ ‖T‖ := by
  have h : ‖T + star T‖ ≤ ‖T‖ + ‖T‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_star]
  rw [realPart_apply_coe, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  linarith

/-- **`‖ℑ T‖₁ ≤ ‖T‖₁`** for `ℑ T = (T - T⋆)/(2i)`. -/
theorem norm_imagPart_le (T : TraceClassOp H) :
    ‖(_root_.imaginaryPart T : TraceClassOp H)‖ ≤ ‖T‖ := by
  have h : ‖T - star T‖ ≤ ‖T‖ + ‖T‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_star]
  have hc : ‖(-Complex.I : ℂ)‖ = 1 := by simp
  rw [imaginaryPart_apply_coe, norm_smul, norm_smul, hc, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  linarith

end TraceClassOp
