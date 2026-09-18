/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Polar

/-!
# The trace of a trace-class operator, and the variational formula for `‖·‖₁`

`Defs.lean` gives the trace of a *positive* operator as an `ℝ≥0∞`-valued quantity, with no
summability side conditions.  This file produces the honest, `ℂ`-valued trace

`tr T = ∑ᵢ ⟪eᵢ, T eᵢ⟫`

of a trace-class operator, and the variational formula `‖T‖₁ = sup { ‖tr (V T)‖ : ‖V‖ ≤ 1 }`.

## Basis independence, and why it is not a double sum

For the positive trace, basis independence came from `hsSum_eq_hsSum`: everything lived in
`ℝ≥0∞` and the exchange of summation was unconditional.  Here the terms are complex, and the
naive expansion of `∑ᵢ ⟪eᵢ, T eᵢ⟫` in a second basis produces the family
`⟪eᵢ, fⱼ⟫ ⟪fⱼ, T eᵢ⟫`, which is **not** absolutely summable in general (the entrywise
modulus of a unitary matrix need not be a bounded operator on `ℓ²`).

The fix is to factor the trace through the **Hilbert–Schmidt inner product**

`⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫`.

Writing `T = U |T|` and `|T| = √|T| · √|T|` gives `⟪e, T e⟫ = ⟪A e, B e⟫` with
`A = √|T| U⋆` and `B = √|T|` both Hilbert–Schmidt (`inner_diag_eq`), and for Hilbert–Schmidt
`A, B` the double family `⟪A eᵢ, fⱼ⟫ ⟪fⱼ, B eᵢ⟫` *is* absolutely summable, by Cauchy–Schwarz
and `2ab ≤ a² + b²`.  So the exchange of summation goes through, and it yields
`⟪A, B⟫_HS^b = ⟪B⋆, A⋆⟫_HS^c` for **any** two bases — the exact analogue of `hsSum_adjoint`,
and by the same "apply it twice" trick it gives basis independence.

## Main results

* `trace_eq_tsum` — `tr T = ∑ᵢ ⟪eᵢ, T eᵢ⟫` in **any** Hilbert basis (A1).
* `trace_add`, `trace_smul`, `trace_of_nonneg` — linearity, and agreement with `posTrace`.
* `traceNorm_eq_enorm_trace` — `‖T‖₁ = ‖tr (U⋆ T)‖`: the supremum is attained at `V = U⋆`.
* `enorm_trace_mul_le` — `‖tr (V T)‖ ≤ ‖T‖₁` for `‖V‖ ≤ 1`.
* `traceNorm_eq_iSup` — the **variational formula** (A2).
* `traceNorm_add_le` — the **triangle inequality**, the reason A2 is worth having.
* `traceNorm_smul`, `traceNorm_mul_le`, `traceNorm_mul_right_le` — homogeneity, and the
  **ideal property** `‖V T‖₁ ≤ ‖V‖ ‖T‖₁`, `‖T V‖₁ ≤ ‖T‖₁ ‖V‖` (A4).
* `trace_mul_comm` — **cyclicity** `tr (A B) = tr (B A)` for `A` trace class and `B` bounded
  (A5).  It is `hsInner_eq_hsInner_adjoint` with the two bases equal, applied twice to the
  factorisation `A = (U √|A|)(√|A|)`.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

/-! ### Hilbert–Schmidt operators -/

/-- The squared Hilbert–Schmidt norm `∑ᵢ ‖A eᵢ‖² ∈ ℝ≥0∞`, a total function of `A` alone:
`hsSum_eq_hsSum'` says the basis does not matter. -/
noncomputable def hsNormSq (A : H →L[ℂ] H) : ℝ≥0∞ :=
  hsSum A (exists_hilbertBasis ℂ H).choose_spec.choose

theorem hsNormSq_eq (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) : hsNormSq A = hsSum A b :=
  hsSum_eq_hsSum' _ _ _

/-- `A` is a **Hilbert–Schmidt operator** when `∑ᵢ ‖A eᵢ‖²` is finite. -/
def IsHilbertSchmidt (A : H →L[ℂ] H) : Prop := hsNormSq A ≠ ⊤

/-- Hilbert–Schmidt-ness is preserved by the adjoint: `hsSum` is. -/
theorem IsHilbertSchmidt.adjoint {A : H →L[ℂ] H} (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (ContinuousLinearMap.adjoint A) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [IsHilbertSchmidt, hsNormSq_eq _ b, hsSum_adjoint A b b]
  rwa [IsHilbertSchmidt, hsNormSq_eq _ b] at hA

/-- The defining sum of a Hilbert–Schmidt operator, read as a summable family of reals. -/
theorem IsHilbertSchmidt.summable_norm_sq {A : H →L[ℂ] H} (hA : IsHilbertSchmidt A)
    (b : HilbertBasis ι ℂ H) : Summable fun i => ‖A (b i)‖ ^ 2 := by
  rw [IsHilbertSchmidt, hsNormSq_eq A b, hsSum] at hA
  have hnn : Summable fun i => ‖A (b i)‖₊ ^ 2 := by
    refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
    rwa [tsum_congr fun i => (by push_cast; ring :
      ((‖A (b i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) = (‖A (b i)‖₊ : ℝ≥0∞) ^ 2)]
  have := NNReal.summable_coe.mpr hnn
  simpa using this

/-! ### The Hilbert–Schmidt inner product -/

/-- The **Hilbert–Schmidt inner product** `⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫`, relative to a
Hilbert basis.  `hsInner_eq_hsInner` shows the basis is immaterial for Hilbert–Schmidt
arguments; this is the vehicle for the basis independence of the trace. -/
noncomputable def hsInner (A B : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) : ℂ :=
  ∑' i, (inner ℂ (A (b i)) (B (b i)) : ℂ)

/-- The defining family of `hsInner` is absolutely summable: `2‖⟪A e, B e⟫‖ ≤ ‖A e‖² + ‖B e‖²`
by Cauchy–Schwarz. -/
theorem summable_hsInner {A B : H →L[ℂ] H} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (b : HilbertBasis ι ℂ H) : Summable fun i => (inner ℂ (A (b i)) (B (b i)) : ℂ) := by
  refine Summable.of_norm_bounded (g := fun i => (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2)
    (((hA.summable_norm_sq b).add (hB.summable_norm_sq b)).div_const 2) fun i => ?_
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (A (b i)) (B (b i))
  nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]

/-- For a Hilbert–Schmidt `A`, the squared matrix elements `‖⟪fⱼ, A eᵢ⟫‖²` are summable over
the **pair** `(i, j)`: summing over `j` first gives `‖A eᵢ‖²` by Parseval, and those sum. -/
private lemma summable_sq_inner_prod {A : H →L[ℂ] H} (hA : IsHilbertSchmidt A)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    Summable fun p : ι × κ => ‖inner ℂ (c p.2) (A (b p.1))‖ ^ 2 := by
  refine (summable_prod_of_nonneg fun p => by positivity).mpr ⟨fun i => ?_, ?_⟩
  · exact (c.hasSum_norm_sq_inner (A (b i))).summable
  · exact (hA.summable_norm_sq b).congr fun i => ((c.hasSum_norm_sq_inner (A (b i))).tsum_eq).symm

/-- **`⟪A, B⟫_HS` in the basis `b` equals `⟪B⋆, A⋆⟫_HS` in the basis `c`** — for *any* two
bases, and any two Hilbert–Schmidt operators.

Expand each `⟪A eᵢ, B eᵢ⟫` by Parseval in `c`, exchange the two summations (legitimate: the
double family is absolutely summable), and move `A` and `B` across the inner products.  This
is the exact analogue of `hsSum_adjoint`, and `hsInner_eq_hsInner` deduces basis independence
from it in the same way. -/
theorem hsInner_eq_hsInner_adjoint {A B : H →L[ℂ] H} (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    hsInner A B b =
      hsInner (ContinuousLinearMap.adjoint B) (ContinuousLinearMap.adjoint A) c := by
  set f : ι → κ → ℂ := fun i j => inner ℂ (A (b i)) (c j) * inner ℂ (c j) (B (b i)) with hf
  have hsummable : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded (g := fun p : ι × κ =>
        (‖inner ℂ (c p.2) (A (b p.1))‖ ^ 2 + ‖inner ℂ (c p.2) (B (b p.1))‖ ^ 2) / 2)
      (((summable_sq_inner_prod hA b c).add (summable_sq_inner_prod hB b c)).div_const 2) ?_
    rintro ⟨i, j⟩
    have hsymm : ‖(inner ℂ (A (b i)) (c j) : ℂ)‖ = ‖(inner ℂ (c j) (A (b i)) : ℂ)‖ := by
      rw [← inner_conj_symm (𝕜 := ℂ), RCLike.norm_conj]
    simp only [hf, Function.uncurry_apply_pair, norm_mul, hsymm]
    nlinarith [sq_nonneg (‖(inner ℂ (c j) (A (b i)) : ℂ)‖ - ‖(inner ℂ (c j) (B (b i)) : ℂ)‖),
      norm_nonneg (inner ℂ (c j) (A (b i)) : ℂ), norm_nonneg (inner ℂ (c j) (B (b i)) : ℂ)]
  calc hsInner A B b
      = ∑' (i : ι) (j : κ), f i j :=
        tsum_congr fun i => ((c.hasSum_inner_mul_inner (A (b i)) (B (b i))).tsum_eq).symm
    _ = ∑' (j : κ) (i : ι), f i j := hsummable.tsum_comm.symm
    _ = hsInner (ContinuousLinearMap.adjoint B) (ContinuousLinearMap.adjoint A) c := by
        refine tsum_congr fun j => ?_
        refine (tsum_congr fun i => ?_).trans
          (b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint B (c j))
            (ContinuousLinearMap.adjoint A (c j))).tsum_eq
        simp only [hf]
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          mul_comm]

/-- **The Hilbert–Schmidt inner product does not depend on the basis.**  Apply
`hsInner_eq_hsInner_adjoint` twice, with `(b, c)` and with `(c, c)`: both give `⟪B⋆, A⋆⟫_HS`
computed in `c`. -/
theorem hsInner_eq_hsInner {A B : H →L[ℂ] H} (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    hsInner A B b = hsInner A B c :=
  (hsInner_eq_hsInner_adjoint hA hB b c).trans (hsInner_eq_hsInner_adjoint hA hB c c).symm

/-! ### The trace -/

/-- The two Hilbert–Schmidt factors of `T`: `√|T| U⋆` on the left, `√|T|` on the right. -/
noncomputable def traceLeftFactor (T : H →L[ℂ] H) : H →L[ℂ] H :=
  absSqrt T * ContinuousLinearMap.adjoint (polar T)

/-- The right Hilbert–Schmidt factor `√|T|` of `T`. -/
noncomputable def traceRightFactor (T : H →L[ℂ] H) : H →L[ℂ] H := absSqrt T

/-- The right factor `√|T|` has Hilbert–Schmidt norm `‖T‖₁`, by the very definition of the
trace norm. -/
theorem hsNormSq_traceRightFactor (T : H →L[ℂ] H) :
    hsNormSq (traceRightFactor T) = traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [hsNormSq_eq _ b]
  exact hsSum_absSqrt T b

/-- The left factor `√|T| U⋆` has Hilbert–Schmidt norm at most `‖T‖₁`, `U⋆` being a
contraction. -/
theorem hsNormSq_traceLeftFactor_le (T : H →L[ℂ] H) :
    hsNormSq (traceLeftFactor T) ≤ traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [hsNormSq_eq _ b, traceLeftFactor, ← hsSum_absSqrt T b]
  refine hsSum_mul_right_le ?_ b
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_polar_le T

/-- For a trace-class `T` both factors are Hilbert–Schmidt. -/
theorem IsTraceClass.isHilbertSchmidt_factors {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsHilbertSchmidt (traceLeftFactor T) ∧ IsHilbertSchmidt (traceRightFactor T) :=
  ⟨ne_top_of_le_ne_top hT (hsNormSq_traceLeftFactor_le T),
    by rw [IsHilbertSchmidt, hsNormSq_traceRightFactor]; exact hT⟩

/-- The diagonal matrix elements of `T` are those of the pair of Hilbert–Schmidt factors:
this is `inner_diag_eq`, repackaged. -/
theorem tsum_inner_diag_eq_hsInner (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    ∑' i, (inner ℂ (b i) (T (b i)) : ℂ) = hsInner (traceLeftFactor T) (traceRightFactor T) b := by
  refine tsum_congr fun i => ?_
  rw [inner_diag_eq T (b i), traceLeftFactor, traceRightFactor, mul_apply_eq_comp]

/-- A Hilbert basis of `H`, chosen once and for all.  The trace is defined by summing along
it; `trace_eq_tsum` then shows the choice was immaterial. -/
noncomputable def chosenBasis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : HilbertBasis (exists_hilbertBasis ℂ H).choose ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

/-- **The trace** `tr T = ∑ᵢ ⟪eᵢ, T eᵢ⟫`, summed along a Hilbert basis fixed once and for
all.  `trace_eq_tsum` shows that for trace-class `T` any other basis gives the same answer. -/
noncomputable def trace (T : H →L[ℂ] H) : ℂ :=
  ∑' i, (inner ℂ (chosenBasis H i) (T (chosenBasis H i)) : ℂ)

/-- `trace` unfolded along the chosen basis. -/
theorem trace_def (T : H →L[ℂ] H) :
    trace T = ∑' i, (inner ℂ (chosenBasis H i) (T (chosenBasis H i)) : ℂ) := rfl

/-- **`tr T = ∑ᵢ ⟪eᵢ, T eᵢ⟫` in any Hilbert basis** (A1).  Both sides are the
Hilbert–Schmidt inner product of the two factors of `T`, which is basis independent. -/
theorem trace_eq_tsum {T : H →L[ℂ] H} (hT : IsTraceClass T) (b : HilbertBasis ι ℂ H) :
    trace T = ∑' i, (inner ℂ (b i) (T (b i)) : ℂ) := by
  obtain ⟨hL, hR⟩ := hT.isHilbertSchmidt_factors
  rw [trace, tsum_inner_diag_eq_hsInner T, tsum_inner_diag_eq_hsInner T b]
  exact hsInner_eq_hsInner hL hR _ b

/-- The family `⟪eᵢ, T eᵢ⟫` defining the trace is absolutely summable, by
`tsum_enorm_inner_le_traceNorm`. -/
theorem IsTraceClass.summable_inner_diag {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (b : HilbertBasis ι ℂ H) : Summable fun i => (inner ℂ (b i) (T (b i)) : ℂ) := by
  have h : ∑' i, ((‖inner ℂ (b i) (T (b i))‖₊ : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top hT (tsum_enorm_inner_le_traceNorm T b)
  have hnn : Summable fun i => ‖(inner ℂ (b i) (T (b i)) : ℂ)‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp h
  exact Summable.of_nnnorm hnn

@[simp] theorem trace_zero : trace (0 : H →L[ℂ] H) = 0 := by simp [trace]

/-- **The trace is additive.**  Both families are summable, so the sums split. -/
theorem trace_add {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    trace (S + T) = trace S + trace T := by
  have hsplit : ∀ i, (inner ℂ (chosenBasis H i) ((S + T) (chosenBasis H i)) : ℂ) =
      inner ℂ (chosenBasis H i) (S (chosenBasis H i)) +
        inner ℂ (chosenBasis H i) (T (chosenBasis H i)) := by
    intro i
    rw [add_apply, inner_add_right]
  rw [trace_def, trace_def, trace_def, tsum_congr hsplit]
  exact (hS.summable_inner_diag _).tsum_add (hT.summable_inner_diag _)

/-- **The trace is homogeneous.**  No summability is needed: `tsum_mul_left` holds
unconditionally over a field. -/
theorem trace_smul (a : ℂ) (T : H →L[ℂ] H) : trace (a • T) = a * trace T := by
  have hsplit : ∀ i, (inner ℂ (chosenBasis H i) ((a • T) (chosenBasis H i)) : ℂ) =
      a * inner ℂ (chosenBasis H i) (T (chosenBasis H i)) := by
    intro i
    rw [smul_apply, inner_smul_right]
  rw [trace_def, trace_def, tsum_congr hsplit, tsum_mul_left]

/-! ### The trace of a positive operator -/

/-- The quadratic form of a positive operator is **real**: `P` is self-adjoint, so
`⟪x, P x⟫ = ⟪P x, x⟫` is its own conjugate. -/
theorem inner_eq_re_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (x : H) :
    (inner ℂ x (P x) : ℂ) = (RCLike.re (inner ℂ x (P x)) : ℝ) := by
  have hsa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg hP
  have h : (starRingEnd ℂ) (inner ℂ x (P x) : ℂ) = inner ℂ x (P x) := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left P, hsa.adjoint_eq]
  exact (Complex.conj_eq_iff_re.mp h).symm

omit [CompleteSpace H] in
/-- `‖(r : ℂ)‖ = r` in `ℝ≥0∞`, for a nonnegative real `r`. -/
private lemma enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ((‖((r : ℝ) : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
  rw [← enorm_eq_nnnorm, ← ofReal_norm]
  simp [abs_of_nonneg hr]

/-- For a positive operator the modulus of a diagonal matrix element is its real part; this is
what turns the `ℝ≥0∞`-valued `posTrace` into an `ℝ≥0∞`-valued sum of *moduli*. -/
theorem enorm_inner_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (x : H) :
    (‖(inner ℂ x (P x) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (RCLike.re (inner ℂ x (P x))) := by
  have hre : 0 ≤ RCLike.re (inner ℂ x (P x)) := re_inner_nonneg_of_nonneg hP x
  conv_lhs => rw [inner_eq_re_of_nonneg hP x]
  exact enorm_ofReal_of_nonneg hre

/-- **`tr P = posTrace P` for a positive trace-class `P`**, the `ℝ≥0∞`-valued trace read as a
real number. -/
theorem trace_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (hPtc : IsTraceClass P) :
    trace P = ((posTrace P).toReal : ℝ) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hre : ∀ i, (inner ℂ (b i) (P (b i)) : ℂ) = ((RCLike.re (inner ℂ (b i) (P (b i))) : ℝ) : ℂ) :=
    fun i => inner_eq_re_of_nonneg hP (b i)
  have hsum : Summable fun i => RCLike.re (inner ℂ (b i) (P (b i))) := by
    have := hPtc.summable_inner_diag b
    simpa using (Complex.reCLM.summable this)
  have hposTrace : (posTrace P).toReal = ∑' i, RCLike.re (inner ℂ (b i) (P (b i))) := by
    rw [posTrace_eq_tsum_re_inner hP b, ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top]
    exact tsum_congr fun i =>
      ENNReal.toReal_ofReal (re_inner_nonneg_of_nonneg hP (b i))
  rw [trace_eq_tsum hPtc b, tsum_congr hre, hposTrace]
  exact (Complex.ofRealCLM.map_tsum hsum).symm

/-- **A density operator has unit trace**, for the `ℂ`-valued trace.  This is the bridge
between `IsDensityOperator` — stated with the `ℝ≥0∞`-valued `posTrace` — and the trace that
the Lindblad equation is written with. -/
theorem trace_of_isDensityOperator {ρ : H →L[ℂ] H} (h : IsDensityOperator ρ) : trace ρ = 1 := by
  rw [trace_of_nonneg h.nonneg h.isTraceClass, h.trace_eq_one]
  simp

/-! ### The trace norm as a supremum -/

/-- `‖T‖₁ = ∑ᵢ ‖⟪eᵢ, U⋆ T eᵢ⟫‖` where `U = polar T`: unfold `‖T‖₁ = tr |T|` and use
`U⋆ T = |T|`.  This holds with **no** trace-class hypothesis, both sides being `ℝ≥0∞`-valued,
which is precisely what makes the triangle inequality below unconditional. -/
theorem traceNorm_eq_tsum_enorm_inner_polar (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    traceNorm T = ∑' i, (‖(inner ℂ (b i) ((star (polar T) * T) (b i)) : ℂ)‖₊ : ℝ≥0∞) := by
  rw [traceNorm_eq_tsum_re_inner T b]
  refine tsum_congr fun i => ?_
  rw [polar_star_mul]
  exact (enorm_inner_of_nonneg (CFC.abs_nonneg T) (b i)).symm

/-- **The triangle inequality for the trace norm** — the keystone, and the whole point of the
variational formula.

It is *not* reachable from the definition `‖T‖₁ = tr |T|`, because `|S + T|` has nothing to do
with `|S|` and `|T|`.  But with `V = polar (S+T)⋆` one has `‖S + T‖₁ = ∑ᵢ ‖⟪eᵢ, V (S+T) eᵢ⟫‖`,
and that splits termwise into the two sums `∑ᵢ ‖⟪eᵢ, V S eᵢ⟫‖` and `∑ᵢ ‖⟪eᵢ, V T eᵢ⟫‖`, each
bounded by the corresponding trace norm because `V` is a contraction.  Everything happens in
`ℝ≥0∞`, so no operator is required to be trace class. -/
theorem traceNorm_add_le (S T : H →L[ℂ] H) :
    traceNorm (S + T) ≤ traceNorm S + traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  set V := star (polar (S + T)) with hVdef
  have hV : ‖V‖ ≤ 1 := norm_star_polar_le _
  have hterm : ∀ i, (‖(inner ℂ (b i) ((V * (S + T)) (b i)) : ℂ)‖₊ : ℝ≥0∞) ≤
      (‖(inner ℂ (b i) ((V * S) (b i)) : ℂ)‖₊ : ℝ≥0∞) +
        (‖(inner ℂ (b i) ((V * T) (b i)) : ℂ)‖₊ : ℝ≥0∞) := by
    intro i
    have hsplit : (inner ℂ (b i) ((V * (S + T)) (b i)) : ℂ) =
        inner ℂ (b i) ((V * S) (b i)) + inner ℂ (b i) ((V * T) (b i)) := by
      rw [mul_add, add_apply, inner_add_right]
    rw [hsplit, ← ENNReal.coe_add]
    exact_mod_cast nnnorm_add_le _ _
  calc traceNorm (S + T)
      = ∑' i, (‖(inner ℂ (b i) ((V * (S + T)) (b i)) : ℂ)‖₊ : ℝ≥0∞) :=
        traceNorm_eq_tsum_enorm_inner_polar _ b
    _ ≤ ∑' i, ((‖(inner ℂ (b i) ((V * S) (b i)) : ℂ)‖₊ : ℝ≥0∞) +
        (‖(inner ℂ (b i) ((V * T) (b i)) : ℂ)‖₊ : ℝ≥0∞)) := ENNReal.tsum_le_tsum hterm
    _ = (∑' i, (‖(inner ℂ (b i) ((V * S) (b i)) : ℂ)‖₊ : ℝ≥0∞)) +
        ∑' i, (‖(inner ℂ (b i) ((V * T) (b i)) : ℂ)‖₊ : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ traceNorm S + traceNorm T :=
        add_le_add (tsum_enorm_inner_comp_le_traceNorm S hV b)
          (tsum_enorm_inner_comp_le_traceNorm T hV b)

/-- **`‖V T‖₁ ≤ ‖T‖₁` for a contraction `V`**: half of the ideal property (A4).

`|V T| = W⋆ V T` for `W = polar (V T)`, and `W⋆ V` is again a contraction. -/
theorem traceNorm_mul_le_of_norm_le_one {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (T : H →L[ℂ] H) :
    traceNorm (V * T) ≤ traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  set W := star (polar (V * T)) with hWdef
  have hW : ‖W * V‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    simpa using mul_le_mul (norm_star_polar_le _) hV (norm_nonneg _) zero_le_one
  rw [traceNorm_eq_tsum_enorm_inner_polar (V * T) b, ← hWdef]
  have hassoc : ∀ i, (‖(inner ℂ (b i) ((W * (V * T)) (b i)) : ℂ)‖₊ : ℝ≥0∞) =
      (‖(inner ℂ (b i) (((W * V) * T) (b i)) : ℂ)‖₊ : ℝ≥0∞) := by
    intro i
    rw [mul_assoc]
  rw [tsum_congr hassoc]
  exact tsum_enorm_inner_comp_le_traceNorm T hW b

/-- The trace norm of a contraction times `T` is finite whenever `T`'s is. -/
theorem IsTraceClass.mul_of_norm_le_one {T : H →L[ℂ] H} (hT : IsTraceClass T) {V : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) : IsTraceClass (V * T) :=
  ne_top_of_le_ne_top hT (traceNorm_mul_le_of_norm_le_one hV T)

/-- **`‖tr (V T)‖ ≤ ‖T‖₁` for every contraction `V`** — the easy half of the variational
formula, by `tsum_enorm_inner_comp_le_traceNorm` and the triangle inequality for sums. -/
theorem enorm_trace_mul_le {T : H →L[ℂ] H} (hT : IsTraceClass T) {V : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) : (‖trace (V * T)‖₊ : ℝ≥0∞) ≤ traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hbound := tsum_enorm_inner_comp_le_traceNorm T hV b
  rw [trace_eq_tsum (hT.mul_of_norm_le_one hV) b, ← enorm_eq_nnnorm]
  refine le_trans enorm_tsum_le_tsum_enorm ?_
  simpa only [enorm_eq_nnnorm] using hbound

/-- **The supremum in the variational formula is attained at `V = U⋆`**, `U = polar T`:
`U⋆ T = |T|` is positive, so its trace is the real number `‖T‖₁`. -/
theorem traceNorm_eq_enorm_trace {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    traceNorm T = (‖trace (star (polar T) * T)‖₊ : ℝ≥0∞) := by
  have habs : star (polar T) * T = CFC.abs T := polar_star_mul T
  have habs_tc : IsTraceClass (CFC.abs T) := by
    rw [IsTraceClass, traceNorm, CFC.abs_of_nonneg _ (CFC.abs_nonneg T)]
    exact hT
  rw [habs, trace_of_nonneg (CFC.abs_nonneg T) habs_tc]
  have hposTrace : posTrace (CFC.abs T) = traceNorm T := rfl
  rw [hposTrace, enorm_ofReal_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hT]

/-- **The variational formula for the trace norm** (A2):
`‖T‖₁ = sup { ‖tr (V T)‖ : ‖V‖ ≤ 1 }`, as an equality in `ℝ≥0∞`. -/
theorem traceNorm_eq_iSup {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    traceNorm T = ⨆ (V : H →L[ℂ] H) (_ : ‖V‖ ≤ 1), (‖trace (V * T)‖₊ : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun V => iSup_le fun hV => enorm_trace_mul_le hT hV)
  exact le_iSup_of_le (star (polar T))
    (le_iSup_of_le (norm_star_polar_le T) (traceNorm_eq_enorm_trace hT).le)

/-! ### Homogeneity -/

/-- The positive trace is homogeneous for nonnegative real scalars. -/
theorem posTrace_smul {r : ℝ} (hr : 0 ≤ r) {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    posTrace (r • P) = ENNReal.ofReal r * posTrace P := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [posTrace_eq_tsum_re_inner (smul_nonneg hr hP) b, posTrace_eq_tsum_re_inner hP b,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hval : RCLike.re (inner ℂ (b i) ((r • P) (b i))) =
      r * RCLike.re (inner ℂ (b i) (P (b i))) := by
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right]
    simp
  rw [hval, ENNReal.ofReal_mul hr]

/-- **`‖c • T‖₁ = ‖c‖ ‖T‖₁`**: `|c • T| = ‖c‖ • |T|` in the functional calculus, and
`posTrace` is homogeneous. -/
theorem traceNorm_smul (c : ℂ) (T : H →L[ℂ] H) :
    traceNorm (c • T) = (‖c‖₊ : ℝ≥0∞) * traceNorm T := by
  rw [traceNorm, traceNorm, CFC.abs_smul, posTrace_smul (norm_nonneg c) (CFC.abs_nonneg T),
    ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

/-! ### The ideal property, and cyclicity of the trace -/

/-- **`‖V T‖₁ ≤ ‖V‖ ‖T‖₁`** (A4, on the left).  Rescale `V` to a contraction and apply
`traceNorm_mul_le_of_norm_le_one` together with the homogeneity of the trace norm. -/
theorem traceNorm_mul_le (V T : H →L[ℂ] H) :
    traceNorm (V * T) ≤ (‖V‖₊ : ℝ≥0∞) * traceNorm T := by
  rcases eq_or_ne V 0 with rfl | hV
  · simp [traceNorm, CFC.abs_zero]
  have hVpos : (0 : ℝ) < ‖V‖ := norm_pos_iff.mpr hV
  set W : H →L[ℂ] H := ((‖V‖⁻¹ : ℝ) : ℂ) • V with hW
  have hWnorm : ‖W‖ ≤ 1 := by
    rw [hW, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hVpos.ne']
  have hVW : V * T = ((‖V‖ : ℝ) : ℂ) • (W * T) := by
    rw [hW, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hVpos.ne']
    simp
  rw [hVW, traceNorm_smul]
  have hcoe : ‖(((‖V‖ : ℝ)) : ℂ)‖₊ = ‖V‖₊ := by
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, Complex.norm_real, norm_norm]
  rw [hcoe]
  have hle := traceNorm_mul_le_of_norm_le_one hWnorm T
  gcongr

/-- **`‖T R‖₁ ≤ ‖T‖₁` for a contraction `R`**: the ideal property on the right.

`|T R| = W⋆ T R` for `W = polar (T R)`, and the sandwich bound
`∑ᵢ ‖⟪eᵢ, Q T R eᵢ⟫‖ ≤ ‖T‖₁` applies with `Q = W⋆` on the left and `R` on the right. -/
theorem traceNorm_mul_right_le_of_norm_le_one (T : H →L[ℂ] H) {R : H →L[ℂ] H} (hR : ‖R‖ ≤ 1) :
    traceNorm (T * R) ≤ traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  set W := star (polar (T * R)) with hWdef
  rw [traceNorm_eq_tsum_enorm_inner_polar (T * R) b, ← hWdef]
  have hassoc : ∀ i, (‖(inner ℂ (b i) ((W * (T * R)) (b i)) : ℂ)‖₊ : ℝ≥0∞) =
      (‖(inner ℂ (b i) ((W * T * R) (b i)) : ℂ)‖₊ : ℝ≥0∞) := by
    intro i
    rw [mul_assoc]
  rw [tsum_congr hassoc]
  exact tsum_enorm_inner_sandwich_le_traceNorm T (norm_star_polar_le _) hR b

/-- **`‖T V‖₁ ≤ ‖T‖₁ ‖V‖`** (A4, on the right).  Rescale `V` to a contraction, as on the
left. -/
theorem traceNorm_mul_right_le (T V : H →L[ℂ] H) :
    traceNorm (T * V) ≤ traceNorm T * (‖V‖₊ : ℝ≥0∞) := by
  rcases eq_or_ne V 0 with rfl | hV
  · simp [traceNorm, CFC.abs_zero]
  have hVpos : (0 : ℝ) < ‖V‖ := norm_pos_iff.mpr hV
  set W : H →L[ℂ] H := ((‖V‖⁻¹ : ℝ) : ℂ) • V with hW
  have hWnorm : ‖W‖ ≤ 1 := by
    rw [hW, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hVpos.ne']
  have hVW : T * V = ((‖V‖ : ℝ) : ℂ) • (T * W) := by
    rw [hW, mul_smul_comm, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hVpos.ne']
    simp
  rw [hVW, traceNorm_smul]
  have hcoe : ‖(((‖V‖ : ℝ)) : ℂ)‖₊ = ‖V‖₊ := by
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, Complex.norm_real, norm_norm]
  rw [hcoe, mul_comm]
  have hle := traceNorm_mul_right_le_of_norm_le_one T hWnorm
  gcongr

/-- **The trace-class operators are a two-sided ideal**: left multiplication by a bounded
operator preserves trace class. -/
theorem IsTraceClass.mul_left {T : H →L[ℂ] H} (hT : IsTraceClass T) (V : H →L[ℂ] H) :
    IsTraceClass (V * T) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hT) (traceNorm_mul_le V T)

/-- Right multiplication by a bounded operator preserves trace class. -/
theorem IsTraceClass.mul_right {T : H →L[ℂ] H} (hT : IsTraceClass T) (V : H →L[ℂ] H) :
    IsTraceClass (T * V) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hT ENNReal.coe_ne_top) (traceNorm_mul_right_le T V)

/-- Composing a Hilbert–Schmidt operator with a bounded one on the left keeps it
Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.mul_left {A : H →L[ℂ] H} (hA : IsHilbertSchmidt A) (R : H →L[ℂ] H) :
    IsHilbertSchmidt (R * A) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [IsHilbertSchmidt, hsNormSq_eq _ b] at hA ⊢
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hA) (hsSum_mul_left_le_mul R A b)

/-- Composing a Hilbert–Schmidt operator with a bounded one on the right keeps it
Hilbert–Schmidt. -/
theorem IsHilbertSchmidt.mul_right {A : H →L[ℂ] H} (hA : IsHilbertSchmidt A) (R : H →L[ℂ] H) :
    IsHilbertSchmidt (A * R) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [IsHilbertSchmidt, hsNormSq_eq _ b] at hA ⊢
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hA) (hsSum_mul_right_le_mul A R b)

/-- `tr (P Q) = ⟪P⋆, Q⟫_HS`: moving `P` across the inner product turns the diagonal matrix
elements of `P Q` into those of the Hilbert–Schmidt pairing.  No hypotheses: both sides are
the same `tsum`. -/
theorem trace_mul_eq_hsInner (P Q : H →L[ℂ] H) :
    trace (P * Q) = hsInner (ContinuousLinearMap.adjoint P) Q (chosenBasis H) := by
  rw [trace_def]
  refine tsum_congr fun i => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]

/-- **Cyclicity for Hilbert–Schmidt operators:** `tr (P Q) = tr (Q P)`.

This is `hsInner_eq_hsInner_adjoint` with both bases equal: `⟪P⋆, Q⟫_HS = ⟪Q⋆, P⟫_HS`. -/
theorem trace_mul_comm_of_isHilbertSchmidt {P Q : H →L[ℂ] H} (hP : IsHilbertSchmidt P)
    (hQ : IsHilbertSchmidt Q) : trace (P * Q) = trace (Q * P) := by
  rw [trace_mul_eq_hsInner, trace_mul_eq_hsInner]
  have h := hsInner_eq_hsInner_adjoint hP.adjoint hQ (chosenBasis H) (chosenBasis H)
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- **Cyclicity of the trace** (A5): `tr (A B) = tr (B A)` for `A` trace class and `B`
bounded.

Split `A = X Y` with `X = U √|A|` and `Y = √|A|` both Hilbert–Schmidt.  Then `A B = X (Y B)`
and `B A = (B X) Y`, and each of the four factors is Hilbert–Schmidt, so the Hilbert–Schmidt
cyclicity applies twice and both traces collapse to `tr (Y B X)`. -/
theorem trace_mul_comm {A : H →L[ℂ] H} (hA : IsTraceClass A) (B : H →L[ℂ] H) :
    trace (A * B) = trace (B * A) := by
  set X : H →L[ℂ] H := polar A * absSqrt A with hX
  set Y : H →L[ℂ] H := absSqrt A with hY
  have hfac : A = X * Y := by
    rw [hX, hY, mul_assoc, absSqrt_mul_absSqrt, polar_mul_abs]
  have hYhs : IsHilbertSchmidt Y := by
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
    rw [IsHilbertSchmidt, hsNormSq_eq _ b, hY, hsSum_absSqrt A b]
    exact hA
  have hXhs : IsHilbertSchmidt X := by
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
    rw [IsHilbertSchmidt, hsNormSq_eq _ b, hX]
    refine ne_top_of_le_ne_top ?_ (hsSum_mul_left_le (norm_polar_le A) b)
    rw [hsSum_absSqrt A b]
    exact hA
  calc trace (A * B)
      = trace (X * (Y * B)) := by rw [hfac, mul_assoc]
    _ = trace ((Y * B) * X) := trace_mul_comm_of_isHilbertSchmidt hXhs (hYhs.mul_right B)
    _ = trace (Y * (B * X)) := by rw [mul_assoc]
    _ = trace ((B * X) * Y) := trace_mul_comm_of_isHilbertSchmidt hYhs (hXhs.mul_left B)
    _ = trace (B * A) := by rw [hfac, mul_assoc]

/-! ### Finite sums and differences -/

/-- A finite sum of trace-class operators is trace class. -/
theorem isTraceClass_finsetSum {ι : Type*} (s : Finset ι) {f : ι → H →L[ℂ] H}
    (h : ∀ i ∈ s, IsTraceClass (f i)) : IsTraceClass (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine ne_top_of_le_ne_top ?_ (traceNorm_add_le _ _)
      exact ENNReal.add_ne_top.mpr ⟨h a (Finset.mem_insert_self a s),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

/-- The trace is additive on finite sums of trace-class operators. -/
theorem trace_finsetSum {ι : Type*} (s : Finset ι) {f : ι → H →L[ℂ] H}
    (h : ∀ i ∈ s, IsTraceClass (f i)) : trace (∑ i ∈ s, f i) = ∑ i ∈ s, trace (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        trace_add (h a (Finset.mem_insert_self a s))
          (isTraceClass_finsetSum s fun i hi => h i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- The trace is additive on differences of trace-class operators. -/
theorem trace_sub' {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    trace (S - T) = trace S - trace T := by
  have hsmul : IsTraceClass ((-1 : ℂ) • T) := by
    rw [IsTraceClass, traceNorm_smul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hT
  have h : S - T = S + (-1 : ℂ) • T := by module
  rw [h, trace_add hS hsmul, trace_smul]
  ring

/-- **Moving a two-sided compression across the trace pairing**: `tr (Q ρ Q B) = tr (ρ Q B Q)`. -/
theorem trace_sandwich_mul {T : H →L[ℂ] H} (hT : IsTraceClass T) (Q B : H →L[ℂ] H) :
    trace ((Q * T * Q) * B) = trace (T * (Q * B * Q)) := by
  have hQρ : IsTraceClass (Q * T) := hT.mul_left Q
  calc trace ((Q * T * Q) * B) = trace ((Q * T) * (Q * B)) := by
        rw [mul_assoc, mul_assoc]
    _ = trace ((Q * B) * (Q * T)) := trace_mul_comm hQρ _
    _ = trace ((Q * B * Q) * T) := by rw [mul_assoc (Q * B) Q, mul_assoc]
    _ = trace (T * (Q * B * Q)) := (trace_mul_comm hT _).symm
