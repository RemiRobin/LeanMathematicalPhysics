/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Jordan
import MathematicalPhysics.TraceClass.Sandwich

/-!
# Finite-rank operators are dense in `𝓢¹(H)`

Fix a Hilbert basis `(eₙ)` of `H` and let `Q_M = ∑_{n ≤ M} |eₙ⟩⟨eₙ|` be the orthogonal
projection onto the first `M + 1` basis vectors.  This file proves

`‖T - Q_M T Q_M‖₁ → 0`

for every trace-class `T`, and deduces that the span of the matrix units `|eₘ⟩⟨eₙ|` is **dense**
in `𝓢¹(H)`.  Density of that span is what Lumer–Phillips needs of the domain of the Lindblad
generator.

## The estimate

Splitting `T - Q_M T Q_M = (1 - Q_M) T + Q_M T (1 - Q_M)` and using `‖Q_M‖ ≤ 1` and
`‖X⋆‖₁ = ‖X‖₁` reduces everything to `‖(1 - Q_M) X‖₁ → 0` for a trace-class `X`.

There is **no** decay to exploit — `1 - Q_M` does not go to zero in any operator topology — so
the smallness must come from `X`.  It does, through the Hilbert–Schmidt factorisation
`X = L⋆ R` of `Trace.lean`, with `L = √|X| U⋆` and `R = √|X|`:

`(1 - Q_M) X = ((1 - Q_M) L⋆) · R`,

and a weighted Cauchy–Schwarz (`two_mul_traceNorm_mul_le`) bounds `2‖AB‖₁` by
`t ‖A⋆‖₂² + s ‖B‖₂²` for any `t s = 1`.  Here `‖A⋆‖₂² = ∑_{n > M} ‖L eₙ‖²` is the **tail** of a
convergent series, because `L` is Hilbert–Schmidt; and `‖B‖₂² = ‖X‖₁` is fixed.  Optimising `t`
gives the limit.

The weight `t` is not decoration: with `t = s = 1` the bound `½(εₘ + ‖X‖₁)` does not tend to
zero.

## Main results

* `two_mul_traceNorm_mul_le` — `2‖AB‖₁ ≤ t‖A⋆‖₂² + s‖B‖₂²` for `t s = 1`; the trace-class
  Cauchy–Schwarz inequality in the form that avoids square roots in `ℝ≥0∞`.
* `tendsto_traceNorm_tail_mul` — `‖(1 - Q_M) X‖₁ → 0`.
* `tendsto_norm_sub_sandwich_basisProj`, `tendsto_traceNorm_sub_sandwich_basisProj` —
  `‖T - Q_M T Q_M‖₁ → 0`, for the norm of `𝓢¹(H)` and for `traceNorm` itself.
* `dense_of_forall_rankOne_mem` — a submodule of `𝓢¹(H)` containing every `|eₘ⟩⟨eₙ|` is dense.
* `dense_span_rankOneTC` — the span of the matrix units is dense in `𝓢¹(H)`.
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### A weighted Cauchy–Schwarz bound for the trace norm of a product -/

/-- `2ab ≤ t a² + s b²` whenever `t s = 1` and `t ≥ 0`: expand `t (a - s b)² ≥ 0`. -/
private lemma two_mul_le_weighted {t s a b : ℝ} (ht : 0 ≤ t) (hts : t * s = 1) :
    2 * (a * b) ≤ t * a ^ 2 + s * b ^ 2 := by
  have expand : t * (a - s * b) ^ 2
      = t * a ^ 2 - 2 * (t * s) * (a * b) + (t * s) * (s * b ^ 2) := by ring
  rw [hts] at expand
  nlinarith [mul_nonneg ht (sq_nonneg (a - s * b))]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The weighted Cauchy–Schwarz inequality, transported to `ℝ≥0∞`. -/
private lemma two_mul_enorm_le_weighted {z : ℂ} {u v : H} (hcs : ‖z‖ ≤ ‖u‖ * ‖v‖) {t s : ℝ≥0}
    (hts : t * s = 1) :
    2 * (‖z‖₊ : ℝ≥0∞) ≤ (t : ℝ≥0∞) * (‖u‖₊ : ℝ≥0∞) ^ 2 + (s : ℝ≥0∞) * (‖v‖₊ : ℝ≥0∞) ^ 2 := by
  have hnn : 2 * ‖z‖₊ ≤ t * ‖u‖₊ ^ 2 + s * ‖v‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hw := two_mul_le_weighted (t := (t : ℝ)) (s := (s : ℝ)) t.coe_nonneg
      (by exact_mod_cast hts) (a := ‖u‖) (b := ‖v‖)
    linarith
  calc (2 : ℝ≥0∞) * (‖z‖₊ : ℝ≥0∞) = ((2 * ‖z‖₊ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((t * ‖u‖₊ ^ 2 + s * ‖v‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hnn
    _ = (t : ℝ≥0∞) * (‖u‖₊ : ℝ≥0∞) ^ 2 + (s : ℝ≥0∞) * (‖v‖₊ : ℝ≥0∞) ^ 2 := by push_cast; ring

/-- **`2 ‖A B‖₁ ≤ t ‖A⋆‖₂² + s ‖B‖₂²`** for any weights with `t s = 1`.

This is `‖AB‖₁ ≤ ‖A⋆‖₂ ‖B‖₂` with the square roots — which `ℝ≥0∞` makes painful — replaced by
a free weight.  The proof is the one of `traceNorm_add_le`: write `‖AB‖₁ = ∑ᵢ ‖⟪eᵢ, W A B eᵢ⟫‖`
with `W = (polar (AB))⋆` a contraction, move `W A` across the inner product, and apply
Cauchy–Schwarz termwise. -/
theorem two_mul_traceNorm_mul_le (A B : H →L[ℂ] H) {t s : ℝ≥0} (hts : t * s = 1) :
    2 * traceNorm (A * B) ≤ (t : ℝ≥0∞) * hsNormSq (star A) + (s : ℝ≥0∞) * hsNormSq B := by
  obtain ⟨w, bas, -⟩ := exists_hilbertBasis ℂ H
  have hadj : ∀ i, (inner ℂ (bas i) ((star (polar (A * B)) * (A * B)) (bas i)) : ℂ)
      = inner ℂ ((star A * polar (A * B)) (bas i)) (B (bas i)) := by
    intro i
    have h1 : (star (polar (A * B)) * (A * B)) (bas i)
        = (star (polar (A * B)) * A) (B (bas i)) := by
      simp only [mul_apply_eq_comp]
    have h2 : ContinuousLinearMap.adjoint (star (polar (A * B)) * A)
        = star A * polar (A * B) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star]
    rw [h1, ← ContinuousLinearMap.adjoint_inner_left, h2]
  have hpt : ∀ i, 2 * (‖(inner ℂ (bas i) ((star (polar (A * B)) * (A * B)) (bas i)) : ℂ)‖₊ :
        ℝ≥0∞)
      ≤ (t : ℝ≥0∞) * (‖(star A * polar (A * B)) (bas i)‖₊ : ℝ≥0∞) ^ 2
        + (s : ℝ≥0∞) * (‖B (bas i)‖₊ : ℝ≥0∞) ^ 2 := by
    intro i
    refine two_mul_enorm_le_weighted ?_ hts
    rw [hadj i]
    exact norm_inner_le_norm _ _
  calc 2 * traceNorm (A * B)
      = 2 * ∑' i, (‖(inner ℂ (bas i) ((star (polar (A * B)) * (A * B)) (bas i)) : ℂ)‖₊ :
          ℝ≥0∞) := by rw [traceNorm_eq_tsum_enorm_inner_polar (A * B) bas]
    _ = ∑' i, 2 * (‖(inner ℂ (bas i) ((star (polar (A * B)) * (A * B)) (bas i)) : ℂ)‖₊ :
          ℝ≥0∞) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i, ((t : ℝ≥0∞) * (‖(star A * polar (A * B)) (bas i)‖₊ : ℝ≥0∞) ^ 2
          + (s : ℝ≥0∞) * (‖B (bas i)‖₊ : ℝ≥0∞) ^ 2) := ENNReal.tsum_le_tsum hpt
    _ = (t : ℝ≥0∞) * hsSum (star A * polar (A * B)) bas + (s : ℝ≥0∞) * hsSum B bas := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hsSum, hsSum]
    _ ≤ (t : ℝ≥0∞) * hsNormSq (star A) + (s : ℝ≥0∞) * hsNormSq B := by
        rw [hsNormSq_eq _ bas, hsNormSq_eq _ bas]
        gcongr
        exact hsSum_mul_right_le (norm_polar_le (A * B)) bas

/-- The Hilbert–Schmidt factorisation `X = L⋆ R` of `X`, with `L = √|X| U⋆` and `R = √|X|` the
two factors of `Trace.lean`. -/
theorem star_traceLeftFactor_mul_traceRightFactor (X : H →L[ℂ] H) :
    star (traceLeftFactor X) * traceRightFactor X = X := by
  rw [traceLeftFactor, traceRightFactor, star_mul, ← ContinuousLinearMap.star_eq_adjoint,
    star_star, (isSelfAdjoint_absSqrt X).star_eq, mul_assoc, absSqrt_mul_absSqrt, polar_mul_abs]

/-! ### The truncation projection `Q_s` -/

/-- The **truncation projection** `Q_s = ∑_{i ∈ s} |eᵢ⟩⟨eᵢ|`, the orthogonal projection onto the
span of the basis vectors indexed by a finite set `s`.  It is built here as a finite sum of
rank-one operators, which makes `Q_s T Q_s` manifestly a combination of matrix units.

The index set is an arbitrary `Finset` of the (arbitrary) index type, and all the limits below
are taken along `atTop : Filter (Finset ι)`, i.e. "as the finite set grows".  For a basis
indexed by `ℕ` one recovers the usual `Q_M` by taking `s = Finset.range (M + 1)`. -/
noncomputable def basisProj (b : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, rankOne (b i) (b i)

variable (b : HilbertBasis ι ℂ H)

omit [CompleteSpace H] in
theorem basisProj_apply (s : Finset ι) (x : H) :
    basisProj b s x = ∑ i ∈ s, (inner ℂ (b i) x : ℂ) • b i := by
  rw [basisProj, sum_apply]
  exact Finset.sum_congr rfl fun i _ => rankOne_apply _ _ _

omit [CompleteSpace H] in
/-- `Q_s` keeps the basis vectors it sees. -/
theorem basisProj_apply_basis_of_mem {s : Finset ι} {n : ι} (hn : n ∈ s) :
    basisProj b s (b n) = b n := by
  classical
  rw [basisProj_apply]
  simp only [orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' s n (fun i => b i), if_pos hn]

omit [CompleteSpace H] in
/-- `Q_s` kills the basis vectors it does not see. -/
theorem basisProj_apply_basis_of_notMem {s : Finset ι} {n : ι} (hn : n ∉ s) :
    basisProj b s (b n) = 0 := by
  classical
  rw [basisProj_apply]
  simp only [orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' s n (fun i => b i), if_neg hn]

omit [CompleteSpace H] in
/-- `Q_s` keeps the basis vectors it sees and kills the others. -/
theorem basisProj_apply_basis [DecidableEq ι] (s : Finset ι) (n : ι) :
    basisProj b s (b n) = if n ∈ s then b n else 0 := by
  by_cases h : n ∈ s
  · rw [if_pos h, basisProj_apply_basis_of_mem b h]
  · rw [if_neg h, basisProj_apply_basis_of_notMem b h]

/-- `Q_s` is self-adjoint, being a sum of rank-one projections. -/
theorem star_basisProj (s : Finset ι) : star (basisProj b s) = basisProj b s := by
  rw [basisProj, star_sum]
  exact Finset.sum_congr rfl fun i _ => star_rankOne_self (b i)

omit [CompleteSpace H] in
/-- **`Q_s` is a contraction**, by Bessel's inequality. -/
theorem norm_basisProj_le (s : Finset ι) : ‖basisProj b s‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖basisProj b s x‖ ^ 2 = ∑ i ∈ s, ‖(inner ℂ (b i) x : ℂ)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), basisProj_apply,
      b.orthonormal.inner_sum (fun i => (inner ℂ (b i) x : ℂ)) (fun i => (inner ℂ (b i) x : ℂ))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_mul]
    norm_cast
  have hbessel : ∑ i ∈ s, ‖(inner ℂ (b i) x : ℂ)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    b.orthonormal.sum_inner_products_le x
  nlinarith [norm_nonneg (basisProj b s x), norm_nonneg x]

/-! ### The Hilbert–Schmidt tail -/

omit [CompleteSpace H] in
/-- `L (1 - Q_s)` kills the basis vectors `Q_s` keeps. -/
theorem mul_one_sub_basisProj_apply_basis_of_mem (L : H →L[ℂ] H) {s : Finset ι} {i : ι}
    (hi : i ∈ s) : (L * (1 - basisProj b s)) (b i) = 0 := by
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, basisProj_apply_basis_of_mem b hi,
    sub_self, map_zero]

omit [CompleteSpace H] in
/-- `L (1 - Q_s)` agrees with `L` on the basis vectors `Q_s` does not see. -/
theorem mul_one_sub_basisProj_apply_basis_of_notMem (L : H →L[ℂ] H) {s : Finset ι} {i : ι}
    (hi : i ∉ s) : (L * (1 - basisProj b s)) (b i) = L (b i) := by
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, basisProj_apply_basis_of_notMem b hi,
    sub_zero]

omit [CompleteSpace H] in
/-- **The Hilbert–Schmidt sum of `L (1 - Q_s)` is the tail of that of `L`.** -/
theorem hsSum_mul_one_sub_basisProj (L : H →L[ℂ] H) (s : Finset ι) :
    hsSum (L * (1 - basisProj b s)) b
      = ∑' i : ↥((s : Set ι)ᶜ), (‖L (b i)‖₊ : ℝ≥0∞) ^ 2 := by
  classical
  rw [hsSum, tsum_subtype ((s : Set ι)ᶜ) (fun i => (‖L (b i)‖₊ : ℝ≥0∞) ^ 2)]
  refine tsum_congr fun i => ?_
  by_cases h : i ∈ s
  · rw [mul_one_sub_basisProj_apply_basis_of_mem b L h, Set.indicator_of_notMem (by simpa using h)]
    simp
  · rw [mul_one_sub_basisProj_apply_basis_of_notMem b L h,
      Set.indicator_of_mem (by simpa using h)]

omit [CompleteSpace H] in
/-- Deleting terms only shrinks the Hilbert–Schmidt sum. -/
theorem hsSum_mul_one_sub_basisProj_le (L : H →L[ℂ] H) (s : Finset ι) :
    hsSum (L * (1 - basisProj b s)) b ≤ hsSum L b := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases h : i ∈ s
  · rw [mul_one_sub_basisProj_apply_basis_of_mem b L h]
    simp
  · rw [mul_one_sub_basisProj_apply_basis_of_notMem b L h]

/-- **The tail of the Hilbert–Schmidt sum of a Hilbert–Schmidt operator tends to zero.** -/
theorem tendsto_hsSum_mul_one_sub_basisProj {L : H →L[ℂ] H} (hL : IsHilbertSchmidt L) :
    Tendsto (fun s : Finset ι => hsSum (L * (1 - basisProj b s)) b) atTop (𝓝 0) := by
  have hfin : ∑' i, (‖L (b i)‖₊ : ℝ≥0∞) ^ 2 ≠ ⊤ := by
    rw [show (∑' i, (‖L (b i)‖₊ : ℝ≥0∞) ^ 2) = hsSum L b from rfl, ← hsNormSq_eq L b]
    exact hL
  refine (ENNReal.tendsto_tsum_compl_atTop_zero hfin).congr fun s => ?_
  exact (hsSum_mul_one_sub_basisProj b L s).symm

/-! ### `‖(1 - Q_s) X‖₁ → 0` -/

/-- **The weighted bound on the tail of `X`**: `2‖(1 - Q_s) X‖₁ ≤ t ∑_{n ∉ s} ‖L eₙ‖² + s ‖X‖₁`,
`L = √|X| U⋆` being the left Hilbert–Schmidt factor of `X`.  Apply
`two_mul_traceNorm_mul_le` to the factorisation `(1 - Q_s) X = ((1 - Q_s) L⋆) · √|X|`. -/
theorem two_mul_traceNorm_tail_mul_le (X : H →L[ℂ] H) (S : Finset ι) {t s : ℝ≥0}
    (hts : t * s = 1) :
    2 * traceNorm ((1 - basisProj b S) * X)
      ≤ (t : ℝ≥0∞) * hsSum (traceLeftFactor X * (1 - basisProj b S)) b
        + (s : ℝ≥0∞) * traceNorm X := by
  have hfac : (1 - basisProj b S) * star (traceLeftFactor X) * traceRightFactor X
      = (1 - basisProj b S) * X := by
    rw [mul_assoc, star_traceLeftFactor_mul_traceRightFactor]
  have hstar : star ((1 - basisProj b S) * star (traceLeftFactor X))
      = traceLeftFactor X * (1 - basisProj b S) := by
    rw [star_mul, star_star, star_sub, star_one, star_basisProj]
  have h := two_mul_traceNorm_mul_le ((1 - basisProj b S) * star (traceLeftFactor X))
    (traceRightFactor X) hts
  rwa [hfac, hstar, hsNormSq_traceRightFactor, hsNormSq_eq _ b] at h

/-- The same bound, read in `ℝ`: every quantity in sight is finite. -/
theorem two_mul_traceNorm_tail_mul_le_toReal {X : H →L[ℂ] H} (hX : IsTraceClass X)
    (S : Finset ι) {t : ℝ} (ht : 0 < t) :
    2 * (traceNorm ((1 - basisProj b S) * X)).toReal
      ≤ t * (hsSum (traceLeftFactor X * (1 - basisProj b S)) b).toReal
        + t⁻¹ * (traceNorm X).toReal := by
  have hLfin : hsSum (traceLeftFactor X) b ≠ ⊤ := by
    rw [← hsNormSq_eq _ b]
    exact hX.isHilbertSchmidt_factors.1
  have hEfin : hsSum (traceLeftFactor X * (1 - basisProj b S)) b ≠ ⊤ :=
    ne_top_of_le_ne_top hLfin (hsSum_mul_one_sub_basisProj_le b _ S)
  have hts : Real.toNNReal t * Real.toNNReal t⁻¹ = 1 := by
    rw [← Real.toNNReal_mul ht.le, mul_inv_cancel₀ ht.ne', Real.toNNReal_one]
  have h := two_mul_traceNorm_tail_mul_le b X S hts
  have hfin : (Real.toNNReal t : ℝ≥0∞) * hsSum (traceLeftFactor X * (1 - basisProj b S)) b
      + (Real.toNNReal t⁻¹ : ℝ≥0∞) * traceNorm X ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hEfin,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hX⟩
  have h2 := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hEfin)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hX), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)] at h2
  simpa using h2

/-- From `2 f ≤ t E + t⁻¹ N` for **every** weight `t > 0`, with `E → 0` and `N` fixed, the
family `f` tends to zero: take `t = (N+1)/δ`, so that `t⁻¹ N < δ`, and then use that `E` is
eventually smaller than `δ²/(N+1)`. -/
private lemma tendsto_zero_of_weighted_bound {α : Type*} {l : Filter α} {f E : α → ℝ} {N : ℝ}
    (hf0 : ∀ M, 0 ≤ f M) (hN : 0 ≤ N) (hE : Tendsto E l (𝓝 0))
    (hbd : ∀ t : ℝ, 0 < t → ∀ M, 2 * f M ≤ t * E M + t⁻¹ * N) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have htpos : 0 < (N + 1) / δ := by positivity
  have hev : ∀ᶠ M in l, E M < δ * δ / (N + 1) := hE (Iio_mem_nhds (by positivity))
  filter_upwards [hev] with M hM
  have h1 : (N + 1) / δ * E M < δ := by
    have hmul := mul_lt_mul_of_pos_left hM htpos
    have hval : (N + 1) / δ * (δ * δ / (N + 1)) = δ := by
      field_simp
    rwa [hval] at hmul
  have h2 : ((N + 1) / δ)⁻¹ * N ≤ δ := by
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 := hbd ((N + 1) / δ) htpos M
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 M)]
  linarith

/-- **`‖(1 - Q_s) X‖₁ → 0` for a trace-class `X`.** -/
theorem tendsto_traceNorm_tail_mul {X : H →L[ℂ] H} (hX : IsTraceClass X) :
    Tendsto (fun s : Finset ι => (traceNorm ((1 - basisProj b s) * X)).toReal) atTop (𝓝 0) := by
  have hE : Tendsto (fun s : Finset ι =>
      (hsSum (traceLeftFactor X * (1 - basisProj b s)) b).toReal) atTop (𝓝 0) := by
    have h := tendsto_hsSum_mul_one_sub_basisProj b hX.isHilbertSchmidt_factors.1
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h
  refine tendsto_zero_of_weighted_bound (fun M => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    hE fun t ht M => two_mul_traceNorm_tail_mul_le_toReal b hX M ht

/-! ### `‖T - Q_s T Q_s‖₁ → 0` -/

/-- The two-sided error splits into two one-sided tails:
`X - Q_s X Q_s = (1 - Q_s) X + Q_s (X (1 - Q_s))`, and `‖X (1 - Q_s)‖₁ = ‖(1 - Q_s) X⋆‖₁`. -/
theorem traceNorm_sub_sandwich_le (X : H →L[ℂ] H) (s : Finset ι) :
    traceNorm (X - basisProj b s * X * basisProj b s)
      ≤ traceNorm ((1 - basisProj b s) * X) + traceNorm ((1 - basisProj b s) * star X) := by
  have hsplit : X - basisProj b s * X * basisProj b s
      = (1 - basisProj b s) * X + basisProj b s * (X * (1 - basisProj b s)) := by
    noncomm_ring
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans ?_
  gcongr
  calc traceNorm (basisProj b s * (X * (1 - basisProj b s)))
      ≤ traceNorm (X * (1 - basisProj b s)) :=
        traceNorm_mul_le_of_norm_le_one (norm_basisProj_le b s) _
    _ = traceNorm ((1 - basisProj b s) * star X) := by
        rw [← traceNorm_star (X * (1 - basisProj b s)), star_mul, star_sub, star_one,
          star_basisProj]

/-- **Finite-rank approximation in the trace norm**: `‖T - Q_s T Q_s‖₁ → 0` for every
trace-class `T`. -/
theorem tendsto_norm_sub_sandwich_basisProj (T : TraceClassOp H) :
    Tendsto (fun s : Finset ι => ‖T - TraceClassOp.sandwich (basisProj b s) (basisProj b s) T‖)
      atTop (𝓝 0) := by
  have hstarX : IsTraceClass (star T.toCLM) := T.isTraceClass.star
  have hsum : Tendsto (fun s : Finset ι => (traceNorm ((1 - basisProj b s) * T.toCLM)).toReal
      + (traceNorm ((1 - basisProj b s) * star T.toCLM)).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_traceNorm_tail_mul b T.isTraceClass).add
      (tendsto_traceNorm_tail_mul b hstarX)
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) hsum
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨T.isTraceClass.mul_left _, hstarX.mul_left _⟩)
    (traceNorm_sub_sandwich_le b T.toCLM s)
  rw [ENNReal.toReal_add (T.isTraceClass.mul_left _) (hstarX.mul_left _)] at h
  rw [TraceClassOp.norm_def, TraceClassOp.toCLM_sub, TraceClassOp.toCLM_sandwich]
  exact h

/-- The same limit with the `ℝ≥0∞`-valued trace norm: `‖T - Q_s T Q_s‖₁ → 0`. -/
theorem tendsto_traceNorm_sub_sandwich_basisProj (T : TraceClassOp H) :
    Tendsto (fun s : Finset ι => traceNorm (T.toCLM - basisProj b s * T.toCLM * basisProj b s))
      atTop (𝓝 0) := by
  have hfin : ∀ s : Finset ι,
      traceNorm (T.toCLM - basisProj b s * T.toCLM * basisProj b s) ≠ ⊤ := by
    intro s
    have h := (T - TraceClassOp.sandwich (basisProj b s) (basisProj b s) T).isTraceClass
    rwa [TraceClassOp.toCLM_sub, TraceClassOp.toCLM_sandwich] at h
  have h := ENNReal.tendsto_ofReal (tendsto_norm_sub_sandwich_basisProj b T)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun s => ?_
  rw [TraceClassOp.norm_def, TraceClassOp.toCLM_sub, TraceClassOp.toCLM_sandwich,
    ENNReal.ofReal_toReal (hfin s)]

/-! ### The span of the matrix units is dense -/

omit [CompleteSpace H] in
/-- **`Q_s X Q_s = ∑_{u,n ∈ s} ⟪e_u, X eₙ⟫ |e_u⟩⟨eₙ|`**: the truncation of `X` is a finite
combination of matrix units.  This is where `Q_s X Q_s` being finite rank *with range and
co-range in the span of the basis vectors indexed by `s`* is used. -/
theorem basisProj_mul_mul_basisProj (X : H →L[ℂ] H) (s : Finset ι) :
    basisProj b s * X * basisProj b s
      = ∑ u ∈ s, ∑ n ∈ s, (inner ℂ (b u) (X (b n)) : ℂ) • rankOne (b n) (b u) := by
  have hone : ∀ u n : ι, rankOne (b u) (b u) * X * rankOne (b n) (b n)
      = (inner ℂ (b u) (X (b n)) : ℂ) • rankOne (b n) (b u) := by
    intro u n
    ext z
    simp only [mul_apply_eq_comp, rankOne_apply, smul_apply, map_smul, smul_smul]
    ring_nf
  rw [basisProj, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, hone]

/-- **A submodule of `𝓢¹(H)` containing every matrix unit `|e_u⟩⟨eₙ|` is dense.**

By `tendsto_norm_sub_sandwich_basisProj` every `T` is the trace-norm limit of `Q_s T Q_s`, and
by `basisProj_mul_mul_basisProj` each `Q_s T Q_s` is a finite combination of matrix units. -/
theorem dense_of_forall_rankOne_mem {S : Submodule ℂ (TraceClassOp H)}
    (hS : ∀ (u n : ι) (x : TraceClassOp H), x.toCLM = rankOne (b n) (b u) → x ∈ S) :
    Dense (S : Set (TraceClassOp H)) := by
  have hmem : ∀ (T : TraceClassOp H) (s : Finset ι),
      TraceClassOp.sandwich (basisProj b s) (basisProj b s) T ∈ S := by
    intro T s
    have hy : TraceClassOp.sandwich (basisProj b s) (basisProj b s) T
        = ∑ u ∈ s, ∑ n ∈ s, (inner ℂ (b u) (T.toCLM (b n)) : ℂ) • rankOneTC b u n := by
      refine TraceClassOp.toCLM_injective ?_
      rw [TraceClassOp.toCLM_sandwich, TraceClassOp.toCLM_sum, basisProj_mul_mul_basisProj]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [TraceClassOp.toCLM_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [TraceClassOp.toCLM_smul, toCLM_rankOneTC]
    rw [hy]
    exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (hS u n _ rfl)
  intro T
  have htend : Tendsto (fun s : Finset ι =>
      TraceClassOp.sandwich (basisProj b s) (basisProj b s) T) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using tendsto_norm_sub_sandwich_basisProj b T
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun s => hmem T s)

/-- **The span of the matrix units `|e_u⟩⟨eₙ|` is dense in `𝓢¹(H)`.** -/
theorem dense_span_rankOneTC :
    Dense (Submodule.span ℂ (Set.range fun p : ι × ι => rankOneTC b p.1 p.2) :
      Set (TraceClassOp H)) :=
  dense_of_forall_rankOne_mem b fun u n x hx => by
    have hxe : x = rankOneTC b u n := TraceClassOp.toCLM_injective (by rw [hx, toCLM_rankOneTC])
    rw [hxe]
    exact Submodule.subset_span ⟨(u, n), rfl⟩

/-! ### A Cauchy–Schwarz estimate for the trace norm

`‖A B‖₁ ≤ ‖A⋆‖₂ ‖B‖₂`, in the form needed for
`‖Π ρ (1-Π)‖₁ ≤ √(‖Π ρ Π‖₁ · ‖(1-Π) ρ (1-Π)‖₁)`. -/

namespace TraceClassOp

/-- `‖T‖₁ = ofReal ‖T‖` for a trace-class operator. -/
theorem traceNorm_eq_ofReal_norm (T : TraceClassOp H) :
    traceNorm T.toCLM = ENNReal.ofReal ‖T‖ := by
  rw [norm_def, ENNReal.ofReal_toReal T.isTraceClass]

/-- `‖√ρ X‖₂² = tr (X⋆ ρ X)`. -/
theorem hsNormSq_sqrt_mul {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) (X : H →L[ℂ] H) :
    hsNormSq (CFC.sqrt ρ * X) = posTrace (star X * ρ * X) := by
  obtain ⟨w, bb, -⟩ := exists_hilbertBasis ℂ H
  have hpos : (0 : H →L[ℂ] H) ≤ star X * ρ * X := star_left_conjugate_nonneg hρ X
  rw [hsNormSq_eq _ bb, posTrace_eq_tsum_re_inner hpos bb, hsSum]
  refine tsum_congr fun i => ?_
  have hinner : (inner ℂ (bb i) ((star X * ρ * X) (bb i)) : ℂ)
      = inner ℂ (X (bb i)) (ρ (X (bb i))) := by
    have h1 : (star X * ρ * X) (bb i) = star X (ρ (X (bb i))) := rfl
    rw [h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hinner, re_inner_eq_norm_sq_sqrt hρ (X (bb i))]
  have h2 : (CFC.sqrt ρ * X) (bb i) = CFC.sqrt ρ (X (bb i)) := rfl
  have h3 : ((‖CFC.sqrt ρ (X (bb i))‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖CFC.sqrt ρ (X (bb i))‖ := by
    rw [← ENNReal.ofReal_coe_nnreal (p := ‖CFC.sqrt ρ (X (bb i))‖₊), coe_nnnorm]
  rw [h2, h3, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Cauchy–Schwarz for the trace norm.**  If `‖A⋆‖₂² ≤ α` and `‖B‖₂² ≤ β` then
`‖A B‖₁ ≤ √α √β`.  Proved from `two_mul_traceNorm_mul_le` with the weights
`t = √(β+ε)/√(α+ε)`, `s = 1/t`, letting `ε → 0⁺`. -/
theorem traceNorm_mul_le_sqrt {A B : H →L[ℂ] H} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : hsNormSq (star A) ≤ ENNReal.ofReal α) (hB : hsNormSq B ≤ ENNReal.ofReal β) :
    traceNorm (A * B) ≤ ENNReal.ofReal (Real.sqrt α * Real.sqrt β) := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      traceNorm (A * B) ≤ ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
    intro ε hε
    have hα' : (0 : ℝ) < α + ε := by linarith
    have hβ' : (0 : ℝ) < β + ε := by linarith
    have hsa : 0 < Real.sqrt (α + ε) := Real.sqrt_pos.mpr hα'
    have hsb : 0 < Real.sqrt (β + ε) := Real.sqrt_pos.mpr hβ'
    have hsa2 : Real.sqrt (α + ε) * Real.sqrt (α + ε) = α + ε := Real.mul_self_sqrt hα'.le
    have hsb2 : Real.sqrt (β + ε) * Real.sqrt (β + ε) = β + ε := Real.mul_self_sqrt hβ'.le
    set tr : ℝ := Real.sqrt (β + ε) / Real.sqrt (α + ε) with htr
    set sr : ℝ := Real.sqrt (α + ε) / Real.sqrt (β + ε) with hsr
    have htr0 : 0 < tr := by rw [htr]; positivity
    have hsr0 : 0 < sr := by rw [hsr]; positivity
    have htrsr : tr * sr = 1 := by rw [htr, hsr]; field_simp
    have harith : tr * (α + ε) + sr * (β + ε)
        = 2 * (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
      have e1 : tr * (α + ε) = Real.sqrt (β + ε) * Real.sqrt (α + ε) := by
        rw [htr, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
      have e2 : sr * (β + ε) = Real.sqrt (α + ε) * Real.sqrt (β + ε) := by
        rw [hsr, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
      rw [e1, e2]; ring
    set t : ℝ≥0 := tr.toNNReal with ht
    set s : ℝ≥0 := sr.toNNReal with hs
    have hts : t * s = 1 := by
      rw [ht, hs, ← Real.toNNReal_mul htr0.le, htrsr, Real.toNNReal_one]
    have hmain := two_mul_traceNorm_mul_le A B hts
    have hcoeT : (t : ℝ≥0∞) = ENNReal.ofReal tr := rfl
    have hcoeS : (s : ℝ≥0∞) = ENNReal.ofReal sr := rfl
    have hub : (t : ℝ≥0∞) * hsNormSq (star A) + (s : ℝ≥0∞) * hsNormSq B
        ≤ ENNReal.ofReal (2 * (Real.sqrt (α + ε) * Real.sqrt (β + ε))) := by
      have h1 : (t : ℝ≥0∞) * hsNormSq (star A) ≤ ENNReal.ofReal (tr * (α + ε)) := by
        rw [ENNReal.ofReal_mul htr0.le, hcoeT]
        gcongr
        exact hA.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have h2 : (s : ℝ≥0∞) * hsNormSq B ≤ ENNReal.ofReal (sr * (β + ε)) := by
        rw [ENNReal.ofReal_mul hsr0.le, hcoeS]
        gcongr
        exact hB.trans (ENNReal.ofReal_le_ofReal (by linarith))
      refine le_trans (add_le_add h1 h2) ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), harith]
    have h2eq : ENNReal.ofReal (2 * (Real.sqrt (α + ε) * Real.sqrt (β + ε)))
        = 2 * ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hfinal : 2 * traceNorm (A * B)
        ≤ 2 * ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)) := by
      rw [← h2eq]
      exact hmain.trans hub
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hfinal
  have hcont : Continuous
      (fun ε : ℝ => ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε))) :=
    ENNReal.continuous_ofReal.comp
      (((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))))
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.sqrt (α + ε) * Real.sqrt (β + ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.sqrt α * Real.sqrt β))) := by
    have := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hstep ε hε

end TraceClassOp
