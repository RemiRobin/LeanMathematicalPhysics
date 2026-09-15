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

/-! ### The truncation projection `Q_M` -/

/-- The **truncation projection** `Q_M = ∑_{n ≤ M} |eₙ⟩⟨eₙ|`, the orthogonal projection onto the
span of the first `M + 1` vectors of a Hilbert basis.  It is built here as a finite sum of
rank-one operators, which makes `Q_M T Q_M` manifestly a combination of matrix units. -/
noncomputable def basisProj (b : HilbertBasis ℕ ℂ H) (M : ℕ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range (M + 1), rankOne (b i) (b i)

variable (b : HilbertBasis ℕ ℂ H)

omit [CompleteSpace H] in
theorem basisProj_apply (M : ℕ) (x : H) :
    basisProj b M x = ∑ i ∈ Finset.range (M + 1), (inner ℂ (b i) x : ℂ) • b i := by
  rw [basisProj, sum_apply]
  exact Finset.sum_congr rfl fun i _ => rankOne_apply _ _ _

omit [CompleteSpace H] in
/-- `Q_M` keeps the basis vectors it sees and kills the others. -/
theorem basisProj_apply_basis (M n : ℕ) : basisProj b M (b n) = if n ≤ M then b n else 0 := by
  classical
  rw [basisProj_apply]
  simp only [orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' (Finset.range (M + 1)) n (fun i => b i)]
  simp

/-- `Q_M` is self-adjoint, being a sum of rank-one projections. -/
theorem star_basisProj (M : ℕ) : star (basisProj b M) = basisProj b M := by
  rw [basisProj, star_sum]
  exact Finset.sum_congr rfl fun i _ => star_rankOne_self (b i)

omit [CompleteSpace H] in
/-- **`Q_M` is a contraction**, by Bessel's inequality. -/
theorem norm_basisProj_le (M : ℕ) : ‖basisProj b M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖basisProj b M x‖ ^ 2
      = ∑ i ∈ Finset.range (M + 1), ‖(inner ℂ (b i) x : ℂ)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), basisProj_apply,
      b.orthonormal.inner_sum (fun i => (inner ℂ (b i) x : ℂ)) (fun i => (inner ℂ (b i) x : ℂ))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_mul]
    norm_cast
  have hbessel : ∑ i ∈ Finset.range (M + 1), ‖(inner ℂ (b i) x : ℂ)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    b.orthonormal.sum_inner_products_le x
  nlinarith [norm_nonneg (basisProj b M x), norm_nonneg x]

/-! ### The Hilbert–Schmidt tail -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- A series in `ℝ≥0∞` whose first `M + 1` terms have been deleted is the shifted series. -/
private theorem tsum_ite_tail (c : ℕ → ℝ≥0∞) (M : ℕ) :
    ∑' i, (if i ≤ M then 0 else c i) = ∑' k, c (k + (M + 1)) := by
  have hinj : Function.Injective (fun k : ℕ => k + (M + 1)) := fun a₁ a₂ h => by
    dsimp only at h; omega
  have hsupp : Function.support (fun i => if i ≤ M then (0 : ℝ≥0∞) else c i)
      ⊆ Set.range (fun k : ℕ => k + (M + 1)) := by
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hi
    obtain ⟨hiM, -⟩ := hi
    exact ⟨i - (M + 1), by dsimp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  exact tsum_congr fun k => by rw [if_neg (by omega)]

omit [CompleteSpace H] in
/-- `L (1 - Q_M)` kills the basis vectors `Q_M` keeps and agrees with `L` on the others. -/
theorem mul_one_sub_basisProj_apply_basis (L : H →L[ℂ] H) (M i : ℕ) :
    (L * (1 - basisProj b M)) (b i) = if i ≤ M then 0 else L (b i) := by
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, basisProj_apply_basis]
  by_cases h : i ≤ M
  · rw [if_pos h, if_pos h, sub_self, map_zero]
  · rw [if_neg h, if_neg h, sub_zero]

omit [CompleteSpace H] in
/-- **The Hilbert–Schmidt sum of `L (1 - Q_M)` is the tail of that of `L`.** -/
theorem hsSum_mul_one_sub_basisProj (L : H →L[ℂ] H) (M : ℕ) :
    hsSum (L * (1 - basisProj b M)) b = ∑' k, (‖L (b (k + (M + 1)))‖₊ : ℝ≥0∞) ^ 2 := by
  rw [hsSum, ← tsum_ite_tail (fun i => (‖L (b i)‖₊ : ℝ≥0∞) ^ 2) M]
  refine tsum_congr fun i => ?_
  rw [mul_one_sub_basisProj_apply_basis]
  by_cases h : i ≤ M <;> simp [h]

omit [CompleteSpace H] in
/-- Deleting terms only shrinks the Hilbert–Schmidt sum. -/
theorem hsSum_mul_one_sub_basisProj_le (L : H →L[ℂ] H) (M : ℕ) :
    hsSum (L * (1 - basisProj b M)) b ≤ hsSum L b := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [mul_one_sub_basisProj_apply_basis]
  by_cases h : i ≤ M <;> simp [h]

/-- **The tail of the Hilbert–Schmidt sum of a Hilbert–Schmidt operator tends to zero.** -/
theorem tendsto_hsSum_mul_one_sub_basisProj {L : H →L[ℂ] H} (hL : IsHilbertSchmidt L) :
    Tendsto (fun M => hsSum (L * (1 - basisProj b M)) b) atTop (𝓝 0) := by
  have hfin : ∑' i, (‖L (b i)‖₊ : ℝ≥0∞) ^ 2 ≠ ⊤ := by
    rw [show (∑' i, (‖L (b i)‖₊ : ℝ≥0∞) ^ 2) = hsSum L b from rfl, ← hsNormSq_eq L b]
    exact hL
  have h := (ENNReal.tendsto_sum_nat_add (fun i => (‖L (b i)‖₊ : ℝ≥0∞) ^ 2) hfin).comp
    (tendsto_add_atTop_nat 1)
  exact h.congr fun M => (hsSum_mul_one_sub_basisProj b L M).symm

/-! ### `‖(1 - Q_M) X‖₁ → 0` -/

/-- **The weighted bound on the tail of `X`**: `2‖(1 - Q_M) X‖₁ ≤ t ∑_{n > M} ‖L eₙ‖² + s ‖X‖₁`,
`L = √|X| U⋆` being the left Hilbert–Schmidt factor of `X`.  Apply
`two_mul_traceNorm_mul_le` to the factorisation `(1 - Q_M) X = ((1 - Q_M) L⋆) · √|X|`. -/
theorem two_mul_traceNorm_tail_mul_le (X : H →L[ℂ] H) (M : ℕ) {t s : ℝ≥0} (hts : t * s = 1) :
    2 * traceNorm ((1 - basisProj b M) * X)
      ≤ (t : ℝ≥0∞) * hsSum (traceLeftFactor X * (1 - basisProj b M)) b
        + (s : ℝ≥0∞) * traceNorm X := by
  have hfac : (1 - basisProj b M) * star (traceLeftFactor X) * traceRightFactor X
      = (1 - basisProj b M) * X := by
    rw [mul_assoc, star_traceLeftFactor_mul_traceRightFactor]
  have hstar : star ((1 - basisProj b M) * star (traceLeftFactor X))
      = traceLeftFactor X * (1 - basisProj b M) := by
    rw [star_mul, star_star, star_sub, star_one, star_basisProj]
  have h := two_mul_traceNorm_mul_le ((1 - basisProj b M) * star (traceLeftFactor X))
    (traceRightFactor X) hts
  rwa [hfac, hstar, hsNormSq_traceRightFactor, hsNormSq_eq _ b] at h

/-- The same bound, read in `ℝ`: every quantity in sight is finite. -/
theorem two_mul_traceNorm_tail_mul_le_toReal {X : H →L[ℂ] H} (hX : IsTraceClass X) (M : ℕ)
    {t : ℝ} (ht : 0 < t) :
    2 * (traceNorm ((1 - basisProj b M) * X)).toReal
      ≤ t * (hsSum (traceLeftFactor X * (1 - basisProj b M)) b).toReal
        + t⁻¹ * (traceNorm X).toReal := by
  have hLfin : hsSum (traceLeftFactor X) b ≠ ⊤ := by
    rw [← hsNormSq_eq _ b]
    exact hX.isHilbertSchmidt_factors.1
  have hEfin : hsSum (traceLeftFactor X * (1 - basisProj b M)) b ≠ ⊤ :=
    ne_top_of_le_ne_top hLfin (hsSum_mul_one_sub_basisProj_le b _ M)
  have hts : Real.toNNReal t * Real.toNNReal t⁻¹ = 1 := by
    rw [← Real.toNNReal_mul ht.le, mul_inv_cancel₀ ht.ne', Real.toNNReal_one]
  have h := two_mul_traceNorm_tail_mul_le b X M hts
  have hfin : (Real.toNNReal t : ℝ≥0∞) * hsSum (traceLeftFactor X * (1 - basisProj b M)) b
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
sequence `f` tends to zero: take `t = (N+1)/δ`, so that `t⁻¹ N < δ`, and then `M` large enough
that `t E M < δ`. -/
private lemma tendsto_zero_of_weighted_bound {f E : ℕ → ℝ} {N : ℝ}
    (hf0 : ∀ M, 0 ≤ f M) (hN : 0 ≤ N) (hE : Tendsto E atTop (𝓝 0))
    (hbd : ∀ t : ℝ, 0 < t → ∀ M, 2 * f M ≤ t * E M + t⁻¹ * N) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have htpos : 0 < (N + 1) / δ := by positivity
  have hev : ∀ᶠ M in atTop, E M < δ * δ / (N + 1) := hE (Iio_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  refine ⟨M₀, fun M hM => ?_⟩
  have h1 : (N + 1) / δ * E M < δ := by
    have hmul := mul_lt_mul_of_pos_left (hM₀ M hM) htpos
    have hval : (N + 1) / δ * (δ * δ / (N + 1)) = δ := by
      field_simp
    rwa [hval] at hmul
  have h2 : ((N + 1) / δ)⁻¹ * N ≤ δ := by
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 := hbd ((N + 1) / δ) htpos M
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 M)]
  linarith

/-- **`‖(1 - Q_M) X‖₁ → 0` for a trace-class `X`.** -/
theorem tendsto_traceNorm_tail_mul {X : H →L[ℂ] H} (hX : IsTraceClass X) :
    Tendsto (fun M => (traceNorm ((1 - basisProj b M) * X)).toReal) atTop (𝓝 0) := by
  have hE : Tendsto (fun M => (hsSum (traceLeftFactor X * (1 - basisProj b M)) b).toReal)
      atTop (𝓝 0) := by
    have h := tendsto_hsSum_mul_one_sub_basisProj b hX.isHilbertSchmidt_factors.1
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h
  refine tendsto_zero_of_weighted_bound (fun M => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    hE fun t ht M => two_mul_traceNorm_tail_mul_le_toReal b hX M ht

/-! ### `‖T - Q_M T Q_M‖₁ → 0` -/

/-- The two-sided error splits into two one-sided tails:
`X - Q_M X Q_M = (1 - Q_M) X + Q_M (X (1 - Q_M))`, and `‖X (1 - Q_M)‖₁ = ‖(1 - Q_M) X⋆‖₁`. -/
theorem traceNorm_sub_sandwich_le (X : H →L[ℂ] H) (M : ℕ) :
    traceNorm (X - basisProj b M * X * basisProj b M)
      ≤ traceNorm ((1 - basisProj b M) * X) + traceNorm ((1 - basisProj b M) * star X) := by
  have hsplit : X - basisProj b M * X * basisProj b M
      = (1 - basisProj b M) * X + basisProj b M * (X * (1 - basisProj b M)) := by
    noncomm_ring
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans ?_
  gcongr
  calc traceNorm (basisProj b M * (X * (1 - basisProj b M)))
      ≤ traceNorm (X * (1 - basisProj b M)) :=
        traceNorm_mul_le_of_norm_le_one (norm_basisProj_le b M) _
    _ = traceNorm ((1 - basisProj b M) * star X) := by
        rw [← traceNorm_star (X * (1 - basisProj b M)), star_mul, star_sub, star_one,
          star_basisProj]

/-- **Finite-rank approximation in the trace norm**: `‖T - Q_M T Q_M‖₁ → 0` for every
trace-class `T`. -/
theorem tendsto_norm_sub_sandwich_basisProj (T : TraceClassOp H) :
    Tendsto (fun M => ‖T - TraceClassOp.sandwich (basisProj b M) (basisProj b M) T‖)
      atTop (𝓝 0) := by
  have hstarX : IsTraceClass (star T.toCLM) := T.isTraceClass.star
  have hsum : Tendsto (fun M => (traceNorm ((1 - basisProj b M) * T.toCLM)).toReal
      + (traceNorm ((1 - basisProj b M) * star T.toCLM)).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_traceNorm_tail_mul b T.isTraceClass).add
      (tendsto_traceNorm_tail_mul b hstarX)
  refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hsum
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨T.isTraceClass.mul_left _, hstarX.mul_left _⟩)
    (traceNorm_sub_sandwich_le b T.toCLM M)
  rw [ENNReal.toReal_add (T.isTraceClass.mul_left _) (hstarX.mul_left _)] at h
  rw [TraceClassOp.norm_def, TraceClassOp.toCLM_sub, TraceClassOp.toCLM_sandwich]
  exact h

/-- The same limit with the `ℝ≥0∞`-valued trace norm: `‖T - Q_M T Q_M‖₁ → 0`. -/
theorem tendsto_traceNorm_sub_sandwich_basisProj (T : TraceClassOp H) :
    Tendsto (fun M => traceNorm (T.toCLM - basisProj b M * T.toCLM * basisProj b M))
      atTop (𝓝 0) := by
  have hfin : ∀ M, traceNorm (T.toCLM - basisProj b M * T.toCLM * basisProj b M) ≠ ⊤ := by
    intro M
    have h := (T - TraceClassOp.sandwich (basisProj b M) (basisProj b M) T).isTraceClass
    rwa [TraceClassOp.toCLM_sub, TraceClassOp.toCLM_sandwich] at h
  have h := ENNReal.tendsto_ofReal (tendsto_norm_sub_sandwich_basisProj b T)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun M => ?_
  rw [TraceClassOp.norm_def, TraceClassOp.toCLM_sub, TraceClassOp.toCLM_sandwich,
    ENNReal.ofReal_toReal (hfin M)]

/-! ### The span of the matrix units is dense -/

/-- The matrix unit `|eₘ⟩⟨eₙ|`, as an element of `𝓢¹(H)`. -/
noncomputable def rankOneTC (m n : ℕ) : TraceClassOp H :=
  TraceClassOp.mk (rankOne (b n) (b m)) (isTraceClass_rankOne (b.orthonormal.1 n) (b m))

@[simp] theorem toCLM_rankOneTC (m n : ℕ) : (rankOneTC b m n).toCLM = rankOne (b n) (b m) := rfl

omit [CompleteSpace H] in
/-- **`Q_M X Q_M = ∑_{m,n ≤ M} ⟪eₘ, X eₙ⟫ |eₘ⟩⟨eₙ|`**: the truncation of `X` is a finite
combination of matrix units.  This is where `Q_M X Q_M` being finite rank *with range and
co-range in the span of the first `M + 1` basis vectors* is used. -/
theorem basisProj_mul_mul_basisProj (X : H →L[ℂ] H) (M : ℕ) :
    basisProj b M * X * basisProj b M
      = ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
          (inner ℂ (b m) (X (b n)) : ℂ) • rankOne (b n) (b m) := by
  have hone : ∀ m n : ℕ, rankOne (b m) (b m) * X * rankOne (b n) (b n)
      = (inner ℂ (b m) (X (b n)) : ℂ) • rankOne (b n) (b m) := by
    intro m n
    ext z
    simp only [mul_apply_eq_comp, rankOne_apply, smul_apply, map_smul, smul_smul]
    ring_nf
  rw [basisProj, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, hone]

/-- **A submodule of `𝓢¹(H)` containing every matrix unit `|eₘ⟩⟨eₙ|` is dense.**

By `tendsto_norm_sub_sandwich_basisProj` every `T` is the trace-norm limit of `Q_M T Q_M`, and
by `basisProj_mul_mul_basisProj` each `Q_M T Q_M` is a finite combination of matrix units. -/
theorem dense_of_forall_rankOne_mem {S : Submodule ℂ (TraceClassOp H)}
    (hS : ∀ (m n : ℕ) (x : TraceClassOp H), x.toCLM = rankOne (b n) (b m) → x ∈ S) :
    Dense (S : Set (TraceClassOp H)) := by
  have hmem : ∀ (T : TraceClassOp H) (M : ℕ),
      TraceClassOp.sandwich (basisProj b M) (basisProj b M) T ∈ S := by
    intro T M
    have hy : TraceClassOp.sandwich (basisProj b M) (basisProj b M) T
        = ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
            (inner ℂ (b m) (T.toCLM (b n)) : ℂ) • rankOneTC b m n := by
      refine TraceClassOp.toCLM_injective ?_
      rw [TraceClassOp.toCLM_sandwich, TraceClassOp.toCLM_sum, basisProj_mul_mul_basisProj]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TraceClassOp.toCLM_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [TraceClassOp.toCLM_smul, toCLM_rankOneTC]
    rw [hy]
    exact Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (hS m n _ rfl)
  intro T
  have htend : Tendsto (fun M => TraceClassOp.sandwich (basisProj b M) (basisProj b M) T)
      atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using tendsto_norm_sub_sandwich_basisProj b T
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun M => hmem T M)

/-- **The span of the matrix units `|eₘ⟩⟨eₙ|` is dense in `𝓢¹(H)`.** -/
theorem dense_span_rankOneTC :
    Dense (Submodule.span ℂ (Set.range fun p : ℕ × ℕ => rankOneTC b p.1 p.2) :
      Set (TraceClassOp H)) :=
  dense_of_forall_rankOne_mem b fun m n x hx => by
    have hxe : x = rankOneTC b m n := TraceClassOp.toCLM_injective (by rw [hx, toCLM_rankOneTC])
    rw [hxe]
    exact Submodule.subset_span ⟨(m, n), rfl⟩
