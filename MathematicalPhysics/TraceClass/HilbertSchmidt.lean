/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Hilbert–Schmidt sum and its independence of the basis

The whole of trace-class theory rests on one fact: the quantity `∑ᵢ ⟪eᵢ, |T| eᵢ⟫` does not
depend on the choice of Hilbert basis `{eᵢ}`.  Since `⟪eᵢ, |T| eᵢ⟫ = ‖ |T|^{1/2} eᵢ ‖²`, that
statement is a special case of the basis independence of the **Hilbert–Schmidt sum**

`hsSum S b = ∑ᵢ ‖S eᵢ‖²`

for a self-adjoint `S`, which is what this file proves.  The proof is the classical one:
expand each `‖S eᵢ‖²` by Parseval in a second basis, exchange the order of summation, and use
self-adjointness to move `S` across the inner product.

Everything is valued in `ℝ≥0∞`, so that no summability hypotheses are needed anywhere and the
exchange of summation is unconditional (`ENNReal.tsum_comm`).  The price is that `hsSum` may
be `⊤`; that is exactly the statement that `S` is not Hilbert–Schmidt.

## Main results

* `HilbertBasis.hasSum_norm_sq_inner` — Parseval's identity.
* `hsSum_eq_hsSum` — **the Hilbert–Schmidt sum is independent of the basis**, for a
  self-adjoint operator.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

omit [CompleteSpace H] in
/-- **Parseval's identity** in the form we need: the squared moduli of the coefficients of `x`
in a Hilbert basis sum to `‖x‖²`. -/
theorem HilbertBasis.hasSum_norm_sq_inner (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  -- Take real parts of the `ℂ`-valued Parseval sum, which lands us directly in `ℝ`.
  have h2 := (RCLike.reCLM (K := ℂ)).hasSum (b.hasSum_inner_mul_inner x x)
  have term : ∀ i, RCLike.re (inner ℂ x (b i) * inner ℂ (b i) x) = ‖inner ℂ (b i) x‖ ^ 2 := by
    intro i
    rw [← inner_conj_symm x (b i), RCLike.conj_mul]
    norm_cast
  simpa only [RCLike.reCLM_apply, term, inner_self_eq_norm_sq] using h2

omit [CompleteSpace H] in
/-- Parseval's identity in `ℝ≥0∞`, where no summability side conditions arise. -/
theorem HilbertBasis.tsum_enorm_sq_inner (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ((‖inner ℂ (b i) x‖₊ : ℝ≥0∞)) ^ 2 = (‖x‖₊ : ℝ≥0∞) ^ 2 := by
  have h := b.hasSum_norm_sq_inner x
  have h1 : HasSum (fun i => ((‖inner ℂ (b i) x‖₊ ^ 2 : ℝ≥0) : ℝ)) ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    exact h
  have h3 := ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp h1)
  have hsq : ∀ r : ℝ≥0, ((r ^ 2 : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) ^ 2 := by
    intro r; push_cast; ring
  calc ∑' i, ((‖inner ℂ (b i) x‖₊ : ℝ≥0∞)) ^ 2
      = ∑' i, ((‖inner ℂ (b i) x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := tsum_congr fun i => (hsq _).symm
    _ = ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := h3.tsum_eq
    _ = (‖x‖₊ : ℝ≥0∞) ^ 2 := hsq _

/-- The **Hilbert–Schmidt sum** of `S` relative to a Hilbert basis, valued in `ℝ≥0∞`.
It is finite exactly when `S` is a Hilbert–Schmidt operator. -/
noncomputable def hsSum (S : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) : ℝ≥0∞ :=
  ∑' i, (‖S (b i)‖₊ : ℝ≥0∞) ^ 2

omit [CompleteSpace H] in
/-- Expanding the Hilbert–Schmidt sum of `S` in a second basis: a double sum of squared
matrix elements. -/
theorem hsSum_eq_tsum_tsum (S : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) :
    hsSum S b = ∑' (i : ι) (j : κ), (‖inner ℂ (c j) (S (b i))‖₊ : ℝ≥0∞) ^ 2 := by
  refine tsum_congr fun i => ?_
  exact (c.tsum_enorm_sq_inner (S (b i))).symm

/-- **The Hilbert–Schmidt sum of a self-adjoint operator does not depend on the basis.**

This is the fact that makes the trace norm well defined. -/
theorem hsSum_eq_hsSum {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) : hsSum S b = hsSum S c := by
  -- Move `S` from one side of the inner product to the other.
  have hmove : ∀ (i : ι) (j : κ),
      inner ℂ (c j) (S (b i)) = (starRingEnd ℂ) (inner ℂ (b i) (S (c j))) := by
    intro i j
    have hadj := ContinuousLinearMap.adjoint_inner_left S (b i) (c j)
    rw [hS.adjoint_eq] at hadj
    rw [inner_conj_symm]
    exact hadj.symm
  have hnorm : ∀ (i : ι) (j : κ),
      ‖inner ℂ (c j) (S (b i))‖₊ = ‖inner ℂ (b i) (S (c j))‖₊ := by
    intro i j
    rw [hmove i j, starRingEnd_apply]
    exact nnnorm_star _
  calc hsSum S b
      = ∑' (i : ι) (j : κ), (‖inner ℂ (c j) (S (b i))‖₊ : ℝ≥0∞) ^ 2 :=
        hsSum_eq_tsum_tsum S b c
    _ = ∑' (i : ι) (j : κ), (‖inner ℂ (b i) (S (c j))‖₊ : ℝ≥0∞) ^ 2 := by
        exact tsum_congr fun i => tsum_congr fun j => by rw [hnorm i j]
    _ = ∑' (j : κ) (i : ι), (‖inner ℂ (b i) (S (c j))‖₊ : ℝ≥0∞) ^ 2 := ENNReal.tsum_comm
    _ = hsSum S c := (hsSum_eq_tsum_tsum S c b).symm
