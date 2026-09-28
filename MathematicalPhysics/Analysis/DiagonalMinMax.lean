/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.DiagonalOperator
import MathematicalPhysics.Analysis.MinMaxEigenvalues

/-!
# Min--max levels of diagonal unbounded operators

This file specializes the abstract min--max theorem to the maximal domain of an actual
unbounded diagonal operator.  The domain carries the norm and inner product inherited from the
ambient Hilbert space; no completeness of that domain is required.
-/

open scoped InnerProductSpace LinearPMap

namespace DiagonalOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hilbert-basis vector, regarded as an element of every diagonal operator domain. -/
noncomputable def domainBasis (b : HilbertBasis ℕ ℂ H) (energy : ℕ → ℝ) (n : ℕ) :
    diagDomain b (fun k ↦ (energy k : ℂ)) :=
  ⟨b n, basis_mem_diagDomain b _ n⟩

theorem orthonormal_domainBasis (b : HilbertBasis ℕ ℂ H) (energy : ℕ → ℝ) :
    Orthonormal ℂ (domainBasis b energy) := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪b i, b j⟫_ℂ = _
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- Parseval's identity remains valid on the inherited-norm diagonal domain. -/
theorem hasSum_sq_norm_inner_domainBasis (b : HilbertBasis ℕ ℂ H) (energy : ℕ → ℝ)
    (x : diagDomain b (fun k ↦ (energy k : ℂ))) :
    HasSum (fun n ↦ ‖⟪domainBasis b energy n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [domainBasis] using MinMax.hasSum_sq_norm_inner b (x : H)

/-- The quadratic form of the diagonal operator is the weighted coefficient series on its
maximal domain.  In particular, domain membership supplies the summability needed here. -/
theorem hasSum_re_inner_diagOp (b : HilbertBasis ℕ ℂ H) (energy : ℕ → ℝ)
    (x : diagDomain b (fun k ↦ (energy k : ℂ))) :
    HasSum (fun n ↦ energy n * ‖⟪domainBasis b energy n, x⟫_ℂ‖ ^ 2)
      (inner ℂ (x : H) (diagOp b (fun k ↦ (energy k : ℂ)) x)).re := by
  have h := Complex.hasSum_re
    (b.hasSum_inner_mul_inner (x : H) (diagOp b (fun k ↦ (energy k : ℂ)) x))
  have hterm (n : ℕ) :
      (inner ℂ (x : H) (b n) *
        inner ℂ (b n) (diagOp b (fun k ↦ (energy k : ℂ)) x)).re =
        energy n * ‖⟪domainBasis b energy n, x⟫_ℂ‖ ^ 2 := by
    have hleft : inner ℂ (x : H) (b n) =
        (starRingEnd ℂ) (inner ℂ (b n) (x : H)) :=
      (inner_conj_symm (x : H) (b n)).symm
    have hright : inner ℂ (b n) (diagOp b (fun k ↦ (energy k : ℂ)) x) =
        (energy n : ℂ) * inner ℂ (b n) (x : H) := by
      simpa only [b.repr_apply_apply] using
        (repr_diagOp b (fun k ↦ (energy k : ℂ)) x n)
    have hdomain : inner ℂ (domainBasis b energy n) x = inner ℂ (b n) (x : H) := rfl
    rw [hleft, hright, hdomain]
    have hcomm :
        (starRingEnd ℂ) (inner ℂ (b n) (x : H)) *
            ((energy n : ℂ) * inner ℂ (b n) (x : H)) =
          (energy n : ℂ) *
            ((starRingEnd ℂ) (inner ℂ (b n) (x : H)) * inner ℂ (b n) (x : H)) := by
      ring
    rw [hcomm, RCLike.conj_mul]
    have hc : (energy n : ℂ) * (‖inner ℂ (b n) (x : H)‖ : ℂ) ^ 2 =
        ((energy n * ‖inner ℂ (b n) (x : H)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    calc
      ((energy n : ℂ) * (‖inner ℂ (b n) (x : H)‖ : ℂ) ^ 2).re =
          (((energy n * ‖inner ℂ (b n) (x : H)‖ ^ 2 : ℝ) : ℂ)).re :=
        congrArg Complex.re hc
      _ = energy n * ‖inner ℂ (b n) (x : H)‖ ^ 2 := Complex.ofReal_re _
  simpa only [hterm] using h

/-- **Courant--Fischer for a real diagonal unbounded operator.**  If the diagonal entries are
nondecreasing, the `j`th min--max level of its quadratic form on the maximal operator domain is
the `j`th diagonal entry. -/
theorem minMax_level_diagOp (b : HilbertBasis ℕ ℂ H) (energy : ℕ → ℝ)
    (henergy : Monotone energy) (j : ℕ) :
    MinMax.level
        (fun x : diagDomain b (fun k ↦ (energy k : ℂ)) ↦
          (inner ℂ (x : H) (diagOp b (fun k ↦ (energy k : ℂ)) x)).re)
        j = (energy j : EReal) := by
  apply MinMax.level_eq_of_diagonal _ (domainBasis b energy) energy
    (orthonormal_domainBasis b energy) henergy
    (hasSum_sq_norm_inner_domainBasis b energy)
  · intro x
    exact (hasSum_re_inner_diagOp b energy x).summable
  · intro x
    exact (hasSum_re_inner_diagOp b energy x).tsum_eq.symm

end DiagonalOperator
