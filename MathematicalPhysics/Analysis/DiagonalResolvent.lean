/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.CompactResolventSpectrum
import MathematicalPhysics.Analysis.DiagonalCompact

/-!
# Compact inverses of unbounded diagonal operators

A real diagonal operator whose entries are at least one has a bounded diagonal inverse.  When
the entries tend to infinity outside finite sets, this inverse is compact.  We also identify
the unbounded inverse construction from `CompactResolvent` with the original diagonal operator.
-/

open Filter Topology
open scoped LinearPMap

namespace DiagonalOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inverseEnergy_norm_le_one (energy : ι → ℝ) (hlower : ∀ i, 1 ≤ energy i) (i : ι) :
    ‖((energy i : ℂ)⁻¹)‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hlower i))]
  exact inv_le_one_of_one_le₀ (hlower i)

/-- The bounded diagonal inverse of a real diagonal operator bounded below by one. -/
noncomputable def boundedInverse (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) : H →L[ℂ] H :=
  diagCLM b (fun i ↦ (energy i : ℂ)⁻¹) (inverseEnergy_norm_le_one energy hlower)

omit [CompleteSpace H] in
@[simp]
theorem boundedInverse_basis (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) (i : ι) :
    boundedInverse b energy hlower (b i) = (energy i : ℂ)⁻¹ • b i :=
  diagCLM_basis b _ _ i

omit [CompleteSpace H] in
theorem boundedInverse_injective (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) : Function.Injective (boundedInverse b energy hlower) := by
  intro x y hxy
  apply b.repr.injective
  apply lp.ext
  funext i
  have hi := congrArg (fun z : H ↦ b.repr z i) hxy
  simp only [boundedInverse, repr_diagCLM] at hi
  exact mul_left_cancel₀ (inv_ne_zero (by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower i))))) hi

omit [CompleteSpace H] in
/-- The range of the bounded inverse is exactly the maximal diagonal domain. -/
theorem range_boundedInverse (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) :
    LinearMap.range (boundedInverse b energy hlower).toLinearMap =
      diagDomain b (fun i ↦ (energy i : ℂ)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    apply diagCLM_mem_diagDomain b _ _ _
    intro i
    exact mul_inv_cancel₀ (by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower i))))
  · intro x hx
    let x' : diagDomain b (fun i ↦ (energy i : ℂ)) := ⟨x, hx⟩
    refine ⟨diagVal b (fun i ↦ (energy i : ℂ)) x', ?_⟩
    change boundedInverse b energy hlower
      (diagVal b (fun i ↦ (energy i : ℂ)) x') = x
    apply diagCLM_diagVal
    intro i
    exact inv_mul_cancel₀ (by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower i))))

omit [CompleteSpace H] in
/-- The unbounded inverse of `boundedInverse` is the original maximal diagonal operator. -/
theorem inversePMap_boundedInverse (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) :
    CompactResolvent.inversePMap (boundedInverse b energy hlower) =
      diagOp b (fun i ↦ (energy i : ℂ)) := by
  apply LinearPMap.ext
  · rw [CompactResolvent.domain_inversePMap, range_boundedInverse]
    rfl
  · intro x hxR hxD
    apply boundedInverse_injective b energy hlower
    rw [CompactResolvent.apply_inversePMap (boundedInverse_injective b energy hlower)]
    symm
    change boundedInverse b energy hlower
      (diagVal b (fun i ↦ (energy i : ℂ)) ⟨x, hxD⟩) = x
    apply diagCLM_diagVal
    intro i
    exact inv_mul_cancel₀ (by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (hlower i))))

/-- The bounded diagonal inverse is self-adjoint. -/
theorem isSelfAdjoint_boundedInverse (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) : IsSelfAdjoint (boundedInverse b energy hlower) := by
  rw [isSelfAdjoint_iff]
  apply star_diagCLM
  intro i
  simp

/-- A real diagonal operator is self-adjoint on its maximal domain. -/
theorem diagOp_adjoint_energy (b : HilbertBasis ι ℂ H) (energy : ι → ℝ) :
    (diagOp b (fun i ↦ (energy i : ℂ)))† = diagOp b (fun i ↦ (energy i : ℂ)) := by
  apply diagOp_adjoint
  intro i
  simp

omit [CompleteSpace H] in
/-- Zero is a bounded resolvent point of the diagonal operator, with resolvent equal to the
negative of its bounded inverse. -/
theorem hasBoundedResolventAt_zero_diagOp (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) :
    (diagOp b (fun i ↦ (energy i : ℂ))).HasBoundedResolventAt 0 := by
  rw [← inversePMap_boundedInverse b energy hlower]
  exact CompactResolvent.hasBoundedResolventAt_zero
    (boundedInverse_injective b energy hlower)

/-- Reciprocal diagonal entries tend to zero when the energies tend to infinity. -/
theorem tendsto_inverseEnergy_zero (energy : ι → ℝ)
    (hinfty : Tendsto energy cofinite atTop) :
    Tendsto (fun i ↦ (energy i : ℂ)⁻¹) cofinite (𝓝 0) := by
  have hreal : Tendsto (fun i ↦ (energy i)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hinfty
  convert hreal.ofReal using 1 <;> simp

/-- The bounded inverse is compact when the real diagonal energies diverge along the cofinite
filter. -/
theorem isCompactOperator_boundedInverse (b : HilbertBasis ι ℂ H) (energy : ι → ℝ)
    (hlower : ∀ i, 1 ≤ energy i) (hinfty : Tendsto energy cofinite atTop) :
    IsCompactOperator (boundedInverse b energy hlower) := by
  exact isCompactOperator_diagCLM_of_tendsto_zero b _ _
    (tendsto_inverseEnergy_zero energy hinfty)

end DiagonalOperator
