/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.Analysis.MinMax
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Min--max levels from ordered spectral data

This file supplies the linear-algebra bridge between the abstract variational levels in
`Analysis.MinMax` and an ordered orthonormal family of eigenvectors.  The two hypotheses of
`level_eq_of_orthonormal` are the usual spectral estimates: the form is at most the `j`th
energy on the span of the first `j + 1` vectors, and at least that energy on the orthogonal
complement of the first `j` vectors.

The substantive point in the lower bound is the dimension argument: every `(j+1)`-dimensional
trial space contains a nonzero vector orthogonal to the first `j` vectors.
-/

open scoped InnerProductSpace

namespace MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The span of the first `n` vectors in a sequence. -/
def initialSpan (b : ℕ → E) (n : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun i : Fin n ↦ b i)

theorem finrank_initialSpan {b : ℕ → E} (hb : Orthonormal ℂ b) (n : ℕ) :
    Module.finrank ℂ (initialSpan b n) = n := by
  rw [initialSpan, finrank_span_eq_card]
  · exact Fintype.card_fin n
  · exact hb.linearIndependent.comp _ Fin.val_injective

theorem inner_eq_zero_of_mem_initialSpan {b : ℕ → E} (hb : Orthonormal ℂ b)
    {n k : ℕ} (hk : n ≤ k) {x : E} (hx : x ∈ initialSpan b n) :
    ⟪b k, x⟫_ℂ = 0 := by
  rw [initialSpan] at hx
  refine Submodule.span_induction (p := fun x _ ↦ ⟪b k, x⟫_ℂ = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    rw [orthonormal_iff_ite.mp hb]
    simp [ne_of_gt (lt_of_lt_of_le i.isLt hk)]
  · simp
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_right, hx, mul_zero]

/-- Parseval's identity for a countable Hilbert basis, in the real squared-norm form used by
diagonal quadratic forms. -/
theorem hasSum_sq_norm_inner (b : HilbertBasis ℕ ℂ E) (x : E) :
    HasSum (fun n ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  change HasSum (fun n ↦ Complex.re (⟪x, b n⟫_ℂ * ⟪b n, x⟫_ℂ))
    (Complex.re ⟪x, x⟫_ℂ) at h
  have hterm (n : ℕ) :
      Complex.re (⟪x, b n⟫_ℂ * ⟪b n, x⟫_ℂ) = ‖⟪b n, x⟫_ℂ‖ ^ 2 := by
    have hinner : ⟪x, b n⟫_ℂ = starRingEnd ℂ ⟪b n, x⟫_ℂ :=
      (inner_conj_symm x (b n)).symm
    rw [hinner, Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hself : Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    change RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2
    exact inner_self_eq_norm_sq x
  rw [hself] at h
  simpa only [hterm] using h

/-- Every `(j+1)`-dimensional subspace contains a nonzero vector orthogonal to the first `j`
members of an arbitrary family.  Orthonormality is not needed for this dimension argument. -/
theorem exists_ne_zero_mem_orthogonal_initial {b : ℕ → E} {j : ℕ}
    (V : Submodule ℂ E) (hV : Module.finrank ℂ V = j + 1) :
    ∃ x : E, x ∈ V ∧ x ≠ 0 ∧ ∀ i < j, ⟪b i, x⟫_ℂ = 0 := by
  let f : V →ₗ[ℂ] (Fin j → ℂ) :=
    { toFun := fun x i ↦ ⟪b i, x.1⟫_ℂ
      map_add' := by
        intro x y
        funext i
        exact inner_add_right _ _ _
      map_smul' := by
        intro c x
        funext i
        exact inner_smul_right _ _ _ }
  let _ : FiniteDimensional ℂ V := .of_finrank_eq_succ hV
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [hV]
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x.1, x.2, ?_, ?_⟩
  · intro hx
    apply hx0
    exact Subtype.ext hx
  · intro i hi
    have hfi : f x ⟨i, hi⟩ = 0 := by
      rw [LinearMap.mem_ker.mp hxker]
      rfl
    exact hfi

/-- Every `(j+1)`-dimensional subspace contains a unit vector orthogonal to the first `j`
members of an arbitrary family. -/
theorem exists_unit_mem_orthogonal_initial {b : ℕ → E} {j : ℕ}
    (V : Submodule ℂ E) (hV : Module.finrank ℂ V = j + 1) :
    ∃ x : E, x ∈ V ∧ ‖x‖ = 1 ∧ ∀ i < j, ⟪b i, x⟫_ℂ = 0 := by
  obtain ⟨y, hyV, hy0, hyorth⟩ :=
    exists_ne_zero_mem_orthogonal_initial (b := b) V hV
  let c : ℂ := (‖y‖ : ℂ)⁻¹
  refine ⟨c • y, V.smul_mem c hyV, ?_, ?_⟩
  · have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    rw [norm_smul]
    simp [c, hnorm]
  · intro i hi
    rw [inner_smul_right, hyorth i hi, mul_zero]

/-- Ordered spectral estimates on an orthonormal family identify the abstract min--max levels.

The upper estimate is only requested on the finite spectral flag.  The lower estimate is
requested on its orthogonal complement.  For a diagonal quadratic form with nondecreasing
eigenvalues, these are exactly the two estimates obtained by expanding in the eigenbasis. -/
theorem level_eq_of_orthonormal (q : E → ℝ) (b : ℕ → E) (energy : ℕ → ℝ)
    (hb : Orthonormal ℂ b)
    (hupper : ∀ (j : ℕ) (x : E), x ∈ initialSpan b (j + 1) → ‖x‖ = 1 → q x ≤ energy j)
    (hlower : ∀ (j : ℕ) (x : E), (∀ i < j, ⟪b i, x⟫_ℂ = 0) → ‖x‖ = 1 → energy j ≤ q x)
    (j : ℕ) :
    level q j = (energy j : EReal) := by
  apply le_antisymm
  · apply (level_le_subspaceUpperValue q j (initialSpan b (j + 1)) (finrank_initialSpan hb _)).trans
    apply iSup_le
    intro x
    exact EReal.coe_le_coe_iff.mpr (hupper j x.1 x.2.1 x.2.2)
  · apply le_iInf
    intro V
    obtain ⟨x, hxV, hxnorm, hxorth⟩ :=
      exists_unit_mem_orthogonal_initial V.1 V.2
    exact (EReal.coe_le_coe_iff.mpr (hlower j x hxorth hxnorm)).trans
      (coe_le_subspaceUpperValue q V.1 hxV hxnorm)

/-- A quadratic form diagonal in a complete orthonormal sequence has min--max levels equal to
its ordered diagonal entries.  Stating completeness as Parseval's identity lets this theorem
apply to noncomplete form domains as well as Hilbert spaces. -/
theorem level_eq_of_diagonal (q : E → ℝ) (b : ℕ → E) (energy : ℕ → ℝ)
    (hb : Orthonormal ℂ b) (henergy : Monotone energy)
    (hparseval : ∀ x, HasSum (fun n ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hsummable : ∀ x, Summable (fun n ↦ energy n * ‖⟪b n, x⟫_ℂ‖ ^ 2))
    (hdiag : ∀ x, q x = ∑' n, energy n * ‖⟪b n, x⟫_ℂ‖ ^ 2)
    (j : ℕ) :
    level q j = (energy j : EReal) := by
  apply level_eq_of_orthonormal q b energy hb
  · intro k x hx hxnorm
    rw [hdiag]
    have hsquare := (hparseval x).summable
    calc
      (∑' n, energy n * ‖⟪b n, x⟫_ℂ‖ ^ 2) ≤
          ∑' n, energy k * ‖⟪b n, x⟫_ℂ‖ ^ 2 := by
        apply Summable.tsum_le_tsum _ (hsummable x) (hsquare.mul_left (energy k))
        intro n
        by_cases hn : n ≤ k
        · exact mul_le_mul_of_nonneg_right (henergy hn) (sq_nonneg _)
        · have hz : ⟪b n, x⟫_ℂ = 0 :=
            inner_eq_zero_of_mem_initialSpan hb
              (Nat.add_one_le_iff.mpr (Nat.lt_of_not_ge hn)) hx
          simp [hz]
      _ = energy k * ‖x‖ ^ 2 := by
        rw [tsum_mul_left, (hparseval x).tsum_eq]
      _ = energy k := by rw [hxnorm, one_pow, mul_one]
  · intro k x hxorth hxnorm
    rw [hdiag]
    have hsquare := (hparseval x).summable
    calc
      energy k = energy k * ‖x‖ ^ 2 := by rw [hxnorm, one_pow, mul_one]
      _ = ∑' n, energy k * ‖⟪b n, x⟫_ℂ‖ ^ 2 := by
        rw [tsum_mul_left, (hparseval x).tsum_eq]
      _ ≤ ∑' n, energy n * ‖⟪b n, x⟫_ℂ‖ ^ 2 := by
        apply Summable.tsum_le_tsum _ (hsquare.mul_left (energy k)) (hsummable x)
        intro n
        by_cases hn : n < k
        · simp [hxorth n hn]
        · exact mul_le_mul_of_nonneg_right (henergy (Nat.le_of_not_gt hn)) (sq_nonneg _)

/-- Hilbert-basis specialization of `level_eq_of_diagonal`; Parseval is automatic. -/
theorem level_eq_of_diagonal_hilbertBasis (q : E → ℝ) (b : HilbertBasis ℕ ℂ E)
    (energy : ℕ → ℝ) (henergy : Monotone energy)
    (hsummable : ∀ x, Summable (fun n ↦ energy n * ‖⟪b n, x⟫_ℂ‖ ^ 2))
    (hdiag : ∀ x, q x = ∑' n, energy n * ‖⟪b n, x⟫_ℂ‖ ^ 2)
    (j : ℕ) :
    level q j = (energy j : EReal) :=
  level_eq_of_diagonal q b energy b.orthonormal henergy (hasSum_sq_norm_inner b)
    hsummable hdiag j

end MinMax
