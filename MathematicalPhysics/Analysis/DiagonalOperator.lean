/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import MathematicalPhysics.Analysis.Misc

/-!
# Diagonal unbounded operators in a Hilbert basis

Fix a Hilbert basis `b : HilbertBasis ι ℂ H` and a family of "eigenvalues" `w : ι → ℂ`.  The
**diagonal operator** `T_w` is the unbounded operator

```
D(T_w) = {x | ∑ᵢ ‖w i * ⟪b i, x⟫‖² < ∞},      ⟪b i, T_w x⟫ = w i * ⟪b i, x⟫.
```

This is the *maximal* domain: no closure and no spectral theorem are involved, only `ℓ²`
bookkeeping through `HilbertBasis.repr`.  This construction applies to arbitrary Hilbert bases;
number operators, oscillators, and
rotor--oscillator normal forms are examples.

## Main definitions

* `DiagonalOperator.diagDomain b w` — the maximal domain, as a `Submodule ℂ H`.
* `DiagonalOperator.diagVal b w` — the action, as a function on the domain.
* `DiagonalOperator.diagOp b w` — the pair of the two, as a `LinearPMap`.
* `DiagonalOperator.diagCLM b w hw` — the *bounded* diagonal operator, when `‖w i‖ ≤ 1` for every
  `i`.

## Main results

* `DiagonalOperator.diagOp_isClosed` — a diagonal operator is always closed.  The graph is the
  intersection over `i` of the closed sets `{(x, y) | ⟪b i, y⟫ = w i ⟪b i, x⟫}`, so no
  sequential argument is needed.
* `DiagonalOperator.diagOp_isFormalAdjoint` — real eigenvalues give a symmetric operator.
* `DiagonalOperator.diagOp_adjoint` — real eigenvalues give a **self-adjoint** operator: `T_w† =
  T_w`.
  The inclusion `T_w† ≤ T_w` is obtained by testing the adjoint against the basis vectors,
  which always lie in the domain.
* `DiagonalOperator.diagOp_re_inner_nonneg` — non-negative eigenvalues give a positive operator.
* `DiagonalOperator.diagVal_diagVal` — composition: `T_w (T_v x) = T_{wv} x`.
* `DiagonalOperator.diagCLM_diagVal`, `DiagonalOperator.diagVal_diagCLM` — `T_{w⁻¹}` inverts `T_w`
  on both sides.
* `DiagonalOperator.diagCLM_basis`, `DiagonalOperator.norm_diagCLM_le_of_bound`,
  `DiagonalOperator.star_diagCLM` — the
  bounded diagonal operator acts by its eigenvalues on the basis, has norm at most any bound on
  them, and is self-adjoint when they are real.
-/

open scoped LinearPMap
open Submodule

namespace DiagonalOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two vectors with the same coefficients in a Hilbert basis are equal.  This is the workhorse
for all the identities below: everything is checked coefficientwise. -/
theorem eq_of_repr_eq (b : HilbertBasis ι ℂ H) {x y : H} (h : ∀ i, b.repr x i = b.repr y i) :
    x = y :=
  b.repr.injective (lp.ext (funext h))

section Domain

variable (b : HilbertBasis ι ℂ H) (w : ι → ℂ)

/-- The **maximal domain** of the diagonal operator with eigenvalues `w`: the vectors whose
weighted coefficient sequence `i ↦ w i ⟪b i, x⟫` is still square-summable. -/
def diagDomain : Submodule ℂ H where
  carrier := {x : H | Memℓp (fun i => w i * b.repr x i) 2}
  add_mem' {x y} hx hy := by
    have h : (fun i => w i * b.repr (x + y) i)
        = (fun i => w i * b.repr x i) + fun i => w i * b.repr y i := by
      funext i; simp [mul_add]
    change Memℓp (fun i => w i * b.repr (x + y) i) 2
    rw [h]
    exact hx.add hy
  zero_mem' := by
    have h : (fun i => w i * b.repr (0 : H) i) = 0 := by funext i; simp
    change Memℓp (fun i => w i * b.repr (0 : H) i) 2
    rw [h]
    exact zero_memℓp
  smul_mem' c x hx := by
    have h : (fun i => w i * b.repr (c • x) i) = c • fun i => w i * b.repr x i := by
      funext i; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    change Memℓp (fun i => w i * b.repr (c • x) i) 2
    rw [h]
    exact hx.const_smul c

lemma mem_diagDomain_iff (x : H) :
    x ∈ diagDomain b w ↔ Memℓp (fun i => w i * b.repr x i) 2 := Iff.rfl

/-- The coefficients of a basis vector: `⟪b j, b i⟫ = 0` off the diagonal. -/
lemma repr_basis_eq_zero {i j : ι} (hj : j ≠ i) : b.repr (b i) j = 0 := by
  simp [b.repr_apply_apply, b.orthonormal.2 hj]

/-- Each basis vector lies in every diagonal domain: its coefficient sequence has a single
nonzero entry, so weighting it changes nothing but a scalar. -/
theorem basis_mem_diagDomain (i : ι) : b i ∈ diagDomain b w := by
  have h : (fun j => w j * b.repr (b i) j) = w i • ⇑(b.repr (b i)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [repr_basis_eq_zero b hj]
  rw [mem_diagDomain_iff, h]
  exact (b.repr (b i)).2.const_smul (w i)

/-- Every finite linear combination of basis vectors lies in every diagonal domain. -/
theorem span_range_le_diagDomain : span ℂ (Set.range b) ≤ diagDomain b w :=
  span_le.2 (Set.range_subset_iff.2 (basis_mem_diagDomain b w))

/-- A diagonal domain is dense, since it contains the span of the basis.  This is what makes
the adjoint well behaved. -/
theorem dense_diagDomain : Dense (diagDomain b w : Set H) := by
  refine dense_iff_topologicalClosure_eq_top.mpr (eq_top_iff.2 ?_)
  rw [← b.dense_span]
  exact Submodule.topologicalClosure_mono (span_range_le_diagDomain b w)

/-- Domains are ordered the other way round from the eigenvalues: bigger eigenvalues, smaller
domain. -/
theorem diagDomain_mono {v : ι → ℂ} (h : ∀ i, ‖v i‖ ≤ ‖w i‖) :
    diagDomain b w ≤ diagDomain b v := fun x hx =>
  Memℓp.mono' hx fun i => by
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right (h i) (norm_nonneg (b.repr x i))

/-- The action of the diagonal operator: multiply the coefficient sequence by `w`. -/
noncomputable def diagVal (x : diagDomain b w) : H :=
  b.repr.symm ⟨fun i => w i * b.repr (x : H) i, x.2⟩

@[simp] lemma repr_diagVal (x : diagDomain b w) (i : ι) :
    b.repr (diagVal b w x) i = w i * b.repr (x : H) i := by
  simp [diagVal]

/-- The diagonal operator `T_w`, with its maximal domain, as an unbounded operator. -/
noncomputable def diagOp : H →ₗ.[ℂ] H where
  domain := diagDomain b w
  toFun :=
    { toFun := diagVal b w
      map_add' x y := eq_of_repr_eq b fun i => by
        simp [mul_add]
      map_smul' c x := eq_of_repr_eq b fun i => by
        simp only [repr_diagVal, Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }

@[simp] lemma diagOp_domain : (diagOp b w).domain = diagDomain b w := rfl

@[simp] lemma diagOp_apply (x : (diagOp b w).domain) : diagOp b w x = diagVal b w x := rfl

@[simp] lemma repr_diagOp (x : (diagOp b w).domain) (i : ι) :
    b.repr (diagOp b w x) i = w i * b.repr (x : H) i := repr_diagVal b w x i

/-- The diagonal operator acts on a basis vector by its eigenvalue. -/
@[simp] theorem diagOp_basis (i : ι) :
    diagOp b w ⟨b i, basis_mem_diagDomain b w i⟩ = w i • b i :=
  eq_of_repr_eq b fun j => by
    rw [repr_diagOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j i with rfl | hj
    · rfl
    · rw [repr_basis_eq_zero b hj, mul_zero, mul_zero]

/-- Membership in the graph of a diagonal operator is a purely coefficientwise condition; in
particular it does not mention the domain.  This is what makes closedness immediate. -/
theorem mem_diagOp_graph_iff (p : H × H) :
    p ∈ (diagOp b w).graph ↔ ∀ i, b.repr p.2 i = w i * b.repr p.1 i := by
  constructor
  · intro hp
    rw [LinearPMap.mem_graph_iff] at hp
    obtain ⟨u, hu1, hu2⟩ := hp
    intro i
    rw [← hu1, ← hu2, repr_diagOp]
  · intro h
    have hmem : p.1 ∈ diagDomain b w :=
      Memℓp.mono' (b.repr p.2).2 fun i => le_of_eq (congrArg norm (h i).symm)
    rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨p.1, hmem⟩, rfl, eq_of_repr_eq b fun i => by rw [repr_diagOp]; exact (h i).symm⟩

/-- **A diagonal operator is closed.**  Its graph is the intersection, over the basis indices,
of the zero sets of the continuous functions `(x, y) ↦ ⟪b i, y⟫ - w i ⟪b i, x⟫`, so closedness
needs no approximation argument at all. -/
theorem diagOp_isClosed : (diagOp b w).IsClosed := by
  have hgraph : ((diagOp b w).graph : Set (H × H))
      = ⋂ i, {p : H × H | inner ℂ (b i) p.2 - w i * inner ℂ (b i) p.1 = 0} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, sub_eq_zero, SetLike.mem_coe]
    simpa only [b.repr_apply_apply] using mem_diagOp_graph_iff b w p
  rw [LinearPMap.IsClosed, hgraph]
  refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  exact (continuous_const.inner continuous_snd).sub
    ((continuous_const.inner continuous_fst).const_smul (w i))

end Domain

section Symmetric

variable (b : HilbertBasis ι ℂ H) {w : ι → ℂ}

/-- **A diagonal operator with real eigenvalues is symmetric.**  Both `⟪T x, y⟫` and `⟪x, T y⟫`
are the sum of the same family `i ↦ w i ⟪x, b i⟫ ⟪b i, y⟫`, by Parseval. -/
theorem diagOp_isFormalAdjoint (hw : ∀ i, (starRingEnd ℂ) (w i) = w i) :
    (diagOp b w).IsFormalAdjoint (diagOp b w) := by
  intro x y
  have hx : ∀ i, inner ℂ (diagOp b w x) (b i) = w i * inner ℂ (x : H) (b i) := fun i => by
    rw [← inner_conj_symm (diagOp b w x) (b i), ← inner_conj_symm (x : H) (b i),
      ← b.repr_apply_apply, ← b.repr_apply_apply, repr_diagOp, map_mul, hw i]
  have hy : ∀ i, inner ℂ (b i) (diagOp b w y) = w i * inner ℂ (b i) (y : H) := fun i => by
    rw [← b.repr_apply_apply, ← b.repr_apply_apply, repr_diagOp]
  have hfun : (fun i => inner ℂ (x : H) (b i) * inner ℂ (b i) (diagOp b w y))
      = fun i => inner ℂ (diagOp b w x) (b i) * inner ℂ (b i) (y : H) := by
    funext i; rw [hx i, hy i]; ring
  have h2 := b.hasSum_inner_mul_inner (x : H) (diagOp b w y)
  rw [hfun] at h2
  exact (b.hasSum_inner_mul_inner (diagOp b w x) (y : H)).unique h2

/-- **A diagonal operator with non-negative eigenvalues is positive**: `⟪x, T x⟫` has
non-negative real part, being the sum of the non-negative family `i ↦ r i ‖⟪b i, x⟫‖²`. -/
theorem diagOp_re_inner_nonneg (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (x : (diagOp b fun i => (r i : ℂ)).domain) :
    0 ≤ (inner ℂ (x : H) (diagOp b (fun i => (r i : ℂ)) x)).re := by
  have hterm : ∀ i, inner ℂ (x : H) (b i) * inner ℂ (b i) (diagOp b (fun i => (r i : ℂ)) x)
      = ((r i * ‖b.repr (x : H) i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [← inner_conj_symm (x : H) (b i)]
    simp only [← b.repr_apply_apply, repr_diagOp]
    have hcomm : (starRingEnd ℂ) (b.repr (x : H) i) * ((r i : ℂ) * b.repr (x : H) i)
        = (r i : ℂ) * ((starRingEnd ℂ) (b.repr (x : H) i) * b.repr (x : H) i) := by ring
    rw [hcomm, RCLike.conj_mul]
    push_cast
    norm_num
  refine (Complex.hasSum_re (b.hasSum_inner_mul_inner (x : H)
    (diagOp b (fun i => (r i : ℂ)) x))).nonneg fun i => ?_
  rw [hterm i, Complex.ofReal_re]
  have := hr i
  positivity

variable [CompleteSpace H]

/-- The adjoint of a diagonal operator with real eigenvalues is again diagonal,
coefficientwise.  Testing the defining identity of the adjoint against `b i` — which always
lies in the domain — reads off the `i`-th coefficient of `T† y`. -/
theorem repr_adjoint_diagOp (hw : ∀ i, (starRingEnd ℂ) (w i) = w i)
    (y : ((diagOp b w)†).domain) (i : ι) :
    b.repr ((diagOp b w)† y) i = w i * b.repr (y : H) i := by
  have hfa := LinearPMap.adjoint_isFormalAdjoint (T := diagOp b w) (dense_diagDomain b w)
  have h := hfa y ⟨b i, basis_mem_diagDomain b w i⟩
  rw [diagOp_basis, inner_smul_right] at h
  rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm (b i) ((diagOp b w)† y), h,
    map_mul, hw i, inner_conj_symm]

/-- **A diagonal operator with real eigenvalues is self-adjoint.**

`T ≤ T†` is symmetry.  Conversely `repr_adjoint_diagOp` shows that the coefficients of `T† y`
are the weighted coefficients of `y`; they are square-summable because `T† y` is a vector of
`H`, so `y` already lies in the maximal domain `D(T)` and `T y = T† y`. -/
theorem diagOp_adjoint (hw : ∀ i, (starRingEnd ℂ) (w i) = w i) :
    (diagOp b w)† = diagOp b w := by
  refine le_antisymm (LinearPMap.le_of_le_graph fun p hp => ?_)
    ((diagOp_isFormalAdjoint b hw).le_adjoint (dense_diagDomain b w))
  rw [LinearPMap.mem_graph_iff] at hp
  obtain ⟨u, hu1, hu2⟩ := hp
  rw [mem_diagOp_graph_iff]
  intro i
  rw [← hu1, ← hu2, repr_adjoint_diagOp b hw u i]

end Symmetric

section Compose

variable (b : HilbertBasis ι ℂ H) (v w : ι → ℂ)

/-- Being in the domain of the composite `T_w ∘ T_v` is the same as being in the domain of
`T_{wv}`: both say that `i ↦ w i · v i · ⟪b i, x⟫` is square-summable. -/
theorem diagVal_mem_diagDomain_iff {x : H} (hv : x ∈ diagDomain b v) :
    diagVal b v ⟨x, hv⟩ ∈ diagDomain b w ↔ x ∈ diagDomain b fun i => w i * v i := by
  have h : (fun i => w i * b.repr (diagVal b v ⟨x, hv⟩) i)
      = fun i => w i * v i * b.repr x i := by
    funext i; rw [repr_diagVal]; ring
  rw [mem_diagDomain_iff, mem_diagDomain_iff, h]

/-- **Diagonal operators compose by multiplying eigenvalues**: `T_w (T_v x) = T_{wv} x`. -/
theorem diagVal_diagVal {x : H} (hv : x ∈ diagDomain b v)
    (hw : diagVal b v ⟨x, hv⟩ ∈ diagDomain b w) :
    diagVal b w ⟨diagVal b v ⟨x, hv⟩, hw⟩
      = diagVal b (fun i => w i * v i) ⟨x, (diagVal_mem_diagDomain_iff b v w hv).1 hw⟩ :=
  eq_of_repr_eq b fun i => by simp only [repr_diagVal]; ring

end Compose

section Bounded

variable (b : HilbertBasis ι ℂ H) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)

include hw

/-- If all eigenvalues are bounded by `1`, the diagonal operator is everywhere defined. -/
theorem mem_diagDomain_of_norm_le_one (x : H) : x ∈ diagDomain b w :=
  Memℓp.mono' (b.repr x).2 fun i => by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) (norm_nonneg (b.repr x i))

/-- The **bounded** diagonal operator, defined when all eigenvalues are bounded by `1`.  This is
the form in which inverses of unbounded diagonal operators appear. -/
noncomputable def diagCLM : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => diagVal b w ⟨x, mem_diagDomain_of_norm_le_one b w hw x⟩
      map_add' := fun x y => eq_of_repr_eq b fun i => by simp [mul_add]
      map_smul' := fun c x => eq_of_repr_eq b fun i => by
        simp only [repr_diagVal, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
    1 fun x => by
      have h : ‖diagVal b w ⟨x, mem_diagDomain_of_norm_le_one b w hw x⟩‖ ≤ ‖x‖ := by
        simpa using lp.norm_mono (p := 2) (by norm_num)
          (x := b.repr (diagVal b w ⟨x, mem_diagDomain_of_norm_le_one b w hw x⟩))
          (y := b.repr x) fun i => by
            rw [repr_diagVal, norm_mul]
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hw i) (norm_nonneg (b.repr x i))
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using h

@[simp] lemma repr_diagCLM (x : H) (i : ι) : b.repr (diagCLM b w hw x) i = w i * b.repr x i :=
  repr_diagVal b w _ i

/-- **The formal adjoint of a bounded diagonal operator** is the diagonal operator with the
conjugate coefficients. -/
theorem inner_diagCLM_left [CompleteSpace H] (hw' : ∀ i, ‖(starRingEnd ℂ) (w i)‖ ≤ 1)
    (x y : H) :
    inner ℂ (diagCLM b w hw x) y = inner ℂ x (diagCLM b ((starRingEnd ℂ) ∘ w) hw' y) := by
  have h1 := HilbertBasis.hasSum_inner_repr b (diagCLM b w hw x) y
  have h2 := HilbertBasis.hasSum_inner_repr b x (diagCLM b ((starRingEnd ℂ) ∘ w) hw' y)
  refine h1.unique ?_
  have heq : (fun i => (starRingEnd ℂ) (b.repr x i)
        * b.repr (diagCLM b ((starRingEnd ℂ) ∘ w) hw' y) i)
      = fun i => (starRingEnd ℂ) (b.repr (diagCLM b w hw x) i) * b.repr y i := by
    funext i
    rw [repr_diagCLM, repr_diagCLM, map_mul]
    simp only [Function.comp_apply]
    ring
  rw [heq] at h2
  exact h2

/-- A bounded diagonal operator acts on a basis vector by its eigenvalue. -/
lemma diagCLM_basis (i : ι) : diagCLM b w hw (b i) = w i • b i :=
  eq_of_repr_eq b fun j => by
    rw [repr_diagCLM, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j i with rfl | hj
    · rfl
    · rw [repr_basis_eq_zero b hj, mul_zero, mul_zero]

/-- A bounded diagonal operator whose eigenvalues are bounded by `C` has norm at most `C`. -/
theorem norm_diagCLM_le_of_bound {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖w i‖ ≤ C) :
    ‖diagCLM b w hw‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u => ?_
  have hmono := lp.norm_mono (p := 2) (by norm_num)
    (x := b.repr (diagCLM b w hw u)) (y := (C : ℂ) • b.repr u) fun i => by
      rw [repr_diagCLM, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
      exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)
  rw [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0] at hmono
  exact hmono

/-- A bounded diagonal operator is a contraction. -/
theorem norm_diagCLM_le : ‖diagCLM b w hw‖ ≤ 1 :=
  norm_diagCLM_le_of_bound b w hw zero_le_one hw

variable (v : ι → ℂ)

/-- If `v · w = 1` then the bounded operator `T_w` maps `H` into the domain of the unbounded
`T_v`. -/
theorem diagCLM_mem_diagDomain (hvw : ∀ i, v i * w i = 1) (x : H) :
    diagCLM b w hw x ∈ diagDomain b v :=
  Memℓp.mono' (b.repr x).2 fun i => by
    rw [repr_diagCLM, ← mul_assoc, hvw i, one_mul]

/-- `T_v (T_w x) = x` when `v · w = 1`: the bounded diagonal operator is a right inverse of the
unbounded one.  In particular `T_v` is surjective. -/
theorem diagVal_diagCLM (hvw : ∀ i, v i * w i = 1) (x : H) :
    diagVal b v ⟨diagCLM b w hw x, diagCLM_mem_diagDomain b w hw v hvw x⟩ = x :=
  eq_of_repr_eq b fun i => by rw [repr_diagVal, repr_diagCLM, ← mul_assoc, hvw i, one_mul]

/-- `T_w (T_v x) = x` for `x ∈ D(T_v)`: the bounded diagonal operator is a left inverse of the
unbounded one.  In particular `T_v` is injective. -/
theorem diagCLM_diagVal (hvw : ∀ i, w i * v i = 1) (x : diagDomain b v) :
    diagCLM b w hw (diagVal b v x) = (x : H) :=
  eq_of_repr_eq b fun i => by rw [repr_diagCLM, repr_diagVal, ← mul_assoc, hvw i, one_mul]

end Bounded

section Star

variable [CompleteSpace H] (b : HilbertBasis ι ℂ H) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)

/-- **A bounded diagonal operator with real eigenvalues is self-adjoint.**  This is the bounded
counterpart of `DiagonalOperator.diagOp_isFormalAdjoint`, whose proof it copies. -/
theorem star_diagCLM (hreal : ∀ i, (starRingEnd ℂ) (w i) = w i) :
    star (diagCLM b w hw) = diagCLM b w hw := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  have hx : ∀ i, inner ℂ (diagCLM b w hw x) (b i) = w i * inner ℂ x (b i) := fun i => by
    rw [← inner_conj_symm (diagCLM b w hw x) (b i), ← inner_conj_symm x (b i),
      ← b.repr_apply_apply, ← b.repr_apply_apply, repr_diagCLM, map_mul, hreal i]
  have hy : ∀ i, inner ℂ (b i) (diagCLM b w hw y) = w i * inner ℂ (b i) y := fun i => by
    rw [← b.repr_apply_apply, ← b.repr_apply_apply, repr_diagCLM]
  have hfun : (fun i => inner ℂ x (b i) * inner ℂ (b i) (diagCLM b w hw y))
      = fun i => inner ℂ (diagCLM b w hw x) (b i) * inner ℂ (b i) y := by
    funext i; rw [hx i, hy i]; ring
  have h2 := b.hasSum_inner_mul_inner x (diagCLM b w hw y)
  rw [hfun] at h2
  exact (b.hasSum_inner_mul_inner (diagCLM b w hw x) y).unique h2

end Star

end DiagonalOperator
