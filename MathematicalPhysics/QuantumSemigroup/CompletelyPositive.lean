/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.Markov
import MathematicalPhysics.TraceClass.Duality

/-!
# Completely positive maps on `𝓢¹(H)`

Positivity preservation is not the physically right condition on a quantum channel: a map may
send states to states and yet fail to do so when the system is enlarged by an inert ancilla.
The condition that survives an ancilla is **complete positivity**: for every `n`, the
amplification `Φ ⊗ id_n` is again positivity preserving.

**[RRS]** below is R. Robin, P. Rouchon, L.-A. Sellem, *Convergence of bipartite open quantum
systems stabilized by reservoir engineering*,
[arXiv:2311.10037](https://arxiv.org/abs/2311.10037), whose Definition 1 states complete
positivity in the Stinespring form.

## The definition used here

The amplification is not available directly — the repository has no tensor product of Hilbert
spaces — but it does not need to be.  Testing `Φ ⊗ id_n` on the positive cone of
`𝓢¹(H ⊗ ℂⁿ)` amounts, after the usual dualisation, to the statement that `Φ` carries positive
`n × n` **operator matrices** to positive ones in the following, entirely elementary sense:

* an `n × n` matrix `V` of bounded operators is positive (`OperatorPositiveMap.IsPosMatrix`)
  when its quadratic form `∑ᵢⱼ ⟪yᵢ, Vᵢⱼ yⱼ⟫` on `Hⁿ` is `≥ 0` — no `Hⁿ` is needed, only the
  scalar expression;
* `IsCompletelyPositive Φ` then says that for every positive `V` and every `x : Fin n → H`,

  `0 ≤ ∑ᵢⱼ tr ((Φ |xⱼ⟩⟨xᵢ|) Vᵢⱼ)`.

Since `tr ((Φ |xⱼ⟩⟨xᵢ|) V) = ⟪xᵢ, Φ⋆(V) xⱼ⟫` (`TraceClassOp.inner_dualMap_eq_trace`), this is
exactly the `n`-positivity of the Heisenberg-picture map `Φ⋆` on `ℬ(H)`, for every `n` — the
textbook definition — written in the Schrödinger picture and **without** a choice of Hilbert
basis.  The `n = 2` case is `OperatorPositiveMap.IsTwoPositive (dualMapL b Φ)`, which
`QuantumSemigroup/PositiveNorm.lean` already uses for the sharp trace-norm bound.

## Two remarks on the shape of the definition

* The order used throughout is the one of `ComplexOrder`: `(0 : ℂ) ≤ z` means `0 ≤ re z`
  **and** `im z = 0`.  Requiring only `0 ≤ re z` would not define complete positivity, and
  not even positivity: the map `ρ ↦ i ρ` satisfies the real-part inequality for every `n`
  (all its forms are `i ‖∑ⱼ Aⱼ xⱼ‖²`, of vanishing real part) and is not positive.
* Testing against the special positive matrices `Vᵢⱼ = Aᵢ⋆ Aⱼ` — the form in which complete
  positivity is usually *stated* (Stinespring; [RRS] Definition 1) — gives an a priori weaker
  condition; `IsCompletelyPositive.inner_dualMap_nonneg` derives it.  The converse is the
  content of the factorisation `V = N⋆N` of a positive operator matrix, which would need the
  C\*-algebra `ℬ(Hⁿ)` and a square root in it; it is not formalised here, and nothing below
  needs it.  Composition of two completely positive maps is the one closure property that
  really uses the general positive matrix, which is why the general form is the definition.

## Main definitions

* `OperatorPositiveMap.IsPosMatrix` — positivity of an `n × n` operator matrix.
* `IsCompletelyPositive Φ` — for `Φ : 𝓢¹(H) →L[ℂ] 𝓢¹(H)`.

## Main results

* `isCompletelyPositive_one`, and the sanity check
  `TraceClassOp.sum_trace_mkRankOne_star_mul`: for `Φ = id` the Stinespring form of the
  definition is `‖∑ⱼ Aⱼ xⱼ‖² ≥ 0`.
* `IsCompletelyPositive.isPositivityPreserving` — complete positivity implies positivity
  preservation (through the dual map: `Φ⋆` is positive, and `tr (T Φ⋆ V) ≥ 0`).
* Closure properties: `comp`, `mul`, `add`, `sum`, `real_smul`, `smul_ofReal`, `pow`,
  `of_tendsto` (**strong** limits) and `exp_smul` (`t ≥ 0`).
* `TraceClassOp.isCompletelyPositive_sandwich_star` — a Kraus map `ρ ↦ A ρ A⋆` is completely
  positive.
* `IsCompletelyPositive.inner_dualMap_nonneg` — the Heisenberg form
  `0 ≤ ∑ᵢⱼ ⟪xᵢ, Φ⋆(Aᵢ⋆Aⱼ) xⱼ⟫` of [RRS] Definition 1.
* `IsCompletelyPositive.isTwoPositive_dualMapL` — `Φ⋆` is 2-positive, so the results of
  `QuantumSemigroup/PositiveNorm.lean` apply to a completely positive map.
* `QuantumMarkovSemigroup.isCompletelyPositive_of_tendsto` — a quantum Markov semigroup whose
  operators are strong limits of completely positive maps is completely positive.  This is the
  shape in which every construction in this repository produces its semigroup.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexOrder
open Filter Topology NormedSpace TraceClassOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### Positive operator matrices -/

namespace OperatorPositiveMap

/-- **An `n × n` matrix of bounded operators is positive** when its quadratic form on `Hⁿ`,
`∑ᵢⱼ ⟪yᵢ, Vᵢⱼ yⱼ⟫`, is a nonnegative real for every `y : Fin n → H`.

This is the positivity of the operator `V` on the direct sum `Hⁿ`, written without
constructing `Hⁿ`.  For `n = 2` and `V = [[X, Y], [Y⋆, Z]]` it is `IsPosForm X Y Z`
(`OperatorPositiveMap.isPosMatrix_matrix_two`, `OperatorPositiveMap.isPosForm_of_isPosMatrix`). -/
def IsPosMatrix {n : ℕ} (V : Fin n → Fin n → (H →L[ℂ] H)) : Prop :=
  ∀ y : Fin n → H, (0 : ℂ) ≤ ∑ i, ∑ j, (inner ℂ (y i) (V i j (y j)) : ℂ)

/-- **The Gram matrix `Vᵢⱼ = Aᵢ⋆ Aⱼ` is positive**: its form at `y` is `‖∑ⱼ Aⱼ yⱼ‖²`.  These
are the matrices that appear in Stinespring's form of complete positivity. -/
theorem isPosMatrix_star_mul {n : ℕ} (A : Fin n → (H →L[ℂ] H)) :
    IsPosMatrix fun i j => star (A i) * A j := by
  intro y
  have hterm : ∀ i j, (inner ℂ (y i) ((star (A i) * A j) (y j)) : ℂ)
      = inner ℂ (A i (y i)) (A j (y j)) := by
    intro i j
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  simp only [hterm]
  rw [show (∑ i, ∑ j, (inner ℂ (A i (y i)) (A j (y j)) : ℂ))
      = inner ℂ (∑ i, A i (y i)) (∑ j, A j (y j)) by
    rw [sum_inner]
    simp only [inner_sum]]
  have hnorm : (inner ℂ (∑ i, A i (y i)) (∑ j, A j (y j)) : ℂ)
      = ((‖∑ i, A i (y i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_num
  rw [hnorm]
  exact RCLike.ofReal_nonneg.2 (sq_nonneg _)

omit [CompleteSpace H] in
/-- **A positive operator, as a `1 × 1` matrix.** -/
theorem isPosMatrix_const {V : H →L[ℂ] H} (hV : 0 ≤ V) :
    IsPosMatrix fun _ _ : Fin 1 => V := by
  intro y
  simpa using ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hV).inner_nonneg_right (y 0)

/-! ### `2 × 2` matrices, and `IsPosForm` -/

/-- **`IsPosForm X Y Z` is the positivity of the `2 × 2` matrix `[[X, Y], [Y⋆, Z]]`.** -/
theorem isPosMatrix_matrix_two {X Y Z : H →L[ℂ] H} (h : IsPosForm X Y Z) :
    IsPosMatrix ![![X, Y], ![star Y, Z]] := by
  intro y
  have hstar : (inner ℂ (y 1) ((star Y) (y 0)) : ℂ) = inner ℂ (Y (y 1)) (y 0) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h2 := h (y 0) (y 1)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hstar]
  convert h2 using 1
  ring

/-- **The off-diagonal entries of a positive `2 × 2` operator matrix are adjoint to each
other**: `V₁₀ = V₀₁⋆`.

Testing the form at `(u, v)` and at `(u, i v)` gives `im (a + b) = 0` and `re (a - b) = 0`
for `a = ⟪u, V₀₁ v⟫` and `b = ⟪v, V₁₀ u⟫`, whence `b = conj a`.  This is the reason no
adjointness has to be *assumed* of the off-diagonal entries in `IsPosForm`. -/
theorem IsPosMatrix.star_offdiag {V : Fin 2 → Fin 2 → (H →L[ℂ] H)} (hV : IsPosMatrix V) :
    V 1 0 = star (V 0 1) := by
  refine ContinuousLinearMap.ext fun u => ?_
  refine ext_inner_left ℂ fun v => ?_
  set A : ℂ := inner ℂ u (V 0 0 u) with hA
  set B : ℂ := inner ℂ v (V 1 1 v) with hB
  set a : ℂ := inner ℂ u (V 0 1 v) with ha
  set b : ℂ := inner ℂ v (V 1 0 u) with hb
  have hsum : ∀ y : Fin 2 → H, (∑ i, ∑ j, (inner ℂ (y i) (V i j (y j)) : ℂ))
      = inner ℂ (y 0) (V 0 0 (y 0)) + inner ℂ (y 0) (V 0 1 (y 1))
        + (inner ℂ (y 1) (V 1 0 (y 0)) + inner ℂ (y 1) (V 1 1 (y 1))) := by
    intro y
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  -- the four test vectors
  have h1 := hV ![u, v]
  have h3 := hV ![u, 0]
  have h4 := hV ![0, v]
  have h2 := hV ![u, (Complex.I : ℂ) • v]
  rw [hsum] at h1 h2 h3 h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
    inner_zero_left, inner_zero_right, add_zero, zero_add] at h1 h2 h3 h4
  rw [← hA, ← hB, ← ha, ← hb] at h1
  rw [← hA] at h3
  rw [← hB] at h4
  -- the form at `(u, i v)`
  have he2 : (inner ℂ u (V 0 0 u) : ℂ) + inner ℂ u (V 0 1 ((Complex.I : ℂ) • v))
      + (inner ℂ ((Complex.I : ℂ) • v) (V 1 0 u)
        + inner ℂ ((Complex.I : ℂ) • v) (V 1 1 ((Complex.I : ℂ) • v)))
      = A + Complex.I * a + (-Complex.I * b + B) := by
    rw [map_smul, inner_smul_right, inner_smul_left, map_smul, inner_smul_right,
      inner_smul_left, ← hA, ← hB, ← ha, ← hb]
    simp only [Complex.conj_I]
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [show Complex.I * (-Complex.I * B) = (Complex.I * (-Complex.I)) * B by ring, hI, one_mul]
  rw [he2] at h2
  -- the four scalar conditions
  have e1 : (A + a + (b + B)).im = 0 := (RCLike.nonneg_iff.1 h1).2
  have e2 : (A + Complex.I * a + (-Complex.I * b + B)).im = 0 := (RCLike.nonneg_iff.1 h2).2
  have e3 : A.im = 0 := (RCLike.nonneg_iff.1 h3).2
  have e4 : B.im = 0 := (RCLike.nonneg_iff.1 h4).2
  have him : a.im + b.im = 0 := by
    simp only [Complex.add_im] at e1
    linarith
  have hre : a.re - b.re = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im] at e2
    linarith
  -- conclude `b = conj a`
  have hba : b = (starRingEnd ℂ) a := by
    refine Complex.ext ?_ ?_
    · rw [Complex.conj_re]
      linarith
    · rw [Complex.conj_im]
      linarith
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hba, ha]
  exact inner_conj_symm _ _

end OperatorPositiveMap

/-! ### The trace against a matrix unit

`TraceClassOp.trace_mkRankOne_mul` (`TraceClass/Duality.lean`) is `tr (|x⟩⟨y| V) = ⟪y, V x⟫`;
it is what fixes the convention of the definition below. -/

namespace TraceClassOp

/-- **The sanity check for the convention.**  With `mkRankOne y x = |x⟩⟨y|`, the Stinespring
form of complete positivity reads, for the identity map,

`∑ᵢⱼ tr (|xⱼ⟩⟨xᵢ| Aᵢ⋆Aⱼ) = ‖∑ᵢ Aᵢ xᵢ‖²`,

which is the expression it has to be. -/
theorem sum_trace_mkRankOne_star_mul {n : ℕ} (x : Fin n → H) (A : Fin n → (H →L[ℂ] H)) :
    ∑ i, ∑ j, trace ((mkRankOne (x i) (x j)).toCLM * (star (A i) * A j))
      = ((‖∑ i, A i (x i)‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i j, trace ((mkRankOne (x i) (x j)).toCLM * (star (A i) * A j))
      = inner ℂ (A i (x i)) (A j (x j)) := by
    intro i j
    rw [trace_mkRankOne_mul, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [hterm]
  rw [show (∑ i, ∑ j, (inner ℂ (A i (x i)) (A j (x j)) : ℂ))
      = inner ℂ (∑ i, A i (x i)) (∑ j, A j (x j)) by
    rw [sum_inner]
    simp only [inner_sum]]
  rw [inner_self_eq_norm_sq_to_K]
  norm_num

end TraceClassOp

/-! ### Complete positivity -/

open OperatorPositiveMap in
/-- **`Φ` is completely positive**: it carries positive `n × n` operator matrices to positive
ones, for every `n`.

Spelled out: for every positive operator matrix `V` and every `x : Fin n → H`,
`0 ≤ ∑ᵢⱼ tr ((Φ |xⱼ⟩⟨xᵢ|) Vᵢⱼ)`.  By `TraceClassOp.inner_dualMap_eq_trace` the left-hand side
is `∑ᵢⱼ ⟪xᵢ, Φ⋆(Vᵢⱼ) xⱼ⟫`, the quadratic form of the image matrix, so the condition is the
`n`-positivity of the Heisenberg map `Φ⋆`, for all `n`.  The definition mentions no Hilbert
basis and no tensor product. -/
def IsCompletelyPositive (Φ : TraceClassOp H →L[ℂ] TraceClassOp H) : Prop :=
  ∀ (n : ℕ) (V : Fin n → Fin n → (H →L[ℂ] H)), IsPosMatrix V → ∀ x : Fin n → H,
    (0 : ℂ) ≤ ∑ i, ∑ j, trace ((Φ (TraceClassOp.mkRankOne (x i) (x j))).toCLM * V i j)

namespace IsCompletelyPositive

open OperatorPositiveMap

variable {Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- **The identity is completely positive** — the condition at `Φ = 1` is literally the
positivity of the tested matrix, by `TraceClassOp.trace_mkRankOne_mul`. -/
theorem _root_.isCompletelyPositive_one :
    IsCompletelyPositive (1 : TraceClassOp H →L[ℂ] TraceClassOp H) := by
  intro n V hV x
  simp only [one_apply_eq_self, trace_mkRankOne_mul]
  exact hV x

theorem _root_.isCompletelyPositive_id :
    IsCompletelyPositive (ContinuousLinearMap.id ℂ (TraceClassOp H)) := isCompletelyPositive_one

theorem zero : IsCompletelyPositive (0 : TraceClassOp H →L[ℂ] TraceClassOp H) := by
  intro n V _ x
  simp

/-! ### Complete positivity implies positivity -/

/-- **The dual map of a completely positive map is positive.**  Only the `1 × 1` case of the
definition is used. -/
theorem nonneg_dualMap (hΦ : IsCompletelyPositive Φ) (b : HilbertBasis ι ℂ H)
    {V : H →L[ℂ] H} (hV : 0 ≤ V) : 0 ≤ dualMap Φ V := by
  refine nonneg_of_forall_inner_nonneg fun u => ?_
  rw [inner_dualMap_eq_trace b]
  simpa using hΦ 1 (fun _ _ => V) (isPosMatrix_const hV) (fun _ => u)

/-- **A completely positive map preserves positivity.**

`⟪u, (Φ T) u⟫ = tr ((Φ T) |u⟩⟨u|) = tr (T Φ⋆(|u⟩⟨u|))`, and `Φ⋆(|u⟩⟨u|) ≥ 0` by
`nonneg_dualMap`, so the trace is `≥ 0` by `TraceClassOp.trace_mul_nonneg`.  A Hilbert basis
is needed for the dual map; one is produced internally, so the statement is basis-free. -/
theorem isPositivityPreserving (hΦ : IsCompletelyPositive Φ) : IsPositivityPreserving Φ := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  intro T hT
  refine nonneg_of_forall_inner_nonneg fun u => ?_
  have h1 : (inner ℂ u ((Φ T).toCLM u) : ℂ) = trace ((Φ T).toCLM * rankOne u u) := by
    rw [← trace_mul_rankOne (Φ T) u]
  rw [h1, ← trace_dualMap b Φ (rankOne u u) T]
  exact trace_mul_nonneg hT (hΦ.nonneg_dualMap b (rankOne_self_nonneg u))

/-! ### Closure properties -/

/-- **Composition.**  `(Φ ∘ Ψ)⋆ = Ψ⋆ ∘ Φ⋆`: the matrix `Φ⋆(V)` is again positive by complete
positivity of `Φ`, and testing `Ψ` against it is complete positivity of `Ψ`.  This is the step
that needs the definition to quantify over *all* positive operator matrices, not only the
Gram matrices `Aᵢ⋆Aⱼ`. -/
theorem comp (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ ∘L Ψ) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  intro n V hV x
  have hW : IsPosMatrix fun i j => dualMap Φ (V i j) := by
    intro y
    have h := hΦ n V hV y
    simpa only [inner_dualMap_eq_trace b] using h
  have h := hΨ n (fun i j => dualMap Φ (V i j)) hW x
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, trace_dualMap b] using h

theorem mul (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ * Ψ) := hΦ.comp hΨ

/-- **Sums.** -/
theorem add (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  intro n V hV x
  have hterm : ∀ i j, trace (((Φ + Ψ) (mkRankOne (x i) (x j))).toCLM * V i j)
      = trace ((Φ (mkRankOne (x i) (x j))).toCLM * V i j)
        + trace ((Ψ (mkRankOne (x i) (x j))).toCLM * V i j) := by
    intro i j
    rw [add_apply, toCLM_add, add_mul]
    exact trace_add ((Φ _).isTraceClass.mul_right _) ((Ψ _).isTraceClass.mul_right _)
  simp only [hterm, Finset.sum_add_distrib]
  exact add_nonneg (hΦ n V hV x) (hΨ n V hV x)

/-- **Finite sums.** -/
theorem sum {κ : Type*} (s : Finset κ) {Φ : κ → TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΦ : ∀ i ∈ s, IsCompletelyPositive (Φ i)) : IsCompletelyPositive (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hΦ a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

/-- **A nonnegative real multiple.** -/
theorem real_smul (hΦ : IsCompletelyPositive Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsCompletelyPositive (r • Φ) := by
  intro n V hV x
  have hterm : ∀ i j, trace (((r • Φ) (mkRankOne (x i) (x j))).toCLM * V i j)
      = (r : ℂ) * trace ((Φ (mkRankOne (x i) (x j))).toCLM * V i j) := by
    intro i j
    rw [smul_apply, toCLM_real_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_mul_assoc, trace_smul]
    rfl
  simp only [hterm, ← Finset.mul_sum]
  exact mul_nonneg (RCLike.ofReal_nonneg.2 hr) (hΦ n V hV x)

/-- **A nonnegative real scalar, acting through `ℂ`.** -/
theorem smul_ofReal (hΦ : IsCompletelyPositive Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsCompletelyPositive (((r : ℂ)) • Φ) := by
  have h : ((r : ℂ)) • Φ = r • Φ := (RCLike.real_smul_eq_coe_smul (K := ℂ) r Φ).symm
  rw [h]
  exact hΦ.real_smul hr

/-- **Powers.** -/
theorem pow (hΦ : IsCompletelyPositive Φ) (n : ℕ) : IsCompletelyPositive (Φ ^ n) := by
  induction n with
  | zero => simpa using isCompletelyPositive_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hΦ

/-- **Complete positivity survives strong limits.**

Each form `∑ᵢⱼ tr ((Φ |xⱼ⟩⟨xᵢ|) Vᵢⱼ)` is a *finite* sum of values of the continuous
functionals `TraceClassOp.pairing (Vᵢⱼ)` at the points `Φ |xⱼ⟩⟨xᵢ|`, so it is continuous in
`Φ` for the strong topology; and `{z : ℂ | 0 ≤ z}` is closed. -/
theorem of_tendsto {l : Filter ι} [l.NeBot] {Φ : ι → TraceClassOp H →L[ℂ] TraceClassOp H}
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hconv : ∀ T, Tendsto (fun m => Φ m T) l (𝓝 (Ψ T)))
    (hcp : ∀ᶠ m in l, IsCompletelyPositive (Φ m)) : IsCompletelyPositive Ψ := by
  intro n V hV x
  have hterm : ∀ i j, Tendsto
      (fun m => trace ((Φ m (mkRankOne (x i) (x j))).toCLM * V i j)) l
      (𝓝 (trace ((Ψ (mkRankOne (x i) (x j))).toCLM * V i j))) := by
    intro i j
    have h := ((pairing (V i j)).continuous.tendsto _).comp (hconv (mkRankOne (x i) (x j)))
    simpa only [Function.comp_def, pairing_apply] using h
  have hsum : Tendsto
      (fun m => ∑ i, ∑ j, trace ((Φ m (mkRankOne (x i) (x j))).toCLM * V i j)) l
      (𝓝 (∑ i, ∑ j, trace ((Ψ (mkRankOne (x i) (x j))).toCLM * V i j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm i j
  refine ge_of_tendsto hsum ?_
  filter_upwards [hcp] with m hm using hm n V hV x

/-- **`exp (t Φ)` is completely positive for `t ≥ 0`** when `Φ` is: every partial sum of the
exponential series is a nonnegative combination of powers of `Φ`, and the series converges in
the operator norm, hence strongly. -/
theorem exp_smul (hΦ : IsCompletelyPositive Φ) {t : ℝ} (ht : 0 ≤ t) :
    IsCompletelyPositive (NormedSpace.exp (t • Φ)) := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n)
      (NormedSpace.exp (t • Φ)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • Φ)
  refine IsCompletelyPositive.of_tendsto (l := Filter.atTop)
    (Φ := fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n) ?_ ?_
  · intro T
    exact ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto _).comp
      hsum.tendsto_sum_nat
  · filter_upwards with N
    refine IsCompletelyPositive.sum _ fun n _ => ?_
    have hterm : ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n
        = (((n.factorial : ℂ))⁻¹ * (t : ℂ) ^ n) • Φ ^ n := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t Φ, smul_pow, smul_smul]
      rfl
    have hscal : ((n.factorial : ℂ))⁻¹ * (t : ℂ) ^ n
        = (((((n.factorial : ℝ))⁻¹ * t ^ n : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hterm, hscal]
    exact (hΦ.pow n).smul_ofReal (by positivity)

end IsCompletelyPositive

/-! ### The Kraus map `ρ ↦ A ρ A⋆` -/

namespace TraceClassOp

open OperatorPositiveMap in
/-- **A Kraus map is completely positive.**  `A |xⱼ⟩⟨xᵢ| A⋆ = |A xⱼ⟩⟨A xᵢ|`
(`TraceClassOp.sandwich_mkRankOne`), so the form of `sandwich A A⋆` at `(V, x)` is the form of
`V` at `A x`.  Nothing is assumed on `A`. -/
theorem isCompletelyPositive_sandwich_star (A : H →L[ℂ] H) :
    IsCompletelyPositive (sandwich A (star A)) := by
  intro n V hV x
  have hterm : ∀ i j, trace ((sandwich A (star A) (mkRankOne (x i) (x j))).toCLM * V i j)
      = inner ℂ (A (x i)) (V i j (A (x j))) := by
    intro i j
    rw [sandwich_mkRankOne, star_star, trace_mkRankOne_mul]
  simp only [hterm]
  exact hV fun i => A (x i)

end TraceClassOp

/-! ### The Heisenberg picture -/

namespace IsCompletelyPositive

open OperatorPositiveMap

variable {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- **The Heisenberg form of complete positivity**, i.e. Stinespring's condition, which is
Definition 1 of [RRS]: for all `x : Fin n → H` and `A : Fin n → ℬ(H)`,

`0 ≤ ∑ᵢⱼ ⟪xᵢ, Φ⋆(Aᵢ⋆Aⱼ) xⱼ⟫`.

It is the special case of the definition at the Gram matrix `Vᵢⱼ = Aᵢ⋆Aⱼ`
(`OperatorPositiveMap.isPosMatrix_star_mul`).  The converse implication — that testing against
Gram matrices alone suffices — is the factorisation of a positive operator matrix and is not
formalised. -/
theorem inner_dualMap_nonneg (hΦ : IsCompletelyPositive Φ) (b : HilbertBasis ι ℂ H) {n : ℕ}
    (x : Fin n → H) (A : Fin n → (H →L[ℂ] H)) :
    (0 : ℂ) ≤ ∑ i, ∑ j, (inner ℂ (x i) (dualMap Φ (star (A i) * A j) (x j)) : ℂ) := by
  have h := hΦ n (fun i j => star (A i) * A j) (isPosMatrix_star_mul A) x
  simpa only [inner_dualMap_eq_trace b] using h

/-- **The dual of a completely positive map is 2-positive.**

`IsPosForm X Y Z` is the positivity of the matrix `[[X, Y], [Y⋆, Z]]`
(`OperatorPositiveMap.isPosMatrix_matrix_two`); complete positivity makes its image under `Φ⋆`
positive, and the off-diagonal entries of a positive `2 × 2` matrix are adjoint to each other
(`OperatorPositiveMap.IsPosMatrix.star_offdiag`), so `Φ⋆(Y⋆) = (Φ⋆ Y)⋆` and the image is again
of the shape `IsPosForm` asks for.

Every result of `QuantumSemigroup/PositiveNorm.lean` — Kadison–Schwarz, `‖Φ⋆‖ = ‖Φ⋆ 1‖`, and
through it the sharp trace-norm bound `TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL` —
therefore applies to a completely positive map. -/
theorem isTwoPositive_dualMapL (hΦ : IsCompletelyPositive Φ) (b : HilbertBasis ι ℂ H) :
    IsTwoPositive (dualMapL b Φ) := by
  intro X Y Z hXYZ u v
  set V : Fin 2 → Fin 2 → (H →L[ℂ] H) := ![![X, Y], ![star Y, Z]] with hVdef
  have hV : IsPosMatrix V := isPosMatrix_matrix_two hXYZ
  have hW : IsPosMatrix fun i j => dualMap Φ (V i j) := by
    intro y
    simpa only [inner_dualMap_eq_trace b] using hΦ 2 V hV y
  have hoff : dualMap Φ (V 1 0) = star (dualMap Φ (V 0 1)) := hW.star_offdiag
  have h := hW ![u, v]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [hoff] at h
  have hstar : (inner ℂ v ((star (dualMap Φ (V 0 1))) u) : ℂ)
      = inner ℂ (dualMap Φ (V 0 1) v) u := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hstar] at h
  simp only [hVdef, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  simp only [dualMapL_apply]
  convert h using 1
  ring

end IsCompletelyPositive

/-! ### Quantum Markov semigroups -/

namespace QuantumMarkovSemigroup

/-- **A quantum Markov semigroup that is a strong limit of completely positive maps is
completely positive.**

Every construction of a quantum Markov semigroup in this repository — Trotter products, Fock
truncation and Trotter–Kato — produces `P t` as such a limit, and this is the form in which
complete positivity is transported to it. -/
theorem isCompletelyPositive_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    (P : QuantumMarkovSemigroup H) {t : ℝ}
    {Φ : α → TraceClassOp H →L[ℂ] TraceClassOp H}
    (hconv : ∀ T, Tendsto (fun m => Φ m T) l (𝓝 (P t T)))
    (hcp : ∀ᶠ m in l, IsCompletelyPositive (Φ m)) : IsCompletelyPositive (P t) :=
  IsCompletelyPositive.of_tendsto hconv hcp

end QuantumMarkovSemigroup
