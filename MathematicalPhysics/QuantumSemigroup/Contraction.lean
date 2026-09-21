/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Jordan
import MathematicalPhysics.TraceClass.Duality
import MathematicalPhysics.QuantumSemigroup.Basic

/-!
# A positive trace-preserving map contracts the trace norm

`QuantumSemigroup/Basic.lean` proves that a positivity- and trace-preserving `Φ` on `𝓢¹(H)` is
*norm-preserving on positive elements* (`IsPositivityPreserving.norm_apply_of_nonneg`).  With the
Jordan decomposition of `TraceClass/Jordan.lean` that upgrades to a genuine norm bound off the
cone:

* on **self-adjoint** elements, with constant `1`
  (`IsPositivityPreserving.norm_apply_le_of_isSelfAdjoint`);
* on **all** of `𝓢¹(H)`, with constant `2`
  (`IsPositivityPreserving.norm_apply_le_two_mul`).

The self-adjoint bound is the Jordan decomposition read off in one line: `T = T₊ - T₋` with
`T₊, T₋ ≥ 0`, so

`‖Φ T‖₁ ≤ ‖Φ T₊‖₁ + ‖Φ T₋‖₁ = tr Φ T₊ + tr Φ T₋ = tr T₊ + tr T₋ = ‖T‖₁`,

the two middle equalities being exactly positivity preservation (which makes `‖·‖₁` and `tr`
agree on the images) and trace preservation.  The general bound then comes from the Cartesian
decomposition `T = A + i B` and `‖A‖₁, ‖B‖₁ ≤ ‖T‖₁`.

## The sharp statement and the proof implemented here

**The sharp constant is `1` for every positive trace-preserving map.** This follows
from duality and the positive-map norm theorem (a consequence of Russo–Dye). That general
proof is not formalised here. The implemented sufficient condition is 2-positivity of
the dual map: `TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL` says that if the
Heisenberg-picture map `Ψ⋆` of `Ψ : 𝓢¹(H) →L 𝓢¹(H)` is 2-positive
(`OperatorPositiveMap.IsTwoPositive`) and `‖Ψ T‖₁ ≤ c ‖T‖₁` holds on the **positive cone**,
then `‖Ψ‖ ≤ c` on all of the complex `𝓢¹(H)` — *same constant, no factor `2`*.  It needs no
positivity hypothesis on `Ψ` itself: `TraceClassOp.nonneg_apply_of_dualMap_nonneg` derives it.
The proof is the duality `(𝓢¹(H))⋆ = ℬ(H)` of `TraceClass/Duality.lean`:

`‖Ψ‖ = ‖Ψ⋆‖`  (`TraceClassOp.norm_le_norm_dualMapL`)
  — `Ψ⋆` positive (`TraceClassOp.dualMap_nonneg`)
  — `Ψ⋆ 1 ≤ c` (`TraceClassOp.dualMap_one_le`, from the cone bound)
  — `‖Ψ⋆‖ ≤ ‖Ψ⋆ 1‖` (`OperatorPositiveMap.IsTwoPositive.opNorm_le`, Kadison–Schwarz).

2-positivity of `Ψ⋆` is not a formality, but it is automatic for anything of Kraus form
`x ↦ ∑ A x A⋆` and for the weak integrals of such that resolvents of implemented semigroups
are (`Bosonic/GKSL/SharpResolvent.lean`), and `TraceClass/Duality.lean` shows it is preserved by
composition, sums, nonnegative scalars, iterates and norm-convergent series — so it survives a
Neumann perturbation series.

**`IsPositivityPreserving.norm_apply_le_two_mul` is the fallback** for a map that is merely
positivity and trace preserving, with no information about its dual.  There the factor `2`
*is* a genuine limitation of the argument and should not be re-attacked from this angle: the
step that fails is the passage from the self-adjoint case to the general case, since
`‖A + i B‖₁` is not controlled by `‖A‖₁` and `‖B‖₁` any better than by their sum, and no
self-adjoint element realises the norm of a general `T`.  Removing the `2` *without* a
hypothesis on the dual is exactly the Russo–Dye corollary, which Mathlib does not have (see
`QuantumSemigroup/PositiveNorm.lean`).

## Main results

* `IsPositivityPreserving.norm_apply_le_of_isSelfAdjoint` — `‖Φ T‖₁ ≤ ‖T‖₁` on self-adjoint
  elements.
* `IsPositivityPreserving.norm_apply_le_two_mul` — `‖Φ T‖₁ ≤ 2 ‖T‖₁` in general.
* `IsPositivityPreserving.opNorm_le_two` — `‖Φ‖ ≤ 2` as an operator on `𝓢¹(H)`.
* `TraceClassOp.nonneg_apply_of_dualMap_nonneg` — a positive dual map forces `Ψ` positive.
* `TraceClassOp.norm_dualMap_one_le` — the cone bound bounds `‖Ψ⋆ 1‖`.
* `TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL` — **the sharp bound**, `‖Ψ‖ ≤ c`.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

namespace IsPositivityPreserving

variable {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- **A positivity- and trace-preserving map contracts the trace norm of a self-adjoint
element.**

`T = T₊ - T₋` with both parts positive, and on positive elements `Φ` preserves the norm
(`norm_apply_of_nonneg`); so the triangle inequality gives
`‖Φ T‖₁ ≤ ‖T₊‖₁ + ‖T₋‖₁`, which is `‖T‖₁` exactly — no loss — by
`TraceClassOp.norm_eq_norm_posPart_add_norm_negPart`. -/
theorem norm_apply_le_of_isSelfAdjoint (hpos : IsPositivityPreserving Φ)
    (htr : IsTracePreserving Φ) {T : TraceClassOp H} (hT : IsSelfAdjoint T.toCLM) :
    ‖Φ T‖ ≤ ‖T‖ := by
  have e : Φ (T.posPart - T.negPart) = Φ T.posPart - Φ T.negPart := by simp
  have hsplit : Φ T.posPart - Φ T.negPart = Φ T := by
    rw [← e, TraceClassOp.posPart_sub_negPart hT]
  calc ‖Φ T‖ = ‖Φ T.posPart - Φ T.negPart‖ := by rw [hsplit]
    _ ≤ ‖Φ T.posPart‖ + ‖Φ T.negPart‖ := norm_sub_le _ _
    _ = ‖T.posPart‖ + ‖T.negPart‖ := by
        rw [hpos.norm_apply_of_nonneg htr (TraceClassOp.nonneg_posPart T),
          hpos.norm_apply_of_nonneg htr (TraceClassOp.nonneg_negPart T)]
    _ = ‖T‖ := (TraceClassOp.norm_eq_norm_posPart_add_norm_negPart hT).symm

/-- The bookkeeping behind the bound, in the form it is actually used: for self-adjoint `T`,
the traces of the *images* of the two Jordan parts still add up to `‖T‖₁`.  Trace preservation
is used here and nothing else; positivity of `Φ` is what then turns these two traces back into
the norms `‖Φ T₊‖₁` and `‖Φ T₋‖₁`. -/
theorem trace_posPart_add_trace_negPart_apply (htr : IsTracePreserving Φ)
    {T : TraceClassOp H} (hT : IsSelfAdjoint T.toCLM) :
    trace (Φ T.posPart).toCLM + trace (Φ T.negPart).toCLM = ((‖T‖ : ℝ) : ℂ) := by
  rw [htr T.posPart, htr T.negPart]
  exact (TraceClassOp.norm_eq_trace_posPart_add_trace_negPart hT).symm

/-- **`‖Φ T‖₁ ≤ 2 ‖T‖₁` for every trace-class `T`.**

Split `T = A + i B` into self-adjoint parts (`realPart_add_I_smul_imaginaryPart`),
each of trace norm at most `‖T‖₁`, and apply the self-adjoint bound to each.  The constant `2`
is what this argument costs, not a limitation of positivity: the sharp bound is `1`.
The implemented sharp proof uses the stronger sufficient hypothesis of 2-positivity. -/
theorem norm_apply_le_two_mul (hpos : IsPositivityPreserving Φ) (htr : IsTracePreserving Φ)
    (T : TraceClassOp H) : ‖Φ T‖ ≤ 2 * ‖T‖ := by
  set A : TraceClassOp H := (realPart T : TraceClassOp H) with hA
  set B : TraceClassOp H := (imaginaryPart T : TraceClassOp H) with hB
  have e : Φ (A + Complex.I • B) = Φ A + Complex.I • Φ B := by simp
  have hdec : Φ A + Complex.I • Φ B = Φ T := by
    rw [← e, hA, hB, realPart_add_I_smul_imaginaryPart]
  calc ‖Φ T‖ = ‖Φ A + Complex.I • Φ B‖ := by rw [hdec]
    _ ≤ ‖Φ A‖ + ‖Complex.I • Φ B‖ := norm_add_le _ _
    _ = ‖Φ A‖ + ‖Φ B‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖A‖ + ‖B‖ :=
        add_le_add
          (hpos.norm_apply_le_of_isSelfAdjoint htr (TraceClassOp.isSelfAdjoint_realPart T))
          (hpos.norm_apply_le_of_isSelfAdjoint htr (TraceClassOp.isSelfAdjoint_imagPart T))
    _ ≤ ‖T‖ + ‖T‖ :=
        add_le_add (TraceClassOp.norm_realPart_le T) (TraceClassOp.norm_imagPart_le T)
    _ = 2 * ‖T‖ := by ring

/-- **`‖Φ‖ ≤ 2`**: a positivity- and trace-preserving map is uniformly bounded on `𝓢¹(H)`,
with an explicit constant independent of `H` and of `Φ`. -/
theorem opNorm_le_two (hpos : IsPositivityPreserving Φ) (htr : IsTracePreserving Φ) :
    ‖Φ‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound Φ (by norm_num) (hpos.norm_apply_le_two_mul htr)

end IsPositivityPreserving

/-! ### The sharp bound, from 2-positivity of the dual map -/

namespace TraceClassOp

variable {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- **A map whose dual is positive is itself positivity preserving.**  The converse of
`TraceClassOp.dualMap_nonneg`, and the reason the sharp bound below needs no positivity
hypothesis on `Ψ`: test on the matrix unit, `⟪u, (Ψ T) u⟫ = tr (T (Ψ⋆ |u⟩⟨u|)) ≥ 0`
because both factors are positive. -/
theorem nonneg_apply_of_dualMap_nonneg (b : HilbertBasis ι ℂ H)
    (hdual : ∀ V : H →L[ℂ] H, 0 ≤ V → 0 ≤ dualMap Ψ V)
    {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) : 0 ≤ (Ψ T).toCLM := by
  refine nonneg_of_forall_inner_nonneg fun u => ?_
  have h0 : trace ((mkRankOne u u).toCLM * (Ψ T).toCLM) = inner ℂ u ((Ψ T).toCLM u) :=
    pairing_mkRankOne (Ψ T).toCLM u u
  have h1 : inner ℂ u ((Ψ T).toCLM u) = trace ((Ψ T).toCLM * (mkRankOne u u).toCLM) := by
    rw [← h0]
    exact trace_mul_comm (mkRankOne u u).isTraceClass _
  rw [h1, ← trace_dualMap b Ψ (mkRankOne u u).toCLM T]
  refine trace_mul_nonneg hT (hdual _ ?_)
  rw [toCLM_mkRankOne]
  exact rankOne_self_nonneg u

/-- **The cone bound bounds `‖Ψ⋆ 1‖`.**  `TraceClassOp.dualMap_one_le` gives
`0 ≤ Ψ⋆ 1 ≤ c`, and a two-sided order bound in a C⋆-algebra bounds the norm
(`OperatorPositiveMap.norm_le_of_neg_algebraMap_le`). -/
theorem norm_dualMap_one_le (b : HilbertBasis ι ℂ H)
    (hpos : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Ψ T).toCLM) {c : ℝ} (hc0 : 0 ≤ c)
    (hcone : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → ‖Ψ T‖ ≤ c * ‖T‖) :
    ‖dualMap Ψ 1‖ ≤ c := by
  have hone : (0 : H →L[ℂ] H) ≤ 1 := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]; exact ContinuousLinearMap.isPositive_one
  have hAnn : (0 : H →L[ℂ] H) ≤ dualMap Ψ 1 := dualMap_nonneg b hpos hone
  have hAle : dualMap Ψ 1 ≤ (c : ℂ) • (1 : H →L[ℂ] H) := dualMap_one_le b hpos hcone
  have halg : algebraMap ℝ (H →L[ℂ] H) c = (c : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul c 1).symm
  have h2 : dualMap Ψ 1 ≤ algebraMap ℝ (H →L[ℂ] H) c := by rw [halg]; exact hAle
  have h1 : -(algebraMap ℝ (H →L[ℂ] H) c) ≤ dualMap Ψ 1 :=
    (neg_nonpos_of_nonneg (OperatorPositiveMap.algebraMap_nonneg hc0)).trans hAnn
  exact OperatorPositiveMap.norm_le_of_neg_algebraMap_le hc0 h1 h2

/-- **The sharp bound, in full.**  If the dual map `Ψ⋆` of `Ψ : 𝓢¹(H) →L 𝓢¹(H)` is
2-positive and `‖Ψ T‖₁ ≤ c ‖T‖₁` for every **positive** `T`, then `‖Ψ‖ ≤ c`: the cone
bound extends to all of the *complex* `𝓢¹(H)` **with the same constant**.

It removes the factor `2` of `IsPositivityPreserving.norm_apply_le_two_mul` under the
(correct, and for quantum channels automatic) hypothesis of 2-positivity of the
Heisenberg-picture map, and it is the statement of record for a trace-norm bound with the
sharp constant; see the module docstring. -/
theorem opNorm_le_of_isTwoPositive_dualMapL (b : HilbertBasis ι ℂ H)
    (hTwo : OperatorPositiveMap.IsTwoPositive (dualMapL b Ψ)) {c : ℝ} (hc0 : 0 ≤ c)
    (hcone : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → ‖Ψ T‖ ≤ c * ‖T‖) :
    ‖Ψ‖ ≤ c := by
  have hdual : ∀ V : H →L[ℂ] H, 0 ≤ V → 0 ≤ dualMap Ψ V := fun V hV =>
    hTwo.isPositiveMap V hV
  have hpos : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Ψ T).toCLM := fun _ hT =>
    nonneg_apply_of_dualMap_nonneg b hdual hT
  calc ‖Ψ‖ ≤ ‖dualMapL b Ψ‖ := norm_le_norm_dualMapL b Ψ
    _ ≤ ‖dualMapL b Ψ 1‖ := hTwo.opNorm_le
    _ ≤ c := norm_dualMap_one_le b hpos hc0 hcone

end TraceClassOp
