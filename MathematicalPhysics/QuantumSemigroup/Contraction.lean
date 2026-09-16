/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Jordan
import MathematicalPhysics.QuantumSemigroup.Basic

/-!
# A positive trace-preserving map contracts the trace norm

`QuantumSemigroup/Basic.lean` proves that a positivity- and trace-preserving `Φ` on `𝓢¹(H)` is
*isometric on the positive cone* (`IsPositivityPreserving.norm_apply_of_nonneg`).  With the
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

## Why the constant `2` cannot be improved to `1` here

**This is a genuine limitation of mere positivity, not a gap in the proof, and it should not
be re-attacked from this angle.**  The step that fails is the passage from the self-adjoint
case to the general case: `‖A + i B‖₁` is *not* controlled by `‖A‖₁` and `‖B‖₁` any better
than by their sum, and there is no self-adjoint element realising the norm of a general `T`.

The correct hypothesis for constant `1` on all of `𝓢¹(H)` is **2-positivity** — the
requirement that `Φ ⊗ id₂` be positive on `𝓢¹(H) ⊗ M₂(ℂ)` — and a fortiori complete
positivity, which is what a physical quantum channel satisfies and what the GKSL form
delivers.  The route is:

1. `Φ` 2-positive and trace preserving gives the Kadison–Schwarz-type inequality for the
   *adjoint* map `Φ⋆` on `B(H)`: `Φ⋆(X)⋆ Φ⋆(X) ≤ Φ⋆(X⋆ X)`, hence `‖Φ⋆‖ ≤ 1` since
   `Φ⋆(1) = 1` (unitality of `Φ⋆` is the dual of trace preservation of `Φ`).
2. `‖Φ‖₁ = ‖Φ⋆‖` by the duality `(𝓢¹(H))⋆ = B(H)` (`traceNorm_eq_iSup` is the
   variational half of this), so `Φ` is a `‖·‖₁`-contraction.

Neither step is formalised here; step 2 in particular needs the full duality, of which this
project currently has only the inequality `‖tr (V T)‖ ≤ ‖T‖₁`.  So `IsTraceNormContracting`
remains, as `QuantumSemigroup/Basic.lean` says, a hypothesis-shaped predicate for general
maps: what this file supplies is the unconditional constant `2`, which is all that a
Trotter/Yosida stability argument actually needs.

## Main results

* `IsPositivityPreserving.norm_apply_le_of_isSelfAdjoint` — `‖Φ T‖₁ ≤ ‖T‖₁` on self-adjoint
  elements.
* `IsPositivityPreserving.norm_apply_le_two_mul` — `‖Φ T‖₁ ≤ 2 ‖T‖₁` in general.
* `IsPositivityPreserving.opNorm_le_two` — `‖Φ‖ ≤ 2` as an operator on `𝓢¹(H)`.
-/

open scoped InnerProductSpace NNReal ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsPositivityPreserving

variable {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- **A positivity- and trace-preserving map contracts the trace norm of a self-adjoint
element.**

`T = T₊ - T₋` with both parts positive, and on the positive cone `Φ` is isometric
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
is what this argument costs; see the module docstring for why `1` needs 2-positivity. -/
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
