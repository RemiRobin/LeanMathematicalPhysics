/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import Mathlib

/-!
# A guided tour of Lean 4 + Mathlib

Using objects from quantum mechanics rather than the usual toy examples about natural
numbers.

## How to use this file

Open it in VS Code.  The Lean extension starts automatically (bottom right shows a progress
bar the first time).  Click anywhere in a proof: the *Infoview* panel on the right shows the
goal at that point.  That panel is the single most important tool you have — proofs are
written by watching the goal change.

Useful shortcuts:

* `Ctrl+Shift+Enter` — open the Infoview
* `Ctrl`+hover — see the type of any identifier
* `F12` — jump to the definition (this lands you inside Mathlib)
-/

open ContinuousLinearMap

/-! ## 1. The shape of a Lean statement

`example` states something anonymously.  `theorem`/`lemma` give it a name so it can be
reused.  Everything before the colon is a hypothesis, everything after is the goal.
`:= by` starts *tactic mode*: a sequence of steps that transform the goal until it closes.
-/

section Warmup

/-- Named results get a docstring like this one.  `(x y : ℝ)` are the inputs. -/
theorem add_sq_real (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  ring   -- `ring` proves identities in any commutative ring.  Try deleting it.

end Warmup

/-! ## 2. Operators on a Hilbert space

`H →L[ℂ] H` is the type of **bounded** (= continuous) ℂ-linear operators on `H`.
The arrow decorations matter: `→ₗ` is linear, `→L` is continuous linear, `→ₗ.` (used in
`OperatorSemigroup/Defs.lean`) is a *partially defined* linear map, i.e. an unbounded
operator.

Mathlib already knows that `H →L[ℂ] H` is a C⋆-algebra: multiplication is composition,
`star` is the adjoint, and `⁅A, B⁆` is the commutator.  You get all of that for free.
-/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A B : H →L[ℂ] H)

-- Multiplication of operators *is* composition, by definition (`rfl` = "both sides are
-- literally the same term after unfolding").
example (x : H) : (A * B) x = A (B x) := rfl

-- The commutator notation `⁅A, B⁆` comes from Mathlib's Lie algebra hierarchy.
example : ⁅A, B⁆ = A * B - B * A := Ring.lie_def A B

-- `star` on this algebra is the adjoint.
example : star A = adjoint A := ContinuousLinearMap.star_eq_adjoint A

/-! ### A real proof: the adjoint of a commutator

`⁅A, B⁆⋆ = ⁅B⋆, A⋆⁆`.  Watch the Infoview as you step through the `simp only` call:
each lemma name in the brackets is a rewrite rule applied left-to-right. -/
theorem star_lie (A B : H →L[ℂ] H) : star ⁅A, B⁆ = ⁅star B, star A⁆ := by
  simp only [Ring.lie_def, star_sub, star_mul]

/-! ### `i[A, B]` is self-adjoint when `A` and `B` are

This is the standard fact behind "the commutator of two observables is `i` times an
observable".  The proof is a `calc` block: a chain of equalities, each justified on the
right.  `calc` is the closest thing Lean has to a blackboard computation. -/
theorem isSelfAdjoint_I_smul_lie {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (Complex.I • ⁅A, B⁆) := by
  -- `IsSelfAdjoint X` unfolds to `star X = X`.
  rw [IsSelfAdjoint]
  calc star (Complex.I • ⁅A, B⁆)
      = (starRingEnd ℂ) Complex.I • star ⁅A, B⁆ := star_smul _ _
    _ = -Complex.I • ⁅star B, star A⁆ := by rw [star_lie, Complex.conj_I]
    _ = -Complex.I • ⁅B, A⁆ := by rw [hA.star_eq, hB.star_eq]
    -- unfold the bracket and let the linear-arithmetic tactic finish
    _ = Complex.I • ⁅A, B⁆ := by simp only [Ring.lie_def]; module

end Operators

/-! ## 3. Finding things in Mathlib

Three tools, in order of usefulness:

* `exact?` — put it where a proof should go; Lean searches for a single lemma that closes
  the goal.  Slow but often magic.
* `apply?` — same, but allows leftover goals.
* `open Lean in #leansearch "..."` or the website https://leansearch.net — natural-language
  search over Mathlib.  Also `loogle.lean-lang.org` for searching by *shape*, e.g.
  `Filter.Tendsto, _ • _`.

Try uncommenting the `exact?` below and watching the suggestion appear. -/

section Searching

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example (A : H →L[ℂ] H) (x : H) : ‖A x‖ ≤ ‖A‖ * ‖x‖ := by
  exact ContinuousLinearMap.le_opNorm A x
  -- exact?   -- ← uncomment this (and comment the line above) to see the search in action

-- `#check` prints the type of anything.  Hover over the output in the Infoview.
#check @ContinuousLinearMap.adjoint
#check @LinearPMap        -- unbounded operators
#check @LinearPMap.IsClosed

end Searching

/-! ## 4. Unbounded operators: the type you will live in

A Lindblad generator is unbounded, so it is *not* an `H →L[ℂ] H`.  Mathlib's
`E →ₗ.[𝕜] F` (`LinearPMap`) bundles a domain (a submodule) with a linear map on it.
This is what `C0Semigroup.generator` returns. -/

section Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- An unbounded operator is a pair (domain, linear map on that domain).
example (A : H →ₗ.[ℂ] H) : Submodule ℂ H := A.domain

-- Applying it requires *proof* that the vector is in the domain — this is the main
-- day-to-day difference from paper mathematics, and it is a feature: you can never
-- silently apply an operator outside its domain.
example (A : H →ₗ.[ℂ] H) (x : H) (hx : x ∈ A.domain) : H := A ⟨x, hx⟩

-- Order on unbounded operators is *extension*: `A ≤ B` means `B` extends `A`.
example (A B : H →ₗ.[ℂ] H) (h : A ≤ B) : A.domain ≤ B.domain := h.1

end Unbounded
