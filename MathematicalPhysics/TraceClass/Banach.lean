/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# `𝓢¹(H)`: the trace-class operators as a Banach space

The triangle inequality `traceNorm_add_le` and the homogeneity `traceNorm_smul` of `Trace.lean`
say that the trace-class operators form a **submodule** of `H →L[ℂ] H` on which `‖·‖₁` is a
norm.  This file bundles that submodule as a type `TraceClassOp H` carrying the trace norm,
and proves it **complete**.

## Two ingredients

*`‖T‖ ≤ ‖T‖₁`* (`norm_le_traceNorm`).  Pairing `T` against the rank-one contraction
`z ↦ ⟪y, z⟫ x` turns the trace bound `∑ᵢ ‖⟪eᵢ, R T eᵢ⟫‖ ≤ ‖T‖₁` into the single matrix
element `‖⟪y, T x⟫‖ ≤ ‖T‖₁`, and `y = T x / ‖T x‖` then gives `‖T x‖ ≤ ‖T‖₁` for unit `x`.
So a `‖·‖₁`-Cauchy sequence is `‖·‖`-Cauchy and has an operator-norm limit to aim at.

*Lower semicontinuity of `‖·‖₁`* (`traceNorm_le_of_tendsto`).  By
`traceNorm_eq_tsum_enorm_inner_polar` and `ENNReal.tsum_eq_iSup_sum`, `‖X‖₁` is the supremum
over finite sets `F` of
`∑_{i ∈ F} ‖⟪eᵢ, V X eᵢ⟫‖` with `V = (polar X)⋆` — a supremum of functions of `X` that are
*continuous* for the operator norm, each bounded by `‖·‖₁` uniformly in `V`.  A supremum of
continuous functions is lower semicontinuous, which is exactly the Fatou step completeness
needs.

## Main results

* `norm_le_traceNorm` — `‖T‖ ≤ ‖T‖₁`.
* `traceNorm_le_of_tendsto` — lower semicontinuity of the trace norm.
* `traceClass` — the trace-class operators as a `Submodule ℂ (H →L[ℂ] H)` (A3).
* `TraceClassOp` — the same, bundled as a type with its own norm; it is a
  `NormedAddCommGroup`, a `NormedSpace ℂ`, and a `CompleteSpace`.
* `rankOneTC`, `TraceClassOp.mkRankOne` — the matrix units `|x⟩⟨y|` inside `𝓢¹(H)`.
* `innerTC` — the continuous linear functional `T ↦ ⟪v, T v⟫` on `𝓢¹(H)`.
* `TraceClassOp.nonneg_toCLM_integral` — a Bochner integral of positive trace-class operators is
  positive; this is what the matrix-element functionals are for.
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### The operator norm is dominated by the trace norm -/

/-- The rank-one operator `z ↦ ⟪y, z⟫ x`, written `|x⟩⟨y|` in physics. -/
noncomputable def rankOne (y x : H) : H →L[ℂ] H := (innerSL ℂ y).smulRight x

omit [CompleteSpace H] in
theorem rankOne_apply (y x z : H) : rankOne y x z = (inner ℂ y z : ℂ) • x := rfl

omit [CompleteSpace H] in
theorem norm_rankOne (y x : H) : ‖rankOne y x‖ = ‖y‖ * ‖x‖ := by
  rw [rankOne, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

omit [CompleteSpace H] in
/-- Pairing a nonzero vector with its own normalisation returns its norm. -/
private lemma norm_inner_normalize {v : H} (hv : v ≠ 0) :
    ‖(inner ℂ ((‖v‖⁻¹ : ℝ) • v) v : ℂ)‖ = ‖v‖ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [← Complex.coe_smul, inner_smul_left, norm_mul, RCLike.norm_conj,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    abs_of_nonneg (norm_nonneg v)]
  field_simp

/-- **`tr (|x⟩⟨y| T) = ⟪y, T x⟫`**: contracting `T` against a rank-one operator extracts a
single matrix element.  The diagonal terms are `⟪T⋆ y, eᵢ⟫ ⟪eᵢ, x⟫`, which Parseval sums to
`⟪T⋆ y, x⟫ = ⟪y, T x⟫`. -/
theorem hasSum_inner_rankOne_mul (T : H →L[ℂ] H) (y x : H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => (inner ℂ (b i) ((rankOne y x * T) (b i)) : ℂ)) (inner ℂ y (T x)) := by
  have hterm : ∀ i, (inner ℂ (b i) ((rankOne y x * T) (b i)) : ℂ) =
      inner ℂ (ContinuousLinearMap.adjoint T y) (b i) * inner ℂ (b i) x := by
    intro i
    rw [mul_apply_eq_comp, rankOne_apply, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, mul_comm]
  have h := b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint T y) x
  rw [ContinuousLinearMap.adjoint_inner_left] at h
  simpa only [hterm] using h

/-- **`‖⟪y, T x⟫‖ ≤ ‖T‖₁`** for unit vectors: the rank-one operator `|x⟩⟨y|` is a contraction,
so the bound `∑ᵢ ‖⟪eᵢ, R T eᵢ⟫‖ ≤ ‖T‖₁` applies to it. -/
theorem enorm_inner_apply_le_traceNorm (T : H →L[ℂ] H) {y x : H} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    (‖(inner ℂ y (T x) : ℂ)‖₊ : ℝ≥0∞) ≤ traceNorm T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hV : ‖rankOne y x‖ ≤ 1 := by
    rw [norm_rankOne]
    simpa using mul_le_mul hy hx (norm_nonneg _) zero_le_one
  rw [← (hasSum_inner_rankOne_mul T y x b).tsum_eq, ← enorm_eq_nnnorm]
  refine le_trans enorm_tsum_le_tsum_enorm ?_
  simpa only [enorm_eq_nnnorm] using tsum_enorm_inner_comp_le_traceNorm T hV b

/-- **`‖T‖ ≤ ‖T‖₁`.**  Apply the rank-one bound with `y = T x / ‖T x‖`, which turns
`‖⟪y, T x⟫‖` into `‖T x‖`. -/
theorem norm_le_traceNorm (T : H →L[ℂ] H) : (‖T‖₊ : ℝ≥0∞) ≤ traceNorm T := by
  rcases eq_or_ne (traceNorm T) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hbound : ‖T‖ ≤ (traceNorm T).toReal := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun x hx => ?_
    rcases eq_or_ne (T x) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact ENNReal.toReal_nonneg
    have hTx : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hynorm : ‖(‖T x‖⁻¹ : ℝ) • T x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hTx]
    have hinner : ‖(inner ℂ ((‖T x‖⁻¹ : ℝ) • T x) (T x) : ℂ)‖ = ‖T x‖ :=
      norm_inner_normalize h0
    have hle := enorm_inner_apply_le_traceNorm T (le_of_eq hynorm) (le_of_eq hx)
    have := ENNReal.toReal_mono htop hle
    simpa [hinner] using this
  calc (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ := by rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (traceNorm T).toReal := ENNReal.ofReal_le_ofReal hbound
    _ = traceNorm T := ENNReal.ofReal_toReal htop

/-! ### Lower semicontinuity of the trace norm -/

/-- **The trace norm is lower semicontinuous for the operator norm.**

`‖X‖₁ = ⨆_F ∑_{i ∈ F} ‖⟪eᵢ, V X eᵢ⟫‖` with `V = (polar X)⋆` fixed, by
`traceNorm_eq_tsum_enorm_inner_polar` and `ENNReal.tsum_eq_iSup_sum`.  Each finite partial sum
is continuous in `X` and — this is the point — is bounded by `‖f n‖₁` for *every* `n`, because
the bound `∑ᵢ ‖⟪eᵢ, V Y eᵢ⟫‖ ≤ ‖Y‖₁` holds for the *same* contraction `V` and every `Y`. -/
theorem traceNorm_le_of_tendsto {f : ℕ → H →L[ℂ] H} {X : H →L[ℂ] H} {M : ℝ≥0∞}
    (hf : Filter.Tendsto f Filter.atTop (nhds X))
    (hM : ∀ᶠ n in Filter.atTop, traceNorm (f n) ≤ M) : traceNorm X ≤ M := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  set V := star (polar X) with hVdef
  have hV : ‖V‖ ≤ 1 := norm_star_polar_le _
  rw [traceNorm_eq_tsum_enorm_inner_polar X b, ← hVdef, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hpt : ∀ i, Filter.Tendsto
      (fun n => (‖(inner ℂ (b i) ((V * f n) (b i)) : ℂ)‖₊ : ℝ≥0∞)) Filter.atTop
      (nhds ((‖(inner ℂ (b i) ((V * X) (b i)) : ℂ)‖₊ : ℝ≥0∞))) := by
    intro i
    have h1 : Filter.Tendsto (fun n => V * f n) Filter.atTop (nhds (V * X)) :=
      Filter.Tendsto.const_mul V hf
    have h2 : Filter.Tendsto (fun n => (V * f n) (b i)) Filter.atTop (nhds ((V * X) (b i))) :=
      ((ContinuousLinearMap.apply ℂ H (b i)).continuous.tendsto _).comp h1
    exact ENNReal.tendsto_coe.mpr
      ((continuous_nnnorm.tendsto _).comp (tendsto_const_nhds.inner h2))
  refine le_of_tendsto (tendsto_finsetSum s fun i _ => hpt i) ?_
  filter_upwards [hM] with n hn
  exact (ENNReal.sum_le_tsum s).trans
    ((tsum_enorm_inner_comp_le_traceNorm (f n) hV b).trans hn)

/-! ### The submodule of trace-class operators -/

/-- `‖-T‖₁ = ‖T‖₁`, since `|-T| = |T|`. -/
theorem traceNorm_neg (T : H →L[ℂ] H) : traceNorm (-T) = traceNorm T := by
  rw [traceNorm, traceNorm, CFC.abs_neg]

@[simp] theorem traceNorm_zero : traceNorm (0 : H →L[ℂ] H) = 0 := by
  rw [traceNorm, CFC.abs_zero, posTrace_zero]

/-- The trace norm is subadditive on finite sums. -/
theorem traceNorm_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (traceNorm_add_le _ _).trans (by gcongr)

/-- **The trace-class operators form a submodule of `H →L[ℂ] H`** (A3): closed under addition
by the triangle inequality, under scalars by homogeneity. -/
def traceClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | IsTraceClass T}
  add_mem' {S} {T} hS hT :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hS, hT⟩) (traceNorm_add_le S T)
  zero_mem' := isTraceClass_zero
  smul_mem' c T hT := by
    have : traceNorm (c • T) = (‖c‖₊ : ℝ≥0∞) * traceNorm T := traceNorm_smul c T
    exact ne_of_lt (by rw [this]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (Ne.lt_top hT))

theorem mem_traceClass {T : H →L[ℂ] H} : T ∈ traceClass H ↔ IsTraceClass T := Iff.rfl

/-! ### The Banach space `𝓢¹(H)` -/

/-- **The trace-class operators `𝓢¹(H)` as a normed space.**

A type synonym for the submodule `traceClass H`, so that instance search finds the *trace*
norm rather than the operator norm inherited from `H →L[ℂ] H`. -/
def TraceClassOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Type _ := ↥(traceClass H)

/-! ### Rank-one operators are trace class

The trace-class files up to here never exhibit a single concrete trace-class operator; these are
the first.  `rankOne u u = |u⟩⟨u|` is a rank-one orthogonal projection for a unit vector `u`, so
it is positive, equal to its own absolute value, and `posTrace` of it is a Parseval sum equal to
`1`.  The general `|x⟩⟨u|` then follows by the ideal property.
-/

omit [CompleteSpace H] in
/-- Composing two rank-one operators. -/
theorem rankOne_mul_rankOne (y x w v : H) :
    rankOne y x * rankOne w v = (inner ℂ y v : ℂ) • rankOne w x := by
  ext z
  simp only [mul_apply_eq_comp, rankOne_apply, inner_smul_right, smul_smul, smul_apply]
  ring_nf

/-- **The adjoint of `|x⟩⟨y|` is `|y⟩⟨x|`.** -/
theorem star_rankOne (y x : H) : star (rankOne y x) = rankOne x y := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro z w
  simp only [rankOne_apply, inner_smul_left, inner_smul_right]
  rw [inner_conj_symm]
  ring

/-- A rank-one projection is self-adjoint. -/
theorem star_rankOne_self (u : H) : star (rankOne u u) = rankOne u u := star_rankOne u u

/-- **`|u⟩⟨u| ≥ 0` for an arbitrary vector**, not only a unit one: normalise `u` to `v` and
write `|u⟩⟨u| = |u⟩⟨v|⋆ |u⟩⟨v|`. -/
theorem rankOne_self_nonneg (u : H) : 0 ≤ rankOne u u := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : rankOne (0 : H) (0 : H) = 0 := by
      ext z
      simp [rankOne_apply]
    rw [h0]
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  set v : H := (‖u‖⁻¹ : ℝ) • u with hv
  have hvnorm : ‖v‖ = 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
    field_simp
  have h : rankOne u u = star (rankOne u v) * rankOne u v := by
    rw [star_rankOne, rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hvnorm]
    norm_num
  rw [h]
  exact star_mul_self_nonneg _

set_option linter.unusedVariables false in
/-- `|u⟩⟨u|` is a positive operator, being `P⋆P` for the projection `P` it is.  The unit-vector
case of `rankOne_self_nonneg`, kept because it is what the statements below quote. -/
theorem rankOne_nonneg {u : H} (hu : ‖u‖ = 1) : 0 ≤ rankOne u u := rankOne_self_nonneg u

/-- **A rank-one projection has unit trace norm**: its diagonal entries are `|⟪u, eᵢ⟫|²`, which
Parseval sums to `‖u‖² = 1`. -/
theorem traceNorm_rankOne_self {u : H} (hu : ‖u‖ = 1) : traceNorm (rankOne u u) = 1 := by
  obtain ⟨w, bas, -⟩ := exists_hilbertBasis ℂ H
  have hpos := rankOne_nonneg hu
  have hterm : ∀ i, RCLike.re (inner ℂ (bas i) (rankOne u u (bas i)))
      = ‖(inner ℂ u (bas i) : ℂ)‖ ^ 2 := by
    intro i
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm u (bas i), RCLike.conj_mul]
    simp [norm_inner_symm (bas i) u, ← Complex.ofReal_pow]
  have hsum : HasSum (fun i => ‖(inner ℂ u (bas i) : ℂ)‖ ^ 2) 1 := by
    have h := bas.hasSum_norm_sq_inner u
    rw [hu, one_pow] at h
    simpa only [norm_inner_symm] using h
  rw [traceNorm, CFC.abs_of_nonneg _ hpos, posTrace_eq_tsum_re_inner hpos bas]
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

theorem isTraceClass_rankOne_self {u : H} (hu : ‖u‖ = 1) : IsTraceClass (rankOne u u) := by
  rw [IsTraceClass, traceNorm_rankOne_self hu]
  exact ENNReal.one_ne_top

/-- **`|x⟩⟨u|` is trace class** for a unit vector `u`: it is `|x⟩⟨u|` times the projection
`|u⟩⟨u|`, and the trace class is an ideal. -/
theorem isTraceClass_rankOne {u : H} (hu : ‖u‖ = 1) (x : H) : IsTraceClass (rankOne u x) := by
  have h : rankOne u x * rankOne u u = rankOne u x := by
    rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have h2 := (isTraceClass_rankOne_self hu).mul_left (rankOne u x)
  rwa [h] at h2

/-- **`tr |x⟩⟨u| = ⟪u, x⟫`** for a unit vector `u`. -/
theorem trace_rankOne {u : H} (hu : ‖u‖ = 1) (x : H) :
    trace (rankOne u x) = inner ℂ u x := by
  obtain ⟨w, bas, -⟩ := exists_hilbertBasis ℂ H
  have h := hasSum_inner_rankOne_mul (1 : H →L[ℂ] H) u x bas
  simp only [mul_one, one_apply_eq_self] at h
  rw [trace_eq_tsum (isTraceClass_rankOne hu x) bas, h.tsum_eq]

namespace TraceClassOp

instance : AddCommGroup (TraceClassOp H) := inferInstanceAs (AddCommGroup (traceClass H))

instance : Module ℂ (TraceClassOp H) := inferInstanceAs (Module ℂ (traceClass H))

/-- The underlying bounded operator. -/
def toCLM (T : TraceClassOp H) : H →L[ℂ] H := Subtype.val (show ↥(traceClass H) from T)

/-- A trace-class operator, packaged as an element of `𝓢¹(H)`. -/
def mk (T : H →L[ℂ] H) (hT : IsTraceClass T) : TraceClassOp H := (⟨T, hT⟩ : ↥(traceClass H))

theorem isTraceClass (T : TraceClassOp H) : IsTraceClass T.toCLM :=
  (show ↥(traceClass H) from T).2

@[simp] theorem toCLM_mk (T : H →L[ℂ] H) (hT : IsTraceClass T) : (mk T hT).toCLM = T := rfl

theorem toCLM_injective : Function.Injective (toCLM : TraceClassOp H → H →L[ℂ] H) :=
  fun S T h => (Subtype.ext h : (show ↥(traceClass H) from S) = (show ↥(traceClass H) from T))

@[simp] theorem toCLM_zero : (0 : TraceClassOp H).toCLM = 0 := rfl

@[simp] theorem toCLM_add (S T : TraceClassOp H) : (S + T).toCLM = S.toCLM + T.toCLM := rfl

@[simp] theorem toCLM_neg (T : TraceClassOp H) : (-T).toCLM = -T.toCLM := rfl

@[simp] theorem toCLM_sub (S T : TraceClassOp H) : (S - T).toCLM = S.toCLM - T.toCLM := rfl

@[simp] theorem toCLM_smul (c : ℂ) (T : TraceClassOp H) : (c • T).toCLM = c • T.toCLM := rfl

/-- **`𝓢¹(H)` is a normed abelian group** for the trace norm.  Definiteness is
`norm_le_traceNorm`: an operator of vanishing trace norm has vanishing operator norm. -/
noncomputable instance : NormedAddCommGroup (TraceClassOp H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun T => (traceNorm T.toCLM).toReal
      map_zero' := by simp
      add_le' := fun S T => by
        refine le_trans (ENNReal.toReal_mono ?_ (traceNorm_add_le S.toCLM T.toCLM)) ?_
        · exact ENNReal.add_ne_top.mpr ⟨S.isTraceClass, T.isTraceClass⟩
        · rw [ENNReal.toReal_add S.isTraceClass T.isTraceClass]
      neg' := fun T => by rw [toCLM_neg, traceNorm_neg]
      eq_zero_of_map_eq_zero' := fun T hT => by
        have h0 : traceNorm T.toCLM = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hT |>.resolve_right T.isTraceClass
        have : (‖T.toCLM‖₊ : ℝ≥0∞) = 0 := le_antisymm (h0 ▸ norm_le_traceNorm T.toCLM) bot_le
        exact toCLM_injective (by simpa using this) }

theorem norm_def (T : TraceClassOp H) : ‖T‖ = (traceNorm T.toCLM).toReal := rfl

/-- The trace norm dominates the operator norm, in the bundled setting. -/
theorem norm_toCLM_le (T : TraceClassOp H) : ‖T.toCLM‖ ≤ ‖T‖ := by
  rw [norm_def]
  have := ENNReal.toReal_mono T.isTraceClass (norm_le_traceNorm T.toCLM)
  simpa using this

noncomputable instance : NormedSpace ℂ (TraceClassOp H) where
  norm_smul_le c T := by
    rw [norm_def, norm_def, toCLM_smul, traceNorm_smul, ENNReal.toReal_mul]
    simp

/-- **`𝓢¹(H)` is complete.**

A `‖·‖₁`-Cauchy sequence is `‖·‖`-Cauchy, so its operators converge to some `L` in
`H →L[ℂ] H`.  Lower semicontinuity of `‖·‖₁` upgrades that: fixing `n` past the Cauchy
threshold and letting `m → ∞` in `Tₙ - Tₘ → Tₙ - L` gives `‖Tₙ - L‖₁ ≤ ε`.  So `Tₙ - L` is
trace class — hence so is `L` — and the convergence holds in the trace norm. -/
noncomputable instance : CompleteSpace (TraceClassOp H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- Step 1: the underlying operators are Cauchy for the operator norm.
  have hop : CauchySeq fun n => (u n).toCLM := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist ((u m).toCLM) ((u n).toCLM) = ‖(u m).toCLM - (u n).toCLM‖ := dist_eq_norm _ _
      _ = ‖(u m - u n).toCLM‖ := by rw [toCLM_sub]
      _ ≤ ‖u m - u n‖ := norm_toCLM_le _
      _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hop
  -- Step 2: the trace norm of the tail is small, by lower semicontinuity.
  have tail : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
      traceNorm ((u n).toCLM - L) ≤ ENNReal.ofReal ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hconv : Filter.Tendsto (fun m => (u n).toCLM - (u m).toCLM) Filter.atTop
        (nhds ((u n).toCLM - L)) := tendsto_const_nhds.sub hL
    refine traceNorm_le_of_tendsto hconv ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hlt : ‖u n - u m‖ < ε := by
      rw [← dist_eq_norm]; exact hN n hn m hm
    have hfin : traceNorm ((u n - u m).toCLM) ≠ ⊤ := (u n - u m).isTraceClass
    rw [← toCLM_sub]
    calc traceNorm ((u n - u m).toCLM)
        = ENNReal.ofReal (traceNorm ((u n - u m).toCLM)).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hlt.le
  -- Step 3: `L` is trace class, and the convergence holds in `‖·‖₁`.
  obtain ⟨N₀, hN₀⟩ := tail 1 one_pos
  have hdiff : IsTraceClass ((u N₀).toCLM - L) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN₀ N₀ le_rfl)
  have hLtc : IsTraceClass L := by
    have hEq : L = (u N₀).toCLM + -((u N₀).toCLM - L) := by abel
    rw [hEq]
    refine ne_top_of_le_ne_top ?_ (traceNorm_add_le _ _)
    rw [traceNorm_neg]
    exact ENNReal.add_ne_top.mpr ⟨(u N₀).isTraceClass, hdiff⟩
  refine ⟨mk L hLtc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := tail (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsub : (u n - mk L hLtc).toCLM = (u n).toCLM - L := rfl
  calc dist (u n) (mk L hLtc) = (traceNorm ((u n).toCLM - L)).toReal := by
        rw [dist_eq_norm, norm_def, hsub]
    _ ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
    _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
    _ < ε := by linarith

/-- `toCLM` is `ℝ`-linear too, the `ℝ`-action being the restriction of the `ℂ`-action. -/
theorem toCLM_real_smul (c : ℝ) (T : TraceClassOp H) : (c • T).toCLM = c • T.toCLM := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c T,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c T.toCLM, toCLM_smul]

end TraceClassOp

/-- The **matrix unit** `|bₘ⟩⟨bₙ|` of a Hilbert basis, as an element of `𝓢¹(H)`.  These span a
dense subspace of the trace class (`dense_span_rankOneTC`, in
`MathematicalPhysics.TraceClass.Approx`), which is how every density hypothesis about the trace
class in this development is discharged. -/
noncomputable def rankOneTC {ι : Type*} (b : HilbertBasis ι ℂ H) (m n : ι) : TraceClassOp H :=
  TraceClassOp.mk (rankOne (b n) (b m)) (isTraceClass_rankOne (b.orthonormal.1 n) (b m))

@[simp] theorem toCLM_rankOneTC {ι : Type*} (b : HilbertBasis ι ℂ H) (m n : ι) :
    (rankOneTC b m n).toCLM = rankOne (b n) (b m) := rfl

/-! ### The matrix-element functionals `T ↦ ⟪v, T v⟫` -/

/-- The continuous linear functional `T ↦ ⟪v, T v⟫` on `𝓢¹(H)`; it is bounded by `‖v‖²`
because `‖T‖ ≤ ‖T‖₁`.  Testing a Bochner integral in `𝓢¹(H)` against these functionals is how
positivity is transported through it. -/
noncomputable def innerTC (v : H) : TraceClassOp H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T => inner ℂ v (T.toCLM v)
      map_add' := fun T S => by
        have e : (T + S).toCLM = T.toCLM + S.toCLM := TraceClassOp.toCLM_add T S
        rw [e]
        simp [inner_add_right]
      map_smul' := fun a T => by
        have e : (a • T).toCLM = a • T.toCLM := TraceClassOp.toCLM_smul a T
        rw [e]
        simp [inner_smul_right] }
    (‖v‖ * ‖v‖) fun T => by
      calc ‖inner ℂ v (T.toCLM v)‖ ≤ ‖v‖ * ‖T.toCLM v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖T.toCLM‖ * ‖v‖) := by
            gcongr
            exact T.toCLM.le_opNorm v
        _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by
            gcongr
            exact TraceClassOp.norm_toCLM_le T
        _ = ‖v‖ * ‖v‖ * ‖T‖ := by ring

@[simp] lemma innerTC_apply (v : H) (T : TraceClassOp H) :
    innerTC v T = inner ℂ v (T.toCLM v) := rfl

section Integral

open MeasureTheory
open scoped ComplexOrder

/-- **A Bochner integral of positive trace-class operators is positive.**

Test against the matrix-element functionals `innerTC v`: these commute with the integral, and
`⟪v, (f a) v⟫` is a nonnegative real for almost every `a`, so the integral of that scalar
function is a nonnegative real too. -/
theorem TraceClassOp.nonneg_toCLM_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → TraceClassOp H} (hf : Integrable f μ) (hpos : ∀ᵐ a ∂μ, 0 ≤ (f a).toCLM) :
    0 ≤ (∫ a, f a ∂μ).toCLM := by
  refine nonneg_of_forall_inner_nonneg fun v => ?_
  have hcomm : ∫ a, innerTC v (f a) ∂μ = innerTC v (∫ a, f a ∂μ) :=
    ContinuousLinearMap.integral_comp_comm _ hf
  have hterm : ∀ᵐ a ∂μ, (0 : ℂ) ≤ innerTC v (f a) := by
    filter_upwards [hpos] with a ha
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).1 ha).inner_nonneg_right v
  have hre : ∀ᵐ a ∂μ, innerTC v (f a) = (((innerTC v (f a)).re : ℝ) : ℂ) := by
    filter_upwards [hterm] with a ha
    exact Complex.ext (by simp) (by simpa using ((RCLike.nonneg_iff (K := ℂ)).1 ha).2)
  have hsplit : ∫ a, innerTC v (f a) ∂μ = ((∫ a, (innerTC v (f a)).re ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae hre
  have hnn : (0 : ℝ) ≤ ∫ a, (innerTC v (f a)).re ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hterm] with a ha
    exact ((RCLike.nonneg_iff (K := ℂ)).1 ha).1
  have : (0 : ℂ) ≤ innerTC v (∫ a, f a ∂μ) := by
    rw [← hcomm, hsplit]
    exact RCLike.nonneg_iff.2 ⟨by simpa using hnn, by simp⟩
  exact this

end Integral

/-! ### Rank-one operators with an arbitrary bra vector -/

omit [CompleteSpace H] in
/-- Scaling the bra slot by a real number: `|x⟩⟨r y| = r |x⟩⟨y|`. -/
theorem rankOne_real_smul_left (r : ℝ) (y x : H) :
    rankOne ((r : ℝ) • y) x = (r : ℂ) • rankOne y x := by
  ext z
  rw [rankOne_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) r y, inner_smul_left,
    smul_apply, rankOne_apply, smul_smul]
  simp

omit [CompleteSpace H] in
@[simp] theorem rankOne_zero_left (x : H) : rankOne (0 : H) x = 0 := by
  ext z
  simp [rankOne_apply]

omit [CompleteSpace H] in
/-- Scaling both slots of `|u⟩⟨u|` by a real number. -/
theorem rankOne_real_smul_self (r : ℝ) (u : H) :
    rankOne ((r : ℝ) • u) ((r : ℝ) • u) = ((r ^ 2 : ℝ) : ℂ) • rankOne u u := by
  have h2 : rankOne u ((r : ℝ) • u) = ((r : ℝ) : ℂ) • rankOne u u := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [rankOne_apply, smul_apply, rankOne_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ) r u, smul_comm]
    rfl
  rw [rankOne_real_smul_left, h2, smul_smul, ← Complex.ofReal_mul]
  norm_num [sq]

/-- **`tr |u⟩⟨u| = ‖u‖²`** for an arbitrary vector. -/
theorem trace_rankOne_self (u : H) : trace (rankOne u u) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  set w : H := (‖u‖⁻¹ : ℝ) • u with hw
  have hwnorm : ‖w‖ = 1 := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
    field_simp
  have hk : ((‖u‖ : ℝ)) • w = u := by
    rw [hw, smul_smul, mul_inv_cancel₀ hu0, one_smul]
  conv_lhs => rw [← hk]
  rw [rankOne_real_smul_self, trace_smul, trace_rankOne hwnorm, inner_self_eq_norm_sq_to_K,
    hwnorm]
  norm_num

/-- **`‖ |x⟩⟨y| ‖₁ ≤ ‖y‖ ‖x‖`** for arbitrary vectors: normalise the bra vector and use
`traceNorm_rankOne_self` together with the ideal bound. -/
theorem traceNorm_rankOne_le (y x : H) :
    traceNorm (rankOne y x) ≤ (‖y‖₊ : ℝ≥0∞) * (‖x‖₊ : ℝ≥0∞) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  set u : H := (‖y‖⁻¹ : ℝ) • y with hu
  have hunorm : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    field_simp
  -- `|x⟩⟨u|` has trace norm at most `‖x‖`, by the ideal property applied to `|u⟩⟨u|`.
  have hunit : traceNorm (rankOne u x) ≤ (‖x‖₊ : ℝ≥0∞) := by
    have hprod : rankOne u x * rankOne u u = rankOne u x := by
      rw [rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K, hunorm]
      norm_num
    have h := traceNorm_mul_le (rankOne u x) (rankOne u u)
    rw [hprod, traceNorm_rankOne_self hunorm, mul_one] at h
    have hnorm : ‖rankOne u x‖ = ‖x‖ := by rw [norm_rankOne, hunorm, one_mul]
    have hnn : ‖rankOne u x‖₊ = ‖x‖₊ := NNReal.coe_injective (by simpa using hnorm)
    rwa [hnn] at h
  -- Undo the normalisation.
  have hscale : rankOne y x = ((‖y‖ : ℝ) : ℂ) • rankOne u x := by
    rw [hu, rankOne_real_smul_left, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hy0, Complex.ofReal_one, one_smul]
  have hcast : ‖((‖y‖ : ℝ) : ℂ)‖₊ = ‖y‖₊ :=
    NNReal.coe_injective (by simp)
  rw [hscale, traceNorm_smul, hcast]
  gcongr

namespace TraceClassOp

/-- **`|x⟩⟨y|` as an element of `𝓢¹(H)`**, for arbitrary vectors: the bra vector need not be
a unit vector, unlike in `rankOneTC`. -/
noncomputable def mkRankOne (y x : H) : TraceClassOp H :=
  mk (rankOne y x) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (traceNorm_rankOne_le y x))

@[simp] theorem toCLM_mkRankOne (y x : H) : (mkRankOne y x).toCLM = rankOne y x := rfl

/-- **`‖ |x⟩⟨y| ‖₁ ≤ ‖y‖ ‖x‖`**, the estimate that drives every limit below. -/
theorem norm_mkRankOne_le (y x : H) : ‖mkRankOne y x‖ ≤ ‖y‖ * ‖x‖ := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
    (traceNorm_rankOne_le y x)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, coe_nnnorm, coe_nnnorm] at h
  rw [norm_def, toCLM_mkRankOne]
  exact h

theorem mkRankOne_sub_left (y y' x : H) :
    mkRankOne (y - y') x = mkRankOne y x - mkRankOne y' x := by
  refine toCLM_injective ?_
  rw [toCLM_sub, toCLM_mkRankOne, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  simp [rankOne_apply, inner_sub_left, sub_smul]

theorem mkRankOne_sub_right (y x x' : H) :
    mkRankOne y (x - x') = mkRankOne y x - mkRankOne y x' := by
  refine toCLM_injective ?_
  rw [toCLM_sub, toCLM_mkRankOne, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  simp [rankOne_apply, smul_sub]

theorem mkRankOne_real_smul_left (r : ℝ) (y x : H) :
    mkRankOne ((r : ℝ) • y) x = r • mkRankOne y x := by
  refine toCLM_injective ?_
  rw [toCLM_real_smul, toCLM_mkRankOne, toCLM_mkRankOne, rankOne_real_smul_left,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r (rankOne y x)]
  rfl

theorem mkRankOne_real_smul_right (r : ℝ) (y x : H) :
    mkRankOne y ((r : ℝ) • x) = r • mkRankOne y x := by
  refine toCLM_injective ?_
  rw [toCLM_real_smul, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  rw [rankOne_apply, smul_apply, rankOne_apply, smul_comm]

/-- `|x⟩⟨y + y'| = |x⟩⟨y| + |x⟩⟨y'|`. -/
theorem mkRankOne_add_left (y y' x : H) :
    mkRankOne (y + y') x = mkRankOne y x + mkRankOne y' x := by
  refine toCLM_injective ?_
  rw [toCLM_add, toCLM_mkRankOne, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  simp [rankOne_apply, inner_add_left, add_smul]

/-- `|x + x'⟩⟨y| = |x⟩⟨y| + |x'⟩⟨y|`. -/
theorem mkRankOne_add_right (y x x' : H) :
    mkRankOne y (x + x') = mkRankOne y x + mkRankOne y x' := by
  refine toCLM_injective ?_
  rw [toCLM_add, toCLM_mkRankOne, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  simp [rankOne_apply, smul_add]

/-- `|x⟩⟨c y| = conj c • |x⟩⟨y|`: the bra slot is conjugate-linear. -/
theorem mkRankOne_smul_left (c : ℂ) (y x : H) :
    mkRankOne (c • y) x = (starRingEnd ℂ) c • mkRankOne y x := by
  refine toCLM_injective ?_
  rw [toCLM_smul, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  simp [rankOne_apply, inner_smul_left, mul_smul]

/-- `|c x⟩⟨y| = c • |x⟩⟨y|`. -/
theorem mkRankOne_smul_right (c : ℂ) (y x : H) :
    mkRankOne y (c • x) = c • mkRankOne y x := by
  refine toCLM_injective ?_
  rw [toCLM_smul, toCLM_mkRankOne, toCLM_mkRankOne]
  ext z
  rw [rankOne_apply, smul_apply, rankOne_apply, smul_comm]

/-- `|0⟩⟨y| = 0`. -/
theorem mkRankOne_zero_right (y : H) : mkRankOne y (0 : H) = 0 := by
  refine toCLM_injective ?_
  rw [toCLM_mkRankOne, toCLM_zero]
  ext z
  simp [rankOne_apply]

/-- `|x⟩⟨0| = 0`. -/
theorem mkRankOne_zero_left (x : H) : mkRankOne (0 : H) x = 0 := by
  refine toCLM_injective ?_
  rw [toCLM_mkRankOne, toCLM_zero]
  ext z
  simp

/-- **Joint continuity of `(y, x) ↦ |x⟩⟨y|` for the trace norm.**  The difference splits as
`|g⟩⟨f − y| + |g − x⟩⟨y|`, and `norm_mkRankOne_le` bounds each piece. -/
theorem tendsto_mkRankOne {ι : Type*} {l : Filter ι} {f g : ι → H} {y x : H}
    (hf : Tendsto f l (𝓝 y)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun n => mkRankOne (f n) (g n)) l (𝓝 (mkRankOne y x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsplit : ∀ n, mkRankOne (f n) (g n) - mkRankOne y x
      = mkRankOne (f n - y) (g n) + mkRankOne y (g n - x) := by
    intro n
    rw [mkRankOne_sub_left, mkRankOne_sub_right]
    abel
  have hbound : ∀ n, ‖mkRankOne (f n) (g n) - mkRankOne y x‖
      ≤ ‖f n - y‖ * ‖g n‖ + ‖y‖ * ‖g n - x‖ := by
    intro n
    rw [hsplit n]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_mkRankOne_le _ _) (norm_mkRankOne_le _ _))
  have h1 : Tendsto (fun n => ‖f n - y‖ * ‖g n‖) l (𝓝 (‖(0 : H)‖ * ‖x‖)) :=
    ((tendsto_sub_nhds_zero_iff.mpr hf).norm).mul hg.norm
  have h2 : Tendsto (fun n => ‖y‖ * ‖g n - x‖) l (𝓝 (‖y‖ * ‖(0 : H)‖)) :=
    tendsto_const_nhds.mul (tendsto_sub_nhds_zero_iff.mpr hg).norm
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  simpa using h1.add h2

end TraceClassOp
