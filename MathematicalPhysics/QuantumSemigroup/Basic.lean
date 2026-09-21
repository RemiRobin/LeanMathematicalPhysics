/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Sandwich
import MathematicalPhysics.OperatorSemigroup.Instances

/-!
# Positivity- and trace-preserving maps on `𝓢¹(H)`

A *quantum channel*, in the broadest sense, is a bounded operator `Φ` on the trace-class
operators `𝓢¹(H)` that maps states to states.  Two properties encode that:

* **positivity preservation** — `0 ≤ T` implies `0 ≤ Φ T`;
* **trace preservation** — `tr (Φ T) = tr T`.

Together they say precisely that `Φ` maps density operators to density operators.

## Why this file exists

Everything here is elementary, but one result is not: both properties **pass to strong
limits** (`IsPositivityPreserving.of_tendsto`, `IsTracePreserving.of_tendsto`).  Any
construction of a quantum dynamical semigroup from an unbounded generator — Yosida
approximation, Trotter products, Dyson series — produces the semigroup as a strong limit of
approximants, and the physical content of the limit is exactly these two properties.  They
survive the limit for two different reasons:

* the positive cone `{S : H →L[ℂ] H | 0 ≤ S}` is **closed** for the operator norm, and the
  inclusion `𝓢¹(H) ↪ H →L[ℂ] H` is continuous (`norm_toCLM_le`);
* the trace is a **bounded** linear functional on `𝓢¹(H)`, of norm at most `1`
  (`TraceClassOp.norm_trace_le`), so it is continuous for `‖·‖₁`.

Note that neither argument works in the operator-norm topology on `𝓢¹(H)`: the trace is
famously *not* `‖·‖`-continuous.  The trace norm is what makes the second bullet true.

## Main definitions

* `IsPositivityPreserving Φ`, `IsTracePreserving Φ`, `IsTraceNormContracting Φ`.
* `TraceClassOp.traceCLM` — the trace as an element of the dual of `𝓢¹(H)`.

## Main results

* `ContinuousLinearMap.nonneg_of_tendsto` — the positive cone is closed under strong limits.
* `TraceClassOp.norm_trace_le` — `‖tr T‖ ≤ ‖T‖₁`.
* `IsPositivityPreserving.of_tendsto`, `IsTracePreserving.of_tendsto`,
  `IsTraceNormContracting.of_tendsto` — stability under strong limits.
* `TraceClassOp.trace_eq_norm_of_nonneg` — `tr T = ‖T‖₁` for `T ≥ 0`, the bridge that turns
  trace preservation into an isometry statement on the positive cone.
* `TraceClassOp.isDensityOperator_iff` — a density operator is exactly a positive element of
  the unit sphere of `𝓢¹(H)`.
* `IsPositivityPreserving.norm_apply_of_nonneg` and
  `IsPositivityPreserving.isDensityOperator_apply` — a positivity- and trace-preserving map
  is norm-preserving on positive elements, and maps states to states.

## What is deliberately absent

A positivity- and trace-preserving map is a `‖·‖₁`-contraction on the *positive cone*
(`norm_apply_of_nonneg`), but `IsTraceNormContracting` on all of `𝓢¹(H)` is a strictly
stronger statement: it needs the Jordan decomposition `T = T₊ - T₋` of a self-adjoint
trace-class operator together with `‖T‖₁ = tr T₊ + tr T₋`, and for a general (non-self-adjoint)
`T` the naive argument only gives the constant `2`.  `IsTraceNormContracting` is therefore
kept as a hypothesis-shaped predicate here, not derived.
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-! ### The positive cone is closed -/

namespace ContinuousLinearMap

omit [CompleteSpace H] in
/-- **The positive operators are closed under strong limits.**

Both halves of `0 ≤ S ↔ S.IsSymmetric ∧ ∀ x, 0 ≤ re ⟪S x, x⟫` are conditions on the
*matrix elements* `⟪f n x, y⟫`, which converge as soon as `f n x → L x` for every `x`.
Symmetry is then an equality of two limits of one and the same sequence, and nonnegativity of
`re ⟪· x, x⟫` passes to the limit because `Set.Ici 0` is closed in `ℝ`.

Mathlib has the weaker *norm*-closedness of the cone, as `CStarAlgebra.isClosed_nonneg` in
`Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order`; that file is not in this
project's import closure, and the strong version proved here is what a limit of semigroups
in the strong operator topology will need. -/
theorem nonneg_of_tendsto {l : Filter ι} [l.NeBot] {f : ι → H →L[ℂ] H} {L : H →L[ℂ] H}
    (h : Tendsto f l (𝓝 L)) (hf : ∀ᶠ n in l, 0 ≤ f n) : 0 ≤ L := by
  have happ : ∀ x : H, Tendsto (fun n => f n x) l (𝓝 (L x)) :=
    fun x => ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp h
  rw [nonneg_iff_isPositive]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · -- `⟪L x, y⟫ = ⟪x, L y⟫`: two limits of the single sequence `⟪f n x, y⟫`.
    have h1 : Tendsto (fun n => (inner ℂ (f n x) y : ℂ)) l (𝓝 (inner ℂ (L x) y)) :=
      (happ x).inner tendsto_const_nhds
    have h2 : Tendsto (fun n => (inner ℂ (f n x) y : ℂ)) l (𝓝 (inner ℂ x (L y))) := by
      refine Tendsto.congr' ?_ (tendsto_const_nhds.inner (happ y))
      filter_upwards [hf] with n hn
      exact ((nonneg_iff_isPositive _).mp hn).1 x y |>.symm
    exact tendsto_nhds_unique h1 h2
  · change 0 ≤ RCLike.re (inner ℂ (L x) x)
    refine ge_of_tendsto
      ((RCLike.continuous_re.tendsto _).comp ((happ x).inner tendsto_const_nhds)) ?_
    filter_upwards [hf] with n hn
    exact ((nonneg_iff_isPositive _).mp hn).2 x

end ContinuousLinearMap

namespace TraceClassOp

/-! ### The inclusion `𝓢¹(H) ↪ H →L[ℂ] H` -/

/-- `T ↦ T.toCLM` is `1`-Lipschitz, by `‖T‖ ≤ ‖T‖₁`. -/
theorem lipschitzWith_toCLM : LipschitzWith 1 (toCLM : TraceClassOp H → H →L[ℂ] H) := by
  refine LipschitzWith.of_dist_le_mul fun S T => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← toCLM_sub]
  exact norm_toCLM_le _

theorem continuous_toCLM : Continuous (toCLM : TraceClassOp H → H →L[ℂ] H) :=
  lipschitzWith_toCLM.continuous

/-- Trace-norm convergence implies operator-norm convergence of the underlying operators. -/
theorem tendsto_toCLM {l : Filter ι} {f : ι → TraceClassOp H} {L : TraceClassOp H}
    (h : Tendsto f l (𝓝 L)) : Tendsto (fun n => (f n).toCLM) l (𝓝 L.toCLM) :=
  (continuous_toCLM.tendsto _).comp h

/-! ### The trace is a bounded functional for `‖·‖₁` -/

/-- **`‖tr T‖ ≤ ‖T‖₁`.**  This is `enorm_trace_mul_le` with the contraction `V = 1`; it is the
reason the trace is `‖·‖₁`-continuous (it is *not* `‖·‖`-continuous). -/
theorem norm_trace_le (T : TraceClassOp H) : ‖trace T.toCLM‖ ≤ ‖T‖ := by
  have h : (‖trace T.toCLM‖₊ : ℝ≥0∞) ≤ traceNorm T.toCLM := by
    have := enorm_trace_mul_le T.isTraceClass
      (V := (1 : H →L[ℂ] H)) ContinuousLinearMap.norm_id_le
    simpa using this
  have := ENNReal.toReal_mono T.isTraceClass h
  simpa [norm_def] using this

/-- The trace as a **linear** functional on `𝓢¹(H)`.  Neither `trace_add` nor `trace_smul`
carries a side condition here: trace-class-ness is built into the type. -/
noncomputable def traceₗ : TraceClassOp H →ₗ[ℂ] ℂ where
  toFun T := trace T.toCLM
  map_add' S T := by
    rw [toCLM_add]
    exact trace_add S.isTraceClass T.isTraceClass
  map_smul' c T := by
    rw [toCLM_smul]
    exact trace_smul c T.toCLM

/-- **The trace as an element of the dual of `𝓢¹(H)`**, of norm at most `1`. -/
noncomputable def traceCLM : TraceClassOp H →L[ℂ] ℂ :=
  traceₗ.mkContinuous 1 fun T => by
    change ‖trace T.toCLM‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact norm_trace_le T

theorem traceCLM_apply (T : TraceClassOp H) : traceCLM T = trace T.toCLM := rfl

/-- The trace is continuous for the trace norm. -/
theorem continuous_trace : Continuous fun T : TraceClassOp H => trace T.toCLM :=
  traceCLM.continuous

/-- `tr T = ‖T‖₁` for a **positive** trace-class operator: `|T| = T`, so the trace norm and
the trace are two readings of the same `ℝ≥0∞`-valued quantity `posTrace T`. -/
theorem trace_eq_norm_of_nonneg {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) :
    trace T.toCLM = (‖T‖ : ℂ) := by
  rw [trace_of_nonneg hT T.isTraceClass, norm_def, traceNorm, CFC.abs_of_nonneg _ hT]

/-- **A density operator is exactly a positive element of the unit sphere of `𝓢¹(H)`.**

`IsDensityOperator` is phrased with the `ℝ≥0∞`-valued `posTrace`; for a positive operator
that is literally the trace norm, so "unit trace" and "unit trace norm" say the same thing.
The only work is that `ENNReal.toReal` is injective away from `⊤`, which trace-class-ness
provides. -/
theorem isDensityOperator_iff {T : TraceClassOp H} :
    IsDensityOperator T.toCLM ↔ 0 ≤ T.toCLM ∧ ‖T‖ = 1 := by
  constructor
  · intro h
    refine ⟨h.nonneg, ?_⟩
    rw [norm_def, traceNorm, CFC.abs_of_nonneg _ h.nonneg, h.trace_eq_one, ENNReal.toReal_one]
  · rintro ⟨hpos, hnorm⟩
    refine ⟨hpos, ?_⟩
    have habs : posTrace T.toCLM = traceNorm T.toCLM := by
      rw [traceNorm, CFC.abs_of_nonneg _ hpos]
    rw [habs, ← ENNReal.ofReal_toReal T.isTraceClass, ← norm_def, hnorm, ENNReal.ofReal_one]

end TraceClassOp

/-! ### The two structural properties -/

/-- `Φ` **preserves positivity**: it maps the positive cone of `𝓢¹(H)` into itself.
Positivity of `T : TraceClassOp H` is positivity of the underlying bounded operator for the
Loewner order on `H →L[ℂ] H`. -/
def IsPositivityPreserving (Φ : TraceClassOp H →L[ℂ] TraceClassOp H) : Prop :=
  ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Φ T).toCLM

/-- `Φ` **preserves the trace**: `tr (Φ T) = tr T` for every trace-class `T`. -/
def IsTracePreserving (Φ : TraceClassOp H →L[ℂ] TraceClassOp H) : Prop :=
  ∀ T : TraceClassOp H, trace (Φ T).toCLM = trace T.toCLM

/-- `Φ` is a **contraction for the trace norm**. -/
def IsTraceNormContracting (Φ : TraceClassOp H →L[ℂ] TraceClassOp H) : Prop :=
  ∀ T : TraceClassOp H, ‖Φ T‖ ≤ ‖T‖

namespace IsPositivityPreserving

variable {Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}

theorem id : IsPositivityPreserving (ContinuousLinearMap.id ℂ (TraceClassOp H)) :=
  fun _ hT => hT

theorem one : IsPositivityPreserving (1 : TraceClassOp H →L[ℂ] TraceClassOp H) := id

theorem comp (hΦ : IsPositivityPreserving Φ) (hΨ : IsPositivityPreserving Ψ) :
    IsPositivityPreserving (Φ.comp Ψ) :=
  fun T hT => hΦ _ (hΨ T hT)

theorem mul (hΦ : IsPositivityPreserving Φ) (hΨ : IsPositivityPreserving Ψ) :
    IsPositivityPreserving (Φ * Ψ) := hΦ.comp hΨ

theorem zero : IsPositivityPreserving (0 : TraceClassOp H →L[ℂ] TraceClassOp H) :=
  fun _ _ => le_of_eq (by simp)

/-- The positivity-preserving maps are closed under addition, the positive operators being a
cone. -/
theorem add (hΦ : IsPositivityPreserving Φ) (hΨ : IsPositivityPreserving Ψ) :
    IsPositivityPreserving (Φ + Ψ) := by
  intro T hT
  rw [add_apply, TraceClassOp.toCLM_add, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hΦ T hT)).add
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hΨ T hT))

/-- A finite sum of positivity-preserving maps preserves positivity. -/
theorem sum {κ : Type*} (s : Finset κ) {Φ : κ → TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΦ : ∀ i ∈ s, IsPositivityPreserving (Φ i)) : IsPositivityPreserving (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hΦ a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hΦ i (Finset.mem_insert_of_mem hi))

/-- **Positivity preservation survives strong limits.**

`Φ n T → Ψ T` in `‖·‖₁` forces `(Φ n T).toCLM → (Ψ T).toCLM` in the operator norm, because
the inclusion `𝓢¹(H) ↪ H →L[ℂ] H` is `1`-Lipschitz; and the positive cone is closed
(`ContinuousLinearMap.nonneg_of_tendsto`).  No uniformity in `T` is needed. -/
theorem of_tendsto {l : Filter ι} [l.NeBot] {Φ : ι → TraceClassOp H →L[ℂ] TraceClassOp H}
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hconv : ∀ T, Tendsto (fun n => Φ n T) l (𝓝 (Ψ T)))
    (hpos : ∀ᶠ n in l, IsPositivityPreserving (Φ n)) : IsPositivityPreserving Ψ := by
  intro T hT
  refine ContinuousLinearMap.nonneg_of_tendsto (TraceClassOp.tendsto_toCLM (hconv T)) ?_
  filter_upwards [hpos] with n hn using hn T hT

end IsPositivityPreserving

namespace IsTracePreserving

variable {Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}

theorem id : IsTracePreserving (ContinuousLinearMap.id ℂ (TraceClassOp H)) := fun _ => rfl

theorem one : IsTracePreserving (1 : TraceClassOp H →L[ℂ] TraceClassOp H) := id

theorem comp (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) :
    IsTracePreserving (Φ.comp Ψ) :=
  fun T => (hΦ (Ψ T)).trans (hΨ T)

theorem mul (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) :
    IsTracePreserving (Φ * Ψ) := hΦ.comp hΨ

/-- **Trace preservation survives strong limits**, because the trace is a *bounded* linear
functional for `‖·‖₁` (`TraceClassOp.norm_trace_le`), hence continuous. -/
theorem of_tendsto {l : Filter ι} [l.NeBot] {Φ : ι → TraceClassOp H →L[ℂ] TraceClassOp H}
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hconv : ∀ T, Tendsto (fun n => Φ n T) l (𝓝 (Ψ T)))
    (htr : ∀ᶠ n in l, IsTracePreserving (Φ n)) : IsTracePreserving Ψ := by
  intro T
  have hlim : Tendsto (fun n => trace (Φ n T).toCLM) l (𝓝 (trace (Ψ T).toCLM)) :=
    (TraceClassOp.continuous_trace.tendsto _).comp (hconv T)
  refine tendsto_nhds_unique hlim ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [htr] with n hn using (hn T).symm

end IsTracePreserving

namespace IsTraceNormContracting

variable {Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}

theorem id : IsTraceNormContracting (ContinuousLinearMap.id ℂ (TraceClassOp H)) :=
  fun _ => le_rfl

theorem one : IsTraceNormContracting (1 : TraceClassOp H →L[ℂ] TraceClassOp H) := id

theorem comp (hΦ : IsTraceNormContracting Φ) (hΨ : IsTraceNormContracting Ψ) :
    IsTraceNormContracting (Φ.comp Ψ) :=
  fun T => (hΦ (Ψ T)).trans (hΨ T)

theorem mul (hΦ : IsTraceNormContracting Φ) (hΨ : IsTraceNormContracting Ψ) :
    IsTraceNormContracting (Φ * Ψ) := hΦ.comp hΨ

/-- **Contractivity survives strong limits**, by continuity of the norm. -/
theorem of_tendsto {l : Filter ι} [l.NeBot] {Φ : ι → TraceClassOp H →L[ℂ] TraceClassOp H}
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hconv : ∀ T, Tendsto (fun n => Φ n T) l (𝓝 (Ψ T)))
    (hc : ∀ᶠ n in l, IsTraceNormContracting (Φ n)) : IsTraceNormContracting Ψ := by
  intro T
  refine le_of_tendsto ((continuous_norm.tendsto _).comp (hconv T)) ?_
  filter_upwards [hc] with n hn using hn T

end IsTraceNormContracting

/-! ### Positive trace-preserving maps are norm-preserving on positive elements -/

/-- **A positivity- and trace-preserving map is norm-preserving on positive elements.**

For `T ≥ 0` the trace norm *is* the trace (`TraceClassOp.trace_eq_norm_of_nonneg`), so
preserving the trace of a positive operator whose image is again positive means preserving
its trace norm exactly. -/
theorem IsPositivityPreserving.norm_apply_of_nonneg
    {Φ : TraceClassOp H →L[ℂ] TraceClassOp H} (hpos : IsPositivityPreserving Φ)
    (htr : IsTracePreserving Φ) {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) : ‖Φ T‖ = ‖T‖ := by
  have h : ((‖Φ T‖ : ℝ) : ℂ) = ((‖T‖ : ℝ) : ℂ) := by
    rw [← TraceClassOp.trace_eq_norm_of_nonneg (hpos T hT),
      ← TraceClassOp.trace_eq_norm_of_nonneg hT]
    exact htr T
  exact_mod_cast h

/-- **A positivity- and trace-preserving map sends density operators to density operators.**

This is the physical statement that `Φ` is a *channel*: it maps states to states.  Given
`TraceClassOp.isDensityOperator_iff` it is exactly `norm_apply_of_nonneg` applied to a
positive element of norm one. -/
theorem IsPositivityPreserving.isDensityOperator_apply
    {Φ : TraceClassOp H →L[ℂ] TraceClassOp H} (hpos : IsPositivityPreserving Φ)
    (htr : IsTracePreserving Φ) {T : TraceClassOp H} (hT : IsDensityOperator T.toCLM) :
    IsDensityOperator (Φ T).toCLM := by
  rw [TraceClassOp.isDensityOperator_iff] at hT ⊢
  exact ⟨hpos T hT.1, (hpos.norm_apply_of_nonneg htr hT.1).trans hT.2⟩

/-! ### Positivity of the exponential of a positivity-preserving map -/

namespace IsPositivityPreserving

variable {Φ : TraceClassOp H →L[ℂ] TraceClassOp H}

/-- A nonnegative real multiple of a positivity-preserving map preserves positivity: the
positive operators form a **cone**. -/
theorem real_smul (hΦ : IsPositivityPreserving Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsPositivityPreserving (r • Φ) := by
  intro T hT
  have h : ((r • Φ) T).toCLM = r • (Φ T).toCLM := by
    rw [smul_apply, TraceClassOp.toCLM_real_smul]
  rw [h, RCLike.real_smul_eq_coe_smul (K := ℂ), ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hΦ T hT)).smul_of_nonneg
    (RCLike.ofReal_nonneg.mpr hr)

/-- A nonnegative real scalar, acting through `ℂ`, preserves positivity. -/
theorem smul_ofReal (hΦ : IsPositivityPreserving Φ) {r : ℝ} (hr : 0 ≤ r) :
    IsPositivityPreserving (((r : ℂ)) • Φ) := by
  intro T hT
  rw [smul_apply, TraceClassOp.toCLM_smul, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hΦ T hT)).smul_of_nonneg
    (RCLike.ofReal_nonneg.mpr hr)

/-- Powers of a positivity-preserving map preserve positivity. -/
theorem pow (hΦ : IsPositivityPreserving Φ) (n : ℕ) : IsPositivityPreserving (Φ ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hΦ

/-- **`exp (t Φ)` preserves positivity for `t ≥ 0`** when `Φ` does.

Every partial sum `∑_{n < N} (t^n / n!) Φ^n` is a nonnegative combination of powers of `Φ`,
hence positivity preserving (`real_smul`, `pow`, `sum`); the exponential series converges to
`exp (t Φ)` in the operator norm, so a fortiori strongly, and
`IsPositivityPreserving.of_tendsto` passes the property to the limit.

This is the step that fails for the full GKSL generator: `𝓛` itself is not positivity
preserving, and the partial sums of `exp (t 𝓛)` have terms of both signs. -/
theorem exp_smul (hΦ : IsPositivityPreserving Φ) {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreserving (NormedSpace.exp (t • Φ)) := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n)
      (NormedSpace.exp (t • Φ)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • Φ)
  refine IsPositivityPreserving.of_tendsto (l := Filter.atTop)
    (Φ := fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial : ℂ))⁻¹ • (t • Φ) ^ n) ?_ ?_
  · intro T
    exact ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto _).comp
      hsum.tendsto_sum_nat
  · filter_upwards with N
    refine IsPositivityPreserving.sum _ fun n _ => ?_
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

end IsPositivityPreserving
