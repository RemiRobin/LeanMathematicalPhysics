/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.QuantumSemigroup.GKSL
import MathematicalPhysics.QuantumSemigroup.Markov
import MathematicalPhysics.TraceClass.Approx
import MathematicalPhysics.OperatorSemigroup.Dissipative

/-!
# The implemented semigroup `x ↦ P t x (P t)⋆`

Given a `C₀`-semigroup `P` on a Hilbert space `H`, conjugation by it,

`Φ t : x ↦ P t · x · (P t)⋆`,

is a `C₀`-semigroup on the trace class `𝓢¹(H)`.  This is the Schrödinger-picture evolution
of a density operator under a (possibly non-unitary) dynamics on vectors: for unitary `P` it
is the von Neumann equation, and for a contraction semigroup it is the "no-jump" part of an
open-system evolution.  It is step 2 of Lemma 3.2 of Gondolf–Möbus–Rouzé,
*Energy preserving evolutions over Bosonic systems* (arXiv:2307.13801), but there is nothing
bosonic about it.

## The one piece of analysis

Everything except strong continuity is formal: `TraceClassOp.sandwich_comp` turns the
semigroup law of `P` into the semigroup law of `Φ`, and `norm_sandwich_le` turns `‖P t‖` into
`‖Φ t‖ ≤ ‖P t‖²`.

Strong continuity is the `ε/3` argument.  On a rank-one element it is elementary,
`P t |u⟩⟨v| (P t)⋆ = |P t u⟩⟨P t v|` and

`‖ |P t u⟩⟨P t v| − |u⟩⟨v| ‖₁ ≤ ‖P t v‖ ‖P t u − u‖ + ‖u‖ ‖P t v − v‖ → 0`,

using `‖ |x⟩⟨y| ‖₁ ≤ ‖y‖ ‖x‖`.  The rank-one elements span a dense subspace
(`dense_of_forall_rankOne_mem`), the good elements form a submodule (`implementedCont`), and
the uniform bound `‖Φ t‖ ≤ C²` on `[0, 1]` (`C0Semigroup.exists_bound_Icc`) closes it.

Density of the matrix units is only available in this development for a Hilbert basis indexed
by `ℕ`, so `implemented` carries such a basis as an argument.  It is used *only* in the proof
of strong continuity: the underlying family of operators `implementedFamily` is
basis-independent, and so is the semigroup (`implemented_eq`).

## Main definitions

* `TraceClassOp.mkRankOne y x` — `|x⟩⟨y|` as an element of `𝓢¹(H)`, for arbitrary vectors
  (`rankOneTC` needs a unit bra vector).
* `C0Semigroup.implementedFamily P t` — the family `x ↦ P t x (P t)⋆`.
* `C0Semigroup.implemented P b` — the same, bundled as a `C₀`-semigroup on `𝓢¹(H)`.
* `C0Semigroup.implementedMarkov` — a `QuantumMarkovSemigroup`, when every `P t` is an
  isometry.

## Main results

* `traceNorm_rankOne_le`, `TraceClassOp.norm_mkRankOne_le` — `‖ |x⟩⟨y| ‖₁ ≤ ‖y‖ ‖x‖`.
* `TraceClassOp.tendsto_mkRankOne` — `(y, x) ↦ |x⟩⟨y|` is jointly continuous.
* `C0Semigroup.tendsto_implementedFamily` — strong continuity.
* `C0Semigroup.isPositivityPreserving_implemented`,
  `C0Semigroup.isTraceNormContracting_implemented`,
  `C0Semigroup.isQuasiContraction_implemented` — `Φ t` preserves positivity, contracts the
  trace norm when `P` is a contraction semigroup, and is a `2ω`-quasi-contraction when `P` is
  an `ω`-quasi-contraction.
* `C0Semigroup.trace_implementedFamily_apply` and
  `C0Semigroup.isTracePreserving_implementedFamily` — `tr (P t x (P t)⋆) = tr ((P t)⋆ P t x)`,
  which equals `tr x` exactly under the isometry hypothesis; trace preservation is **false**
  for a general contraction semigroup.
* `C0Semigroup.hasGeneratorAt_implemented` — the product rule
  `A |u⟩⟨v| + |u⟩⟨v| A⋆ = |A u⟩⟨v| + |u⟩⟨A v|` on the domain of the generator.

## Where the helpers belong

`rankOne_real_smul_left`, `rankOne_zero_left`, `traceNorm_rankOne_le` and the whole
`TraceClassOp.mkRankOne` API are statements about the trace class alone and belong in
`MathematicalPhysics.TraceClass.Banach`, next to `traceNorm_rankOne_self` and `rankOneTC`;
they are kept here only to avoid editing that file.
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

/-! ### The implemented family -/

namespace C0Semigroup

variable (P : C0Semigroup ℂ H)

/-- **The implemented family** `Φ t : x ↦ P t x (P t)⋆` on the trace class. -/
noncomputable def implementedFamily (t : ℝ) : TraceClassOp H →L[ℂ] TraceClassOp H :=
  TraceClassOp.sandwich (P t) (star (P t))

theorem implementedFamily_eq_sandwich (t : ℝ) :
    P.implementedFamily t = TraceClassOp.sandwich (P t) (star (P t)) := rfl

@[simp] theorem toCLM_implementedFamily (t : ℝ) (x : TraceClassOp H) :
    (P.implementedFamily t x).toCLM = P t * x.toCLM * star (P t) := rfl

@[simp] theorem implementedFamily_zero : P.implementedFamily 0 = 1 := by
  rw [implementedFamily, P.map_zero, star_one, TraceClassOp.sandwich_one]
  rfl

theorem implementedFamily_of_neg {t : ℝ} (ht : t < 0) : P.implementedFamily t = 1 := by
  rw [implementedFamily, P.map_neg ht, star_one, TraceClassOp.sandwich_one]
  rfl

/-- **The semigroup law.**  `sandwich_comp` reverses the right slot, which is exactly what
`star_mul` produces from `P (s + t) = P s P t`. -/
theorem implementedFamily_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.implementedFamily (s + t) = (P.implementedFamily s).comp (P.implementedFamily t) := by
  rw [implementedFamily, implementedFamily, implementedFamily, P.map_add_mul hs ht, star_mul]
  exact (TraceClassOp.sandwich_comp _ _ _ _).symm

/-- **`‖Φ t‖ ≤ ‖P t‖²`**: `‖x ↦ V x R‖ ≤ ‖V‖ ‖R‖` with `R = V⋆`. -/
theorem norm_implementedFamily_le (t : ℝ) : ‖P.implementedFamily t‖ ≤ ‖P t‖ ^ 2 := by
  refine (TraceClassOp.norm_sandwich_le _ _).trans ?_
  rw [norm_star, sq]

theorem norm_implementedFamily_apply_le (t : ℝ) (x : TraceClassOp H) :
    ‖P.implementedFamily t x‖ ≤ ‖P t‖ ^ 2 * ‖x‖ := by
  refine (TraceClassOp.norm_sandwich_apply_le _ _ x).trans ?_
  rw [norm_star, sq]

/-- **`P t |u⟩⟨v| (P t)⋆ = |P t u⟩⟨P t v|`.**  Both slots are moved by `P t`; the bra slot
because `⟪v, (P t)⋆ z⟫ = ⟪P t v, z⟫`. -/
theorem implementedFamily_mkRankOne (t : ℝ) (v u : H) :
    P.implementedFamily t (TraceClassOp.mkRankOne v u)
      = TraceClassOp.mkRankOne (P t v) (P t u) := by
  refine TraceClassOp.toCLM_injective ?_
  rw [toCLM_implementedFamily, TraceClassOp.toCLM_mkRankOne, TraceClassOp.toCLM_mkRankOne]
  ext z
  simp only [mul_apply_eq_comp, rankOne_apply, map_smul, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right]

end C0Semigroup

/-! ### Strong continuity -/

namespace C0Semigroup

variable (P : C0Semigroup ℂ H)

/-- **The rank-one orbits are continuous at `0`.**  This is the whole analytic content:
`|P t u⟩⟨P t v| → |u⟩⟨v|` in trace norm because `P t u → u` and `P t v → v` in `H`, and
`‖ |x⟩⟨y| ‖₁ ≤ ‖y‖ ‖x‖`. -/
theorem tendsto_implementedFamily_mkRankOne (v u : H) :
    Tendsto (fun t => P.implementedFamily t (TraceClassOp.mkRankOne v u)) (𝓝[≥] (0 : ℝ))
      (𝓝 (TraceClassOp.mkRankOne v u)) :=
  Tendsto.congr (fun t => (P.implementedFamily_mkRankOne t v u).symm)
    (TraceClassOp.tendsto_mkRankOne (P.tendsto_zero v) (P.tendsto_zero u))

/-- The elements of `𝓢¹(H)` whose implemented orbit is continuous at `0`.  It is a submodule
because `Φ t` is linear and limits are; it is dense because it contains the matrix units; and
it is closed because `‖Φ t‖` is bounded near `0`. -/
noncomputable def implementedCont : Submodule ℂ (TraceClassOp H) where
  carrier := {x | Tendsto (fun t => P.implementedFamily t x) (𝓝[≥] (0 : ℝ)) (𝓝 x)}
  zero_mem' := by
    change Tendsto (fun t => P.implementedFamily t 0) (𝓝[≥] (0 : ℝ)) (𝓝 0)
    simp
  add_mem' := by
    intro a c ha hc
    change Tendsto (fun t => P.implementedFamily t (a + c)) (𝓝[≥] (0 : ℝ)) (𝓝 (a + c))
    exact (ha.add hc).congr fun t => (_root_.map_add (P.implementedFamily t) a c).symm
  smul_mem' := by
    intro c a ha
    change Tendsto (fun t => P.implementedFamily t (c • a)) (𝓝[≥] (0 : ℝ)) (𝓝 (c • a))
    exact (ha.const_smul c).congr fun t => (map_smul (P.implementedFamily t) c a).symm

theorem mem_implementedCont {x : TraceClassOp H} :
    x ∈ P.implementedCont ↔
      Tendsto (fun t => P.implementedFamily t x) (𝓝[≥] (0 : ℝ)) (𝓝 x) := Iff.rfl

/-- The matrix units lie in `implementedCont`, so it is dense. -/
theorem dense_implementedCont (b : HilbertBasis ℕ ℂ H) :
    Dense (P.implementedCont : Set (TraceClassOp H)) := by
  refine dense_of_forall_rankOne_mem b fun m n y hy => ?_
  have hyeq : y = TraceClassOp.mkRankOne (b n) (b m) :=
    TraceClassOp.toCLM_injective (by rw [hy, TraceClassOp.toCLM_mkRankOne])
  rw [hyeq, mem_implementedCont]
  exact P.tendsto_implementedFamily_mkRankOne _ _

/-- **The implemented family is strongly continuous at `0`.**

The `ε/3` argument: `Φ t` is uniformly bounded by `C²` on `[0, 1]` (`exists_bound_Icc`), the
orbit of a matrix unit is continuous, and the matrix units span a dense subspace
(`dense_of_forall_rankOne_mem`). -/
theorem tendsto_implementedFamily (b : HilbertBasis ℕ ℂ H) (x : TraceClassOp H) :
    Tendsto (fun t => P.implementedFamily t x) (𝓝[≥] (0 : ℝ)) (𝓝 x) := by
  obtain ⟨C, hC0, hC⟩ := P.exists_bound_Icc 1
  set K : ℝ := C ^ 2 + 1 with hKdef
  have hK1 : (1 : ℝ) ≤ K := by nlinarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hunif : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : TraceClassOp H,
      ‖P.implementedFamily t z‖ ≤ C ^ 2 * ‖z‖ := by
    intro t ht z
    refine (P.norm_implementedFamily_apply_le t z).trans ?_
    have h2 : ‖P t‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg (P t), hC t ht]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg z)
  have hdense := P.dense_implementedCont b
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hyA, hxy⟩ :=
    Metric.mem_closure_iff.mp (hdense x) (ε / (3 * K)) (by positivity)
  have hd : ‖x - y‖ < ε / (3 * K) := by rwa [← dist_eq_norm]
  have hd0 : (0 : ℝ) ≤ ‖x - y‖ := norm_nonneg _
  have hev1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht2
    exact ⟨ht, le_of_lt ht2⟩
  have hev2 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), dist (P.implementedFamily t y) y < ε / 3 :=
    (Metric.tendsto_nhds.mp ((P.mem_implementedCont).mp hyA)) (ε / 3) (by positivity)
  filter_upwards [hev1, hev2] with t ht hty
  have hsplit : P.implementedFamily t x - x
      = (P.implementedFamily t x - P.implementedFamily t y)
        + (P.implementedFamily t y - y) + (y - x) := by abel
  have e : P.implementedFamily t (x - y)
      = P.implementedFamily t x - P.implementedFamily t y := by simp
  have hstep : dist (P.implementedFamily t x) x
      ≤ C ^ 2 * ‖x - y‖ + dist (P.implementedFamily t y) y + ‖x - y‖ := by
    rw [dist_eq_norm, dist_eq_norm, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ le_rfl)) ?_)
    · rw [← e]
      exact hunif t ht _
    · rw [norm_sub_rev]
  have hlt : K * ‖x - y‖ < ε / 3 := by
    have h := mul_lt_mul_of_pos_left hd hKpos
    rwa [show K * (ε / (3 * K)) = ε / 3 by field_simp] at h
  have hle1 : C ^ 2 * ‖x - y‖ ≤ K * ‖x - y‖ := by nlinarith
  have hle2 : ‖x - y‖ ≤ K * ‖x - y‖ := by nlinarith
  linarith

end C0Semigroup

/-! ### The implemented semigroup -/

namespace C0Semigroup

variable (P : C0Semigroup ℂ H)

/-- **The implemented semigroup** `Φ t x = P t x (P t)⋆` on `𝓢¹(H)`.

The Hilbert basis is used only to prove strong continuity (through the density of the matrix
units in `𝓢¹(H)`); the underlying family of operators does not depend on it, and neither does
the semigroup, by `implemented_eq`. -/
noncomputable def implemented (b : HilbertBasis ℕ ℂ H) : C0Semigroup ℂ (TraceClassOp H) where
  toFun := P.implementedFamily
  map_zero' := P.implementedFamily_zero
  map_add' _ _ hs ht := P.implementedFamily_add hs ht
  tendsto_zero' x := P.tendsto_implementedFamily b x
  map_neg' _ ht := P.implementedFamily_of_neg ht

@[simp] theorem implemented_apply (b : HilbertBasis ℕ ℂ H) (t : ℝ) :
    P.implemented b t = P.implementedFamily t := rfl

/-- The implemented semigroup does not depend on the basis used to prove its continuity. -/
theorem implemented_eq (b b' : HilbertBasis ℕ ℂ H) : P.implemented b = P.implemented b' := by
  ext t _
  rfl

theorem implemented_apply_mkRankOne (b : HilbertBasis ℕ ℂ H) (t : ℝ) (v u : H) :
    P.implemented b t (TraceClassOp.mkRankOne v u)
      = TraceClassOp.mkRankOne (P t v) (P t u) := P.implementedFamily_mkRankOne t v u

/-! ### Positivity, contractivity, and the trace -/

/-- **`Φ t` preserves positivity**: it is the conjugation `x ↦ A x A⋆` with `A = P t`. -/
theorem isPositivityPreserving_implementedFamily (t : ℝ) :
    IsPositivityPreserving (P.implementedFamily t) :=
  TraceClassOp.isPositivityPreserving_sandwich_star (P t)

theorem isPositivityPreserving_implemented (b : HilbertBasis ℕ ℂ H) (t : ℝ) :
    IsPositivityPreserving (P.implemented b t) :=
  P.isPositivityPreserving_implementedFamily t

theorem norm_implemented_le (b : HilbertBasis ℕ ℂ H) (t : ℝ) :
    ‖P.implemented b t‖ ≤ ‖P t‖ ^ 2 := P.norm_implementedFamily_le t

/-- **A contraction semigroup implements a trace-norm contraction**: `‖Φ t‖ ≤ ‖P t‖² ≤ 1`. -/
theorem isTraceNormContracting_implementedFamily (hP : P.IsContraction) {t : ℝ} (ht : 0 ≤ t) :
    IsTraceNormContracting (P.implementedFamily t) := by
  intro x
  refine (P.norm_implementedFamily_apply_le t x).trans ?_
  have h : ‖P t‖ ≤ 1 := by simpa using hP t ht
  have h2 : ‖P t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (P t)]
  nlinarith [norm_nonneg x]

theorem isTraceNormContracting_implemented (b : HilbertBasis ℕ ℂ H) (hP : P.IsContraction)
    {t : ℝ} (ht : 0 ≤ t) : IsTraceNormContracting (P.implemented b t) :=
  P.isTraceNormContracting_implementedFamily hP ht

/-- **A quasi-contraction of type `ω` implements one of type `2ω`**: the two factors `P t`
and `(P t)⋆` each contribute `exp (ω t)`. -/
theorem isQuasiContraction_implemented (b : HilbertBasis ℕ ℂ H) {ω : ℝ}
    (hP : P.IsQuasiContraction ω) : (P.implemented b).IsQuasiContraction (2 * ω) := by
  intro t ht
  refine (P.norm_implementedFamily_le t).trans ?_
  have h := hP t ht
  have hpos := Real.exp_pos (ω * t)
  have h2 : ‖P t‖ ^ 2 ≤ Real.exp (ω * t) ^ 2 := by nlinarith [norm_nonneg (P t)]
  refine h2.trans (le_of_eq ?_)
  rw [sq, ← Real.exp_add]
  ring_nf

/-- **`tr (P t x (P t)⋆) = tr ((P t)⋆ (P t) x)`**, by cyclicity. -/
theorem trace_implementedFamily_apply (t : ℝ) (x : TraceClassOp H) :
    trace ((P.implementedFamily t x).toCLM) = trace (star (P t) * P t * x.toCLM) :=
  TraceClassOp.trace_sandwich (P t) (star (P t)) x

theorem trace_implemented_apply (b : HilbertBasis ℕ ℂ H) (t : ℝ) (x : TraceClassOp H) :
    trace ((P.implemented b t x).toCLM) = trace (star (P t) * P t * x.toCLM) :=
  P.trace_implementedFamily_apply t x

/-- **`Φ t` preserves the trace exactly when `P t` is an isometry** — this direction: if
`(P t)⋆ (P t) = 1` then `tr (P t x (P t)⋆) = tr x`.  Nothing of the sort holds for a general
contraction semigroup: `tr (P t x (P t)⋆) = tr ((P t)⋆ (P t) x)` is strictly smaller. -/
theorem isTracePreserving_implementedFamily {t : ℝ} (ht : star (P t) * P t = 1) :
    IsTracePreserving (P.implementedFamily t) := by
  intro x
  rw [P.trace_implementedFamily_apply t x, ht, one_mul]

theorem isTracePreserving_implemented (b : HilbertBasis ℕ ℂ H) {t : ℝ}
    (ht : star (P t) * P t = 1) : IsTracePreserving (P.implemented b t) :=
  P.isTracePreserving_implementedFamily ht

end C0Semigroup

/-! ### The generator on rank-one elements -/

namespace C0Semigroup

variable (P : C0Semigroup ℂ H)

/-- **`|u⟩⟨A v| = |u⟩⟨v| A⋆`.**  The bra slot of a rank-one operator transforms by `A`
precisely when the operator is multiplied on the right by `A⋆`; this is the identity that
fixes the shape of the product rule below. -/
theorem rankOne_left_eq_mul_star (A : H →L[ℂ] H) (v u : H) :
    rankOne (A v) u = rankOne v u * star A := by
  ext z
  simp only [mul_apply_eq_comp, rankOne_apply, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- **The product rule.**  If `u, v` lie in the domain of the generator `A` of `P`, with
`A u = a` and `A v = c`, then `|u⟩⟨v|` lies in the domain of the generator of the implemented
semigroup, with value

`|a⟩⟨v| + |u⟩⟨c| = A |u⟩⟨v| + |u⟩⟨v| A⋆`

(the second form by `rankOne_left_eq_mul_star`).  Note that the bra slot produces `|u⟩⟨A v|`,
not `|u⟩⟨A⋆ v|`: the rank-one map is conjugate-linear in the bra vector, but the orbit
`t ↦ P t v` sits in that slot unconjugated. -/
theorem hasGeneratorAt_implemented (b : HilbertBasis ℕ ℂ H) {u a v c : H}
    (hu : P.HasGeneratorAt u a) (hv : P.HasGeneratorAt v c) :
    (P.implemented b).HasGeneratorAt (TraceClassOp.mkRankOne v u)
      (TraceClassOp.mkRankOne v a + TraceClassOp.mkRankOne c u) := by
  have key : ∀ t : ℝ,
      t⁻¹ • ((P.implemented b) t (TraceClassOp.mkRankOne v u) - TraceClassOp.mkRankOne v u)
        = TraceClassOp.mkRankOne (P t v) (t⁻¹ • (P t u - u))
          + TraceClassOp.mkRankOne (t⁻¹ • (P t v - v)) u := by
    intro t
    have h1 : TraceClassOp.mkRankOne (P t v) (P t u) - TraceClassOp.mkRankOne v u
        = TraceClassOp.mkRankOne (P t v) (P t u - u)
          + TraceClassOp.mkRankOne (P t v - v) u := by
      rw [TraceClassOp.mkRankOne_sub_right, TraceClassOp.mkRankOne_sub_left]
      abel
    rw [implemented_apply, P.implementedFamily_mkRankOne, h1, smul_add,
      TraceClassOp.mkRankOne_real_smul_right, TraceClassOp.mkRankOne_real_smul_left]
  refine Tendsto.congr (fun t => (key t).symm) ?_
  have hPv : Tendsto (fun t : ℝ => P t v) (𝓝[>] (0 : ℝ)) (𝓝 v) :=
    (P.tendsto_zero v).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  exact (TraceClassOp.tendsto_mkRankOne hPv hu).add
    (TraceClassOp.tendsto_mkRankOne hv tendsto_const_nhds)

end C0Semigroup

/-! ### The isometric case: a quantum Markov semigroup -/

namespace C0Semigroup

variable (P : C0Semigroup ℂ H)

/-- **An isometric `C₀`-semigroup implements a quantum Markov semigroup.**

Positivity preservation is free (`x ↦ A x A⋆` is a conjugation), and trace preservation is
exactly the isometry hypothesis `(P t)⋆ (P t) = 1`.  For a merely contractive `P` the
implemented semigroup is positivity preserving and trace-norm contracting, but *not* trace
preserving, so it is a quantum operation and not a Markov semigroup. -/
noncomputable def implementedMarkov (b : HilbertBasis ℕ ℂ H)
    (hP : ∀ t : ℝ, 0 ≤ t → star (P t) * P t = 1) : QuantumMarkovSemigroup H where
  toC0Semigroup := P.implemented b
  isPositivityPreserving' t _ := P.isPositivityPreserving_implemented b t
  isTracePreserving' t ht := P.isTracePreserving_implemented b (hP t ht)

@[simp] theorem implementedMarkov_apply (b : HilbertBasis ℕ ℂ H)
    (hP : ∀ t : ℝ, 0 ≤ t → star (P t) * P t = 1) (t : ℝ) :
    P.implementedMarkov b hP t = P.implementedFamily t := rfl

end C0Semigroup
