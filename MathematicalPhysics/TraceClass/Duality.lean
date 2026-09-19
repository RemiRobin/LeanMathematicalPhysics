/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Approx
import MathematicalPhysics.QuantumSemigroup.PositiveNorm

/-!
# The duality `(𝓢¹(H))⋆ ≅ ℬ(H)`

`Trace.lean` proves the *inequality* half of the duality, `‖tr (V T)‖ ≤ ‖V‖ ‖T‖₁`, and the
variational formula `traceNorm_eq_iSup`.  This file upgrades that to the full statement: the
trace pairing

`V ↦ (T ↦ tr (T V))`

is an **isometric isomorphism** of `ℬ(H) = H →L[ℂ] H` onto the dual Banach space
`(𝓢¹(H))⋆ = TraceClassOp H →L[ℂ] ℂ`.

## Conventions

`rankOne y x = |x⟩⟨y|` is the repository's convention, so `y` is the **bra** slot and the map
is conjugate-linear in `y`, linear in `x`; `mkRankOne` is its `𝓢¹(H)`-valued version.  The
matrix element of the pairing is then

`pairing V (mkRankOne y x) = ⟪y, V x⟫`  (`TraceClassOp.pairing_mkRankOne`),

which is the identity that drives both the isometry and the surjectivity.  The pairing is
**linear** (not conjugate-linear) in `V`, because the trace is linear and `T (c V) = c (T V)`;
so `dualEquiv` really is a `≃ₗᵢ[ℂ]`.

## Separability

Surjectivity is proved by density of the span of the matrix units `|eₘ⟩⟨eₙ|`
(`dense_span_rankOneTC`), which the repository has only for a Hilbert basis indexed by `ℕ`.
Every statement that uses surjectivity therefore takes such a basis `b : HilbertBasis ι ℂ H`
as an explicit argument, exactly as `QuantumSemigroup/ImplementedCore.lean` does.  The
*definitions* `ofDual` and `dualMap` do not mention `b`; only the proofs that they do what
they should.  (Mathematically `(𝓢¹(H))⋆ = ℬ(H)` needs no separability; what is missing is a
version of `dense_span_rankOneTC` for an arbitrary index type.)

## Main results

* `TraceClassOp.pairing` — `V ↦ (T ↦ tr (T V))`, with `pairing_mkRankOne`,
  `trace_mkRankOne_mul`, `pairing_add` and `pairing_smul`.
* `TraceClassOp.norm_pairing` — `‖pairing V‖ = ‖V‖`; `pairing_injective`.
* `TraceClassOp.ofDual`, `TraceClassOp.pairing_ofDual` — every `φ ∈ (𝓢¹(H))⋆` is a pairing.
* `TraceClassOp.dualEquiv` — `(H →L[ℂ] H) ≃ₗᵢ[ℂ] (TraceClassOp H →L[ℂ] ℂ)`.
* `TraceClassOp.dualMapL` — the dual (Heisenberg-picture) map `Ψ⋆` of `Ψ : 𝓢¹(H) → 𝓢¹(H)`,
  with `trace_dualMap`, `norm_dualMapL_le` and `norm_le_norm_dualMapL` (so `‖Ψ‖ = ‖Ψ⋆‖`).
* `TraceClassOp.dualMap_nonneg` — the dual of a positivity-preserving map is positive.  Its
  hypothesis is spelled out rather than named `IsPositivityPreserving`, so that this file
  stays below `QuantumSemigroup` in the import order; `IsPositivityPreserving Ψ` is
  definitionally that hypothesis and can be passed directly.
* `TraceClassOp.dualMap_one_le` — the cone bound `‖Ψ T‖₁ ≤ c ‖T‖₁` for `T ≥ 0` transfers to
  `Ψ⋆ 1 ≤ c • 1`.
* `TraceClassOp.inner_dualMap_eq_trace` — the matrix element `⟪x, Ψ⋆ V y⟫ = tr ((Ψ |x⟩⟨y|) V)`.
* **Functoriality of `Ψ ↦ Ψ⋆`**: `dualMapL_comp` (**contravariant**, `(Φ ∘ Ψ)⋆ = Ψ⋆ ∘ Φ⋆`),
  `dualMapL_one`, `dualMapL_zero`, `dualMapL_add`, `dualMapL_sum`, `dualMapL_smul`,
  `dualMapL_real_smul`, `dualMapL_pow`.
* **2-positivity of dual maps** is stable under all of these:
  `isTwoPositive_dualMapL_comp`, `_one`, `_add`, `_sum`, `_smul`, `_pow`, and — for a
  norm-convergent series, which is what a Neumann series produces —
  `isTwoPositive_dualMapL_of_hasSum` and `isTwoPositive_dualMapL_tsum`, both built on
  `isTwoPositive_dualMapL_of_tendsto`.
* **The Kraus sandwich**: `dualMap_sandwich_star` — the dual of `x ↦ A x A⋆` is `V ↦ A⋆ V A` —
  with `dualMapL_sandwich_star` identifying it with `OperatorPositiveMap.sandwichCLM A`, and
  `isTwoPositive_dualMapL_sandwich_star`, its 2-positivity, which is unconditional.  This is the
  *bounded* counterpart of `C0Semigroup.isTwoPositive_dualMapL_conj_laplace`, with no integral
  in sight, and it is what every Kraus-form estimate in the Bosonic files rests on.

## What is used from elsewhere

`enorm_trace_mul_le` and `traceNorm_mul_right_le` (`Trace.lean`) give the bound on the
pairing; `hasSum_inner_rankOne_mul` (`Banach.lean`) gives the matrix element;
`dense_span_rankOneTC` (`Approx.lean`) gives surjectivity; `nonneg_of_forall_inner_nonneg`
(`Defs.lean`) turns the positivity statements into statements about matrix units.
`OperatorPositiveMap.IsTwoPositive` (`QuantumSemigroup/PositiveNorm.lean`) is the `2 × 2`
positivity predicate on `ℬ(H)`.  That file imports only `TraceClass/Defs.lean`, so importing
it here does **not** put this file above the `QuantumSemigroup` layer proper: nothing in
`QuantumSemigroup/Basic.lean` and beyond is used, and `dualMap_nonneg` still states its
hypothesis by hand rather than as `IsPositivityPreserving`.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

namespace TraceClassOp

/-! ### The pairing `⟨T, V⟩ = tr (T V)` -/

/-- **`‖tr (T V)‖ ≤ ‖T‖₁ ‖V‖`**, the estimate the whole file rests on.  It is
`enorm_trace_mul_le` with the contraction `1` applied to the trace-class operator `T V`,
followed by the ideal bound `traceNorm_mul_right_le`. -/
theorem norm_trace_mul_le (T : TraceClassOp H) (V : H →L[ℂ] H) :
    ‖trace (T.toCLM * V)‖ ≤ ‖T‖ * ‖V‖ := by
  have htc : IsTraceClass (T.toCLM * V) := T.isTraceClass.mul_right V
  have h1 : (‖trace (T.toCLM * V)‖₊ : ℝ≥0∞) ≤ traceNorm (T.toCLM * V) := by
    have h := enorm_trace_mul_le htc (V := (1 : H →L[ℂ] H)) ContinuousLinearMap.norm_id_le
    simpa using h
  have h2 : traceNorm (T.toCLM * V) ≤ traceNorm T.toCLM * (‖V‖₊ : ℝ≥0∞) :=
    traceNorm_mul_right_le T.toCLM V
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top T.isTraceClass ENNReal.coe_ne_top) (h1.trans h2)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, coe_nnnorm, coe_nnnorm] at h3
  exact h3

/-- **The trace pairing** `pairing V : T ↦ tr (T V)`, a bounded functional on `𝓢¹(H)` of norm
at most `‖V‖` (in fact exactly `‖V‖`, `norm_pairing`). -/
noncomputable def pairing (V : H →L[ℂ] H) : TraceClassOp H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T => trace (T.toCLM * V)
      map_add' := fun S T => by
        have e : (S + T).toCLM = S.toCLM + T.toCLM := toCLM_add S T
        rw [e, add_mul]
        exact trace_add (S.isTraceClass.mul_right V) (T.isTraceClass.mul_right V)
      map_smul' := fun a T => by
        have e : (a • T).toCLM = a • T.toCLM := toCLM_smul a T
        rw [e, smul_mul_assoc]
        exact trace_smul a _ }
    ‖V‖ fun T => by
      have h := norm_trace_mul_le T V
      change ‖trace (T.toCLM * V)‖ ≤ ‖V‖ * ‖T‖
      rw [mul_comm]
      exact h

@[simp] theorem pairing_apply (V : H →L[ℂ] H) (T : TraceClassOp H) :
    pairing V T = trace (T.toCLM * V) := rfl

/-- `‖pairing V‖ ≤ ‖V‖`. -/
theorem norm_pairing_le (V : H →L[ℂ] H) : ‖pairing V‖ ≤ ‖V‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg V) _

/-- **The matrix element of the pairing**: `⟨|x⟩⟨y|, V⟩ = ⟪y, V x⟫`. -/
theorem pairing_mkRankOne (V : H →L[ℂ] H) (y x : H) :
    pairing V (mkRankOne y x) = inner ℂ y (V x) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have htc : IsTraceClass (rankOne y x * V) := (mkRankOne y x).isTraceClass.mul_right V
  rw [pairing_apply, toCLM_mkRankOne, trace_eq_tsum htc b,
    (hasSum_inner_rankOne_mul V y x b).tsum_eq]

/-- `tr (ν |v⟩⟨v|) = ⟪v, ν v⟫`. -/
theorem trace_mul_rankOne (ν : TraceClassOp H) (v : H) :
    trace (ν.toCLM * rankOne v v) = inner ℂ v (ν.toCLM v) := by
  rw [trace_mul_comm ν.isTraceClass]
  have h := pairing_mkRankOne ν.toCLM v v
  rw [pairing_apply, toCLM_mkRankOne] at h
  exact h

/-- **`tr (|x⟩⟨y| V) = ⟪y, V x⟫`.**  `pairing_mkRankOne` with the pairing unfolded; this is the
identity that fixes the convention of every matrix-element computation below. -/
theorem trace_mkRankOne_mul (V : H →L[ℂ] H) (y x : H) :
    trace ((mkRankOne y x).toCLM * V) = inner ℂ y (V x) := by
  rw [← pairing_apply]
  exact pairing_mkRankOne V y x

theorem pairing_add (V W : H →L[ℂ] H) : pairing (V + W) = pairing V + pairing W := by
  refine ContinuousLinearMap.ext fun T => ?_
  have e : (pairing V + pairing W) T = pairing V T + pairing W T := rfl
  rw [pairing_apply, e, pairing_apply, pairing_apply, mul_add]
  exact trace_add (T.isTraceClass.mul_right V) (T.isTraceClass.mul_right W)

theorem pairing_smul (c : ℂ) (V : H →L[ℂ] H) : pairing (c • V) = c • pairing V := by
  refine ContinuousLinearMap.ext fun T => ?_
  have e : (c • pairing V) T = c * pairing V T := rfl
  rw [pairing_apply, e, pairing_apply, mul_smul_comm]
  exact trace_smul c _

/-- The trace pairing as a **linear** map `ℬ(H) → (𝓢¹(H))⋆`.  There is no conjugation: the
trace is `ℂ`-linear and `T (c V) = c (T V)`. -/
noncomputable def pairingₗ : (H →L[ℂ] H) →ₗ[ℂ] (TraceClassOp H →L[ℂ] ℂ) where
  toFun := pairing
  map_add' := pairing_add
  map_smul' := pairing_smul

@[simp] theorem pairingₗ_apply (V : H →L[ℂ] H) : pairingₗ V = pairing V := rfl

/-! ### The pairing is isometric -/

/-- **`‖pairing V‖ = ‖V‖`.**  The bound `≤` is `norm_pairing_le`; for `≥`, test the pairing on
the matrix unit `|V x⟩⟨V x|`-style element `mkRankOne (V x) x`, whose matrix element is
`⟪V x, V x⟫ = ‖V x‖²` while its trace norm is at most `‖V x‖ ‖x‖`. -/
theorem norm_pairing (V : H →L[ℂ] H) : ‖pairing V‖ = ‖V‖ := by
  refine le_antisymm (norm_pairing_le V) (V.opNorm_le_bound (norm_nonneg _) fun x => ?_)
  rcases eq_or_ne (V x) 0 with hx | hx
  · rw [hx, norm_zero]
    positivity
  have hpos : 0 < ‖V x‖ := norm_pos_iff.mpr hx
  have hval : pairing V (mkRankOne (V x) x) = ((‖V x‖ ^ 2 : ℝ) : ℂ) := by
    rw [pairing_mkRankOne, inner_self_eq_norm_sq_to_K]
    norm_num
  have hle : ‖V x‖ ^ 2 ≤ ‖pairing V‖ * (‖V x‖ * ‖x‖) := by
    have h1 : ‖pairing V (mkRankOne (V x) x)‖ ≤ ‖pairing V‖ * ‖mkRankOne (V x) x‖ :=
      (pairing V).le_opNorm _
    rw [hval] at h1
    have h2 : ‖((‖V x‖ ^ 2 : ℝ) : ℂ)‖ = ‖V x‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
    exact norm_mkRankOne_le _ _
  have hle' : ‖V x‖ * ‖V x‖ ≤ (‖pairing V‖ * ‖x‖) * ‖V x‖ := by
    rw [sq] at hle
    nlinarith [hle]
  exact le_of_mul_le_mul_right hle' hpos

theorem pairing_injective :
    Function.Injective (pairing : (H →L[ℂ] H) → TraceClassOp H →L[ℂ] ℂ) := by
  intro V W h
  have : ‖V - W‖ = 0 := by
    rw [← norm_pairing, ← pairingₗ_apply, map_sub, pairingₗ_apply, pairingₗ_apply, h, sub_self,
      norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- The trace pairing as a **linear isometry** `ℬ(H) →ₗᵢ[ℂ] (𝓢¹(H))⋆`. -/
noncomputable def pairingLI : (H →L[ℂ] H) →ₗᵢ[ℂ] (TraceClassOp H →L[ℂ] ℂ) where
  toLinearMap := pairingₗ
  norm_map' := norm_pairing

@[simp] theorem pairingLI_apply (V : H →L[ℂ] H) : pairingLI V = pairing V := rfl

/-! ### Every bounded functional on `𝓢¹(H)` is a pairing -/

section OfDual

variable (φ : TraceClassOp H →L[ℂ] ℂ)

/-- For fixed `x`, the functional `y ↦ conj (φ |x⟩⟨y|)`.  It is **linear** in `y` because the
bra slot of `mkRankOne` is conjugate-linear and the conjugation undoes that. -/
noncomputable def ofDualAux (x : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => (starRingEnd ℂ) (φ (mkRankOne y x))
      map_add' := fun y z => by
        simp only [mkRankOne_add_left, map_add]
      map_smul' := fun c y => by
        simp only [mkRankOne_smul_left, map_smul, smul_eq_mul, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply] }
    (‖φ‖ * ‖x‖) fun y => by
      change ‖(starRingEnd ℂ) (φ (mkRankOne y x))‖ ≤ ‖φ‖ * ‖x‖ * ‖y‖
      rw [RCLike.norm_conj]
      calc ‖φ (mkRankOne y x)‖ ≤ ‖φ‖ * ‖mkRankOne y x‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖y‖ * ‖x‖) := by gcongr; exact norm_mkRankOne_le _ _
        _ = ‖φ‖ * ‖x‖ * ‖y‖ := by ring

theorem ofDualAux_apply (x y : H) : ofDualAux φ x y = (starRingEnd ℂ) (φ (mkRankOne y x)) := rfl

theorem norm_ofDualAux_le (x : H) : ‖ofDualAux φ x‖ ≤ ‖φ‖ * ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **The operator represented by a functional on `𝓢¹(H)`.**  Riesz representation applied to
`ofDualAux φ x` gives the vector `ofDual φ x` with `⟪y, ofDual φ x⟫ = φ |x⟩⟨y|`. -/
noncomputable def ofDual : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => (InnerProductSpace.toDual ℂ H).symm (ofDualAux φ x)
      map_add' := fun x x' => by
        refine ext_inner_right ℂ fun v => ?_
        rw [InnerProductSpace.toDual_symm_apply, inner_add_left,
          InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
          ofDualAux_apply, ofDualAux_apply, ofDualAux_apply, mkRankOne_add_right]
        have e : φ (mkRankOne v x + mkRankOne v x') = φ (mkRankOne v x) + φ (mkRankOne v x') := by
          simp
        rw [e, map_add]
      map_smul' := fun c x => by
        refine ext_inner_right ℂ fun v => ?_
        rw [RingHom.id_apply, InnerProductSpace.toDual_symm_apply, inner_smul_left,
          InnerProductSpace.toDual_symm_apply, ofDualAux_apply, ofDualAux_apply,
          mkRankOne_smul_right]
        have e : φ (c • mkRankOne v x) = c * φ (mkRankOne v x) := by simp
        rw [e, map_mul] }
    ‖φ‖ fun x => by
      change ‖(InnerProductSpace.toDual ℂ H).symm (ofDualAux φ x)‖ ≤ ‖φ‖ * ‖x‖
      rw [LinearIsometryEquiv.norm_map]
      exact norm_ofDualAux_le φ x

/-- **The defining property of `ofDual`**: `⟪y, (ofDual φ) x⟫ = φ |x⟩⟨y|`. -/
theorem inner_ofDual (y x : H) : inner ℂ y (ofDual φ x) = φ (mkRankOne y x) := by
  have h : inner ℂ (ofDual φ x) y = (starRingEnd ℂ) (φ (mkRankOne y x)) := by
    change inner ℂ ((InnerProductSpace.toDual ℂ H).symm (ofDualAux φ x)) y = _
    rw [InnerProductSpace.toDual_symm_apply, ofDualAux_apply]
  rw [← inner_conj_symm, h, Complex.conj_conj]

/-- `pairing (ofDual φ)` and `φ` agree on every matrix unit, by construction. -/
theorem pairing_ofDual_mkRankOne (y x : H) :
    pairing (ofDual φ) (mkRankOne y x) = φ (mkRankOne y x) := by
  rw [pairing_mkRankOne, inner_ofDual]

/-- **Surjectivity of the pairing.**  Both `pairing (ofDual φ)` and `φ` are continuous linear
functionals agreeing on the matrix units of `b`, hence on their span, which is dense
(`dense_span_rankOneTC`). -/
theorem pairing_ofDual (b : HilbertBasis ι ℂ H) : pairing (ofDual φ) = φ := by
  set S : Set (TraceClassOp H) := Set.range fun p : ι × ι => rankOneTC b p.1 p.2 with hS
  have hEq : Set.EqOn (pairing (ofDual φ)) φ S := by
    rintro T ⟨p, rfl⟩
    change pairing (ofDual φ) (rankOneTC b p.1 p.2) = φ (rankOneTC b p.1 p.2)
    have he : rankOneTC b p.1 p.2 = mkRankOne (b p.2) (b p.1) :=
      toCLM_injective (by rw [toCLM_rankOneTC, toCLM_mkRankOne])
    rw [he]
    exact pairing_ofDual_mkRankOne φ _ _
  have hspan : Set.EqOn (pairing (ofDual φ)) φ (Submodule.span ℂ S : Set (TraceClassOp H)) :=
    fun T hT => LinearMap.eqOn_span (f := (pairing (ofDual φ)).toLinearMap)
      (g := φ.toLinearMap) hEq hT
  refine ContinuousLinearMap.ext fun T => ?_
  have := Continuous.ext_on (dense_span_rankOneTC b) (pairing (ofDual φ)).continuous
    φ.continuous hspan
  exact congrFun this T

end OfDual

theorem pairing_surjective (b : HilbertBasis ι ℂ H) :
    Function.Surjective (pairing : (H →L[ℂ] H) → TraceClassOp H →L[ℂ] ℂ) :=
  fun φ => ⟨ofDual φ, pairing_ofDual φ b⟩

theorem norm_ofDual (b : HilbertBasis ι ℂ H) (φ : TraceClassOp H →L[ℂ] ℂ) :
    ‖ofDual φ‖ = ‖φ‖ := by
  rw [← norm_pairing (ofDual φ), pairing_ofDual φ b]

/-- **`ℬ(H) ≅ (𝓢¹(H))⋆` isometrically and `ℂ`-linearly**, via `V ↦ (T ↦ tr (T V))`. -/
noncomputable def dualEquiv (b : HilbertBasis ι ℂ H) :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] (TraceClassOp H →L[ℂ] ℂ) :=
  LinearIsometryEquiv.ofSurjective pairingLI (pairing_surjective b)

@[simp] theorem dualEquiv_apply (b : HilbertBasis ι ℂ H) (V : H →L[ℂ] H) :
    dualEquiv b V = pairing V := rfl

@[simp] theorem dualEquiv_symm_apply (b : HilbertBasis ι ℂ H) (φ : TraceClassOp H →L[ℂ] ℂ) :
    (dualEquiv b).symm φ = ofDual φ :=
  (dualEquiv b).injective (by rw [LinearIsometryEquiv.apply_symm_apply, dualEquiv_apply,
    pairing_ofDual φ b])

/-! ### The variational formula in real form -/

/-- **`‖T‖₁ ≤ C` as soon as `‖tr (V T)‖ ≤ C` for every contraction `V`** — the `≥` half of
`traceNorm_eq_iSup`, read in `ℝ`.  This is what turns a bound on the dual map into a bound on
the map itself. -/
theorem norm_le_of_forall_norm_trace_mul_le {T : TraceClassOp H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ V : H →L[ℂ] H, ‖V‖ ≤ 1 → ‖trace (V * T.toCLM)‖ ≤ C) : ‖T‖ ≤ C := by
  have h1 : traceNorm T.toCLM ≤ ENNReal.ofReal C := by
    rw [traceNorm_eq_iSup T.isTraceClass]
    refine iSup_le fun V => iSup_le fun hV => ?_
    rw [ENNReal.ofReal_eq_coe_nnreal hC, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact h V hV
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hC, ← norm_def] at h2

/-! ### The dual (Heisenberg-picture) map -/

section DualMap

/-- **The dual map** `Ψ⋆ : ℬ(H) → ℬ(H)` of `Ψ : 𝓢¹(H) → 𝓢¹(H)`, characterised by
`tr ((Ψ T) V) = tr (T (Ψ⋆ V))` (`trace_dualMap`).  Its *definition* does not need a Hilbert
basis; only its defining property does. -/
noncomputable def dualMap (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) (V : H →L[ℂ] H) :
    H →L[ℂ] H := ofDual ((pairing V).comp Ψ)

theorem pairing_dualMap (b : HilbertBasis ι ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) : pairing (dualMap Ψ V) = (pairing V).comp Ψ :=
  pairing_ofDual _ b

/-- **The defining identity of the dual map**: `tr ((Ψ T) V) = tr (T (Ψ⋆ V))`. -/
theorem trace_dualMap (b : HilbertBasis ι ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) (T : TraceClassOp H) :
    trace (T.toCLM * dualMap Ψ V) = trace ((Ψ T).toCLM * V) := by
  have h := congrArg (fun ψ => ψ T) (pairing_dualMap b Ψ V)
  simpa using h

theorem norm_dualMap_le (b : HilbertBasis ι ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) : ‖dualMap Ψ V‖ ≤ ‖Ψ‖ * ‖V‖ := by
  rw [← norm_pairing (dualMap Ψ V), pairing_dualMap b]
  calc ‖(pairing V).comp Ψ‖ ≤ ‖pairing V‖ * ‖Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖Ψ‖ * ‖V‖ := by rw [norm_pairing]; ring

theorem dualMap_add (b : HilbertBasis ι ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V W : H →L[ℂ] H) : dualMap Ψ (V + W) = dualMap Ψ V + dualMap Ψ W := by
  refine pairing_injective ?_
  rw [pairing_dualMap b, pairing_add, pairing_add, pairing_dualMap b, pairing_dualMap b,
    ContinuousLinearMap.add_comp]

theorem dualMap_smul (b : HilbertBasis ι ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (c : ℂ) (V : H →L[ℂ] H) : dualMap Ψ (c • V) = c • dualMap Ψ V := by
  refine pairing_injective ?_
  rw [pairing_dualMap b, pairing_smul, pairing_smul, pairing_dualMap b,
    ContinuousLinearMap.smul_comp]

/-- The dual map as a **bounded linear map** `ℬ(H) →L[ℂ] ℬ(H)`. -/
noncomputable def dualMapL (b : HilbertBasis ι ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := dualMap Ψ
      map_add' := dualMap_add b Ψ
      map_smul' := dualMap_smul b Ψ }
    ‖Ψ‖ (norm_dualMap_le b Ψ)

@[simp] theorem dualMapL_apply (b : HilbertBasis ι ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) (V : H →L[ℂ] H) :
    dualMapL b Ψ V = dualMap Ψ V := rfl

theorem norm_dualMapL_le (b : HilbertBasis ι ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : ‖dualMapL b Ψ‖ ≤ ‖Ψ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Ψ) _

/-- **`‖Ψ‖ ≤ ‖Ψ⋆‖`** — the direction the contraction argument needs.  By the variational
formula, `‖Ψ T‖₁` is a supremum of `‖tr (V (Ψ T))‖ = ‖tr (T (Ψ⋆ V))‖` over contractions `V`,
and each of those is at most `‖T‖₁ ‖Ψ⋆ V‖ ≤ ‖T‖₁ ‖Ψ⋆‖`. -/
theorem norm_le_norm_dualMapL (b : HilbertBasis ι ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : ‖Ψ‖ ≤ ‖dualMapL b Ψ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
  refine norm_le_of_forall_norm_trace_mul_le (by positivity) fun V hV => ?_
  have hcyc : trace (V * (Ψ T).toCLM) = trace ((Ψ T).toCLM * V) :=
    (trace_mul_comm (Ψ T).isTraceClass V).symm
  rw [hcyc, ← trace_dualMap b Ψ V T]
  calc ‖trace (T.toCLM * dualMap Ψ V)‖ ≤ ‖T‖ * ‖dualMap Ψ V‖ := norm_trace_mul_le _ _
    _ ≤ ‖T‖ * (‖dualMapL b Ψ‖ * ‖V‖) := by
        gcongr
        exact (dualMapL b Ψ).le_opNorm V
    _ ≤ ‖T‖ * (‖dualMapL b Ψ‖ * 1) := by gcongr
    _ = ‖dualMapL b Ψ‖ * ‖T‖ := by ring

/-- **`‖Ψ‖ = ‖Ψ⋆‖`.** -/
theorem norm_dualMapL (b : HilbertBasis ι ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : ‖dualMapL b Ψ‖ = ‖Ψ‖ :=
  le_antisymm (norm_dualMapL_le b Ψ) (norm_le_norm_dualMapL b Ψ)

/-! ### The matrix elements of the dual map -/

/-- **The matrix element of the dual map, as a trace pairing.** -/
theorem inner_dualMap_eq_trace (b : HilbertBasis ι ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) (V : H →L[ℂ] H) (x y : H) :
    inner ℂ x (dualMap Ψ V y) = trace ((Ψ (mkRankOne x y)).toCLM * V) := by
  rw [← pairing_mkRankOne (dualMap Ψ V) x y, pairing_apply]
  exact trace_dualMap b Ψ V (mkRankOne x y)

/-! ### `Ψ ↦ Ψ⋆` is a contravariant, linear functor

The five lemmas below are what a Neumann series of composites needs.  They all come from the
characterisation `pairing (Ψ⋆ V) = (pairing V) ∘ Ψ` and injectivity of the pairing.  Note the
**order reversal** in `dualMapL_comp`: `tr (T ((Φ ∘ Ψ)⋆ V)) = tr ((Φ (Ψ T)) V) = tr ((Ψ T) (Φ⋆ V))
= tr (T (Ψ⋆ (Φ⋆ V)))`. -/

/-- **The dual of a composite, with the order reversed**: `(Φ ∘ Ψ)⋆ = Ψ⋆ ∘ Φ⋆`. -/
theorem dualMap_comp (b : HilbertBasis ι ℂ H) (Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) : dualMap (Φ ∘L Ψ) V = dualMap Ψ (dualMap Φ V) := by
  refine pairing_injective ?_
  rw [pairing_dualMap b, pairing_dualMap b, pairing_dualMap b]
  rfl

/-- **`(Φ ∘ Ψ)⋆ = Ψ⋆ ∘ Φ⋆`**, bundled. -/
theorem dualMapL_comp (b : HilbertBasis ι ℂ H) (Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) :
    dualMapL b (Φ ∘L Ψ) = dualMapL b Ψ ∘L dualMapL b Φ :=
  ContinuousLinearMap.ext fun V => dualMap_comp b Φ Ψ V

/-- **The dual of the identity is the identity.** -/
theorem dualMap_one (b : HilbertBasis ι ℂ H) (V : H →L[ℂ] H) :
    dualMap (1 : TraceClassOp H →L[ℂ] TraceClassOp H) V = V := by
  refine pairing_injective ?_
  rw [pairing_dualMap b]
  rfl

/-- **`1⋆ = 1`**, bundled. -/
theorem dualMapL_one (b : HilbertBasis ι ℂ H) :
    dualMapL b (1 : TraceClassOp H →L[ℂ] TraceClassOp H) = 1 :=
  ContinuousLinearMap.ext fun V => dualMap_one b V

/-- **`Ψ ↦ Ψ⋆` kills zero.** -/
theorem dualMapL_zero (b : HilbertBasis ι ℂ H) :
    dualMapL b (0 : TraceClassOp H →L[ℂ] TraceClassOp H) = 0 := by
  refine ContinuousLinearMap.ext fun V => pairing_injective ?_
  rw [dualMapL_apply, pairing_dualMap b]
  refine ContinuousLinearMap.ext fun T => ?_
  simp

/-- **`Ψ ↦ Ψ⋆` is additive.**  (Contrast `dualMap_add`, which is additivity in `V`.) -/
theorem dualMapL_add (b : HilbertBasis ι ℂ H) (Ψ₁ Ψ₂ : TraceClassOp H →L[ℂ] TraceClassOp H) :
    dualMapL b (Ψ₁ + Ψ₂) = dualMapL b Ψ₁ + dualMapL b Ψ₂ := by
  refine ContinuousLinearMap.ext fun V => pairing_injective ?_
  have e : (dualMapL b Ψ₁ + dualMapL b Ψ₂) V = dualMap Ψ₁ V + dualMap Ψ₂ V := rfl
  rw [dualMapL_apply, pairing_dualMap b, e, pairing_add, pairing_dualMap b, pairing_dualMap b,
    ContinuousLinearMap.comp_add]

/-- **`Ψ ↦ Ψ⋆` is `ℂ`-homogeneous.**  (Contrast `dualMap_smul`, which is homogeneity in `V`.) -/
theorem dualMapL_smul (b : HilbertBasis ι ℂ H) (c : ℂ)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : dualMapL b (c • Ψ) = c • dualMapL b Ψ := by
  refine ContinuousLinearMap.ext fun V => pairing_injective ?_
  have e : (c • dualMapL b Ψ) V = c • dualMap Ψ V := rfl
  rw [dualMapL_apply, pairing_dualMap b, e, pairing_smul, pairing_dualMap b]
  refine ContinuousLinearMap.ext fun T => ?_
  simp

/-- **`Ψ ↦ Ψ⋆` is `ℝ`-homogeneous**, the form the 2-positivity of `r • Ψ` needs. -/
theorem dualMapL_real_smul (b : HilbertBasis ι ℂ H) (r : ℝ)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : dualMapL b (r • Ψ) = r • dualMapL b Ψ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r Ψ, dualMapL_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r (dualMapL b Ψ)]

/-- **`Ψ ↦ Ψ⋆` commutes with finite sums.** -/
theorem dualMapL_sum (b : HilbertBasis ι ℂ H) {κ : Type*} (s : Finset κ)
    (Ψ : κ → TraceClassOp H →L[ℂ] TraceClassOp H) :
    dualMapL b (∑ i ∈ s, Ψ i) = ∑ i ∈ s, dualMapL b (Ψ i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using dualMapL_zero b
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dualMapL_add, ih]

/-- **The dual of an iterate is the iterate of the dual.**  The order reversal of
`dualMapL_comp` is invisible for powers of a single map. -/
theorem dualMapL_pow (b : HilbertBasis ι ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) :
    ∀ n : ℕ, dualMapL b (Ψ ^ n) = dualMapL b Ψ ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact dualMapL_one b
  | n + 1 => by
      rw [pow_succ, ContinuousLinearMap.mul_def, dualMapL_comp, dualMapL_pow b Ψ n,
        ← ContinuousLinearMap.mul_def, ← pow_succ']

end DualMap

/-! ### Positivity transfers to the dual map -/

/-- **`tr (T V) ≥ 0` for `T ≥ 0` trace class and `V ≥ 0` bounded.**  Write `V = X X` with
`X = √V` self-adjoint; cyclicity turns `tr (T V)` into `tr (X T X)`, and `X T X = X⋆ T X` is
positive. -/
theorem trace_mul_nonneg {T : TraceClassOp H} (hT : 0 ≤ T.toCLM) {V : H →L[ℂ] H} (hV : 0 ≤ V) :
    (0 : ℂ) ≤ trace (T.toCLM * V) := by
  set X : H →L[ℂ] H := absSqrt V with hX
  have hXX : X * X = V := by
    rw [hX, absSqrt_mul_absSqrt, CFC.abs_of_nonneg _ hV]
  have hXsa : IsSelfAdjoint X := isSelfAdjoint_absSqrt V
  -- `X T X` is positive.
  have hpos : 0 ≤ X * T.toCLM * X := by
    have h := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hT).conj_adjoint X
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hadj : ContinuousLinearMap.adjoint X = X := hXsa
    rw [hadj] at h
    exact h
  have htc : IsTraceClass (X * T.toCLM * X) := (T.isTraceClass.mul_left X).mul_right X
  -- and its trace is the trace of `T V`.
  have hcyc : trace (T.toCLM * V) = trace (X * T.toCLM * X) := by
    rw [← hXX, ← mul_assoc, trace_mul_comm (T.isTraceClass.mul_right X) X, ← mul_assoc]
  rw [hcyc, trace_of_nonneg hpos htc]
  exact RCLike.nonneg_iff.2 ⟨ENNReal.toReal_nonneg, rfl⟩

/-- **The dual of a positivity-preserving map is a positive map on `ℬ(H)`.**  The hypothesis
is literally `IsPositivityPreserving Ψ` of `QuantumSemigroup/Basic.lean`, spelled out so that
this file stays inside the `TraceClass` layer. -/
theorem dualMap_nonneg (b : HilbertBasis ι ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΨ : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Ψ T).toCLM) {V : H →L[ℂ] H} (hV : 0 ≤ V) :
    0 ≤ dualMap Ψ V := by
  refine nonneg_of_forall_inner_nonneg fun u => ?_
  have h1 : inner ℂ u (dualMap Ψ V u) = trace ((Ψ (mkRankOne u u)).toCLM * V) := by
    rw [← pairing_mkRankOne, pairing_apply, toCLM_mkRankOne, ← toCLM_mkRankOne u u,
      trace_dualMap b Ψ V (mkRankOne u u)]
  rw [h1]
  exact trace_mul_nonneg (hΨ _ (by rw [toCLM_mkRankOne]; exact rankOne_self_nonneg u)) hV

/-! ### The dual of a trace-preserving, positivity-preserving map

The hypotheses are `IsTracePreserving Ψ` and `IsPositivityPreserving Ψ` of
`QuantumSemigroup/Basic.lean`, spelled out so that this file stays inside the `TraceClass`
layer. -/

theorem dualMap_one_of_isTracePreserving (b : HilbertBasis ι ℂ H)
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (htr : ∀ T : TraceClassOp H, trace (Ψ T).toCLM = trace T.toCLM) :
    dualMap Ψ 1 = 1 := by
  refine pairing_injective ?_
  rw [pairing_dualMap b]
  ext ρ
  simp [htr ρ]

theorem dualMap_mono (b : HilbertBasis ι ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hpos : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Ψ T).toCLM) {V W : H →L[ℂ] H}
    (h : V ≤ W) :
    dualMap Ψ V ≤ dualMap Ψ W := by
  have hsplit : dualMap Ψ W = dualMap Ψ (W - V) + dualMap Ψ V := by
    rw [← dualMap_add b, sub_add_cancel]
  rw [← sub_nonneg, hsplit, add_sub_cancel_right]
  exact dualMap_nonneg b hpos (sub_nonneg.mpr h)

/-! ### The cone bound controls `Ψ⋆ 1` -/

/-- `‖ |u⟩⟨u| ‖₁ = ‖u‖²`: the operator is positive, so its trace norm is its trace, which is
`trace_rankOne_self`. -/
theorem norm_mkRankOne_self (u : H) : ‖mkRankOne u u‖ = ‖u‖ ^ 2 := by
  have hpos : 0 ≤ (mkRankOne u u).toCLM := by
    rw [toCLM_mkRankOne]; exact rankOne_self_nonneg u
  have h : trace (mkRankOne u u).toCLM = ((‖mkRankOne u u‖ : ℝ) : ℂ) := by
    rw [trace_of_nonneg hpos (mkRankOne u u).isTraceClass, norm_def, traceNorm,
      CFC.abs_of_nonneg _ hpos]
  rw [toCLM_mkRankOne, trace_rankOne_self] at h
  exact_mod_cast h.symm

/-- **The cone bound transfers to the unit.**  If `Ψ` is positivity preserving and
`‖Ψ T‖₁ ≤ c ‖T‖₁` on the positive cone, then `Ψ⋆ 1 ≤ c • 1` in `ℬ(H)`.  Test on
`T = |u⟩⟨u|`: `⟪u, (Ψ⋆ 1) u⟫ = tr (Ψ |u⟩⟨u|) = ‖Ψ |u⟩⟨u|‖₁ ≤ c ‖u‖²`. -/
theorem dualMap_one_le (b : HilbertBasis ι ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΨ : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Ψ T).toCLM) {c : ℝ}
    (hc : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → ‖Ψ T‖ ≤ c * ‖T‖) :
    dualMap Ψ 1 ≤ (c : ℂ) • (1 : H →L[ℂ] H) := by
  rw [← sub_nonneg]
  refine nonneg_of_forall_inner_nonneg fun u => ?_
  have hu : 0 ≤ (mkRankOne u u).toCLM := by
    rw [toCLM_mkRankOne]; exact rankOne_self_nonneg u
  -- the matrix element of `Ψ⋆ 1`
  have h1 : inner ℂ u (dualMap Ψ 1 u) = trace ((Ψ (mkRankOne u u)).toCLM) := by
    rw [← pairing_mkRankOne, pairing_apply, toCLM_mkRankOne, ← toCLM_mkRankOne u u,
      trace_dualMap b Ψ 1 (mkRankOne u u), mul_one]
  have h2 : trace ((Ψ (mkRankOne u u)).toCLM) = ((‖Ψ (mkRankOne u u)‖ : ℝ) : ℂ) := by
    rw [trace_of_nonneg (hΨ _ hu) (Ψ (mkRankOne u u)).isTraceClass, norm_def, traceNorm,
      CFC.abs_of_nonneg _ (hΨ _ hu)]
  have h3 : ‖Ψ (mkRankOne u u)‖ ≤ c * ‖u‖ ^ 2 := by
    have := hc (mkRankOne u u) hu
    rwa [norm_mkRankOne_self] at this
  have hself : (inner ℂ u u : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_num
  have h4 : inner ℂ u (((c : ℂ) • (1 : H →L[ℂ] H) - dualMap Ψ 1) u)
      = ((c * ‖u‖ ^ 2 - ‖Ψ (mkRankOne u u)‖ : ℝ) : ℂ) := by
    have e : (((c : ℂ) • (1 : H →L[ℂ] H) - dualMap Ψ 1) u)
        = (c : ℂ) • u - dualMap Ψ 1 u := by simp
    rw [e, inner_sub_right, inner_smul_right, h1, h2, hself]
    push_cast
    ring
  rw [h4]
  exact RCLike.nonneg_iff.2 ⟨sub_nonneg.2 h3, rfl⟩

/-! ### 2-positivity of dual maps

`OperatorPositiveMap.IsTwoPositive (dualMapL b Ψ)` is the hypothesis of the sharp bound
`TraceClassOp.opNorm_le_of_isTwoPositive_dualMapL` (`QuantumSemigroup/Contraction.lean`).  The
lemmas here say that it is stable under everything a norm-convergent Neumann series of
composites does: the functorial identities above turn each closure property of
`OperatorPositiveMap.IsTwoPositive` into one for `Ψ ↦ Ψ⋆`. -/

open OperatorPositiveMap in
/-- **2-positivity of dual maps is closed under pointwise limits.**  `IsPosForm` is a
non-strict inequality between matrix elements, and the matrix elements of `Ψ⋆` are continuous
functions of the values of `Ψ` on the matrix units.  Note that only convergence of `Ψn n T` for
each fixed `T` is required — not convergence of `Ψn` in the operator norm. -/
theorem isTwoPositive_dualMapL_of_tendsto (b : HilbertBasis ι ℂ H) {α : Type*}
    {l : Filter α} [l.NeBot] {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    {Ψn : α → TraceClassOp H →L[ℂ] TraceClassOp H}
    (hTwo : ∀ n, IsTwoPositive (dualMapL b (Ψn n)))
    (hconv : ∀ T : TraceClassOp H, Filter.Tendsto (fun n => Ψn n T) l (nhds (Ψ T))) :
    IsTwoPositive (dualMapL b Ψ) := by
  intro X Y Z hXYZ u v
  have hterm : ∀ (W : H →L[ℂ] H) (x y : H),
      Filter.Tendsto (fun n => inner ℂ x (dualMap (Ψn n) W y)) l
        (nhds (inner ℂ x (dualMap Ψ W y))) := by
    intro W x y
    have h : Filter.Tendsto (fun n => pairing W (Ψn n (mkRankOne x y))) l
        (nhds (pairing W (Ψ (mkRankOne x y)))) :=
      ((pairing W).continuous.tendsto _).comp (hconv (mkRankOne x y))
    simpa only [pairing_apply, ← inner_dualMap_eq_trace b] using h
  have hconj : ∀ (W : H →L[ℂ] H) (x y : H),
      Filter.Tendsto (fun n => inner ℂ (dualMap (Ψn n) W y) x) l
        (nhds (inner ℂ (dualMap Ψ W y) x)) := by
    intro W x y
    have h := (Complex.continuous_conj.tendsto _).comp (hterm W x y)
    simpa only [Function.comp_def, inner_conj_symm] using h
  have hsum : Filter.Tendsto (fun n => inner ℂ u (dualMap (Ψn n) X u)
      + inner ℂ u (dualMap (Ψn n) Y v) + inner ℂ (dualMap (Ψn n) Y v) u
      + inner ℂ v (dualMap (Ψn n) Z v)) l
      (nhds (inner ℂ u (dualMap Ψ X u) + inner ℂ u (dualMap Ψ Y v)
        + inner ℂ (dualMap Ψ Y v) u + inner ℂ v (dualMap Ψ Z v))) :=
    (((hterm X u u).add (hterm Y u v)).add (hconj Y u v)).add (hterm Z v v)
  have hnn : ∀ n, (0 : ℂ) ≤ inner ℂ u (dualMap (Ψn n) X u)
      + inner ℂ u (dualMap (Ψn n) Y v) + inner ℂ (dualMap (Ψn n) Y v) u
      + inner ℂ v (dualMap (Ψn n) Z v) := fun n => hTwo n X Y Z hXYZ u v
  rw [RCLike.nonneg_iff]
  constructor
  · refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hsum) ?_
    filter_upwards with n using (RCLike.nonneg_iff.1 (hnn n)).1
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hsum) ?_
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with n using ((RCLike.nonneg_iff.1 (hnn n)).2).symm

open OperatorPositiveMap in
/-- **Composition.**  `(Φ ∘ Ψ)⋆ = Ψ⋆ ∘ Φ⋆` (`dualMapL_comp`), and 2-positivity is stable under
composition. -/
theorem isTwoPositive_dualMapL_comp (b : HilbertBasis ι ℂ H)
    {Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H} (hΦ : IsTwoPositive (dualMapL b Φ))
    (hΨ : IsTwoPositive (dualMapL b Ψ)) : IsTwoPositive (dualMapL b (Φ ∘L Ψ)) := by
  rw [dualMapL_comp]
  exact hΨ.comp hΦ

open OperatorPositiveMap in
/-- **The identity.** -/
theorem isTwoPositive_dualMapL_one (b : HilbertBasis ι ℂ H) :
    IsTwoPositive (dualMapL b (1 : TraceClassOp H →L[ℂ] TraceClassOp H)) := by
  rw [dualMapL_one]
  exact isTwoPositive_one

open OperatorPositiveMap in
/-- **Sums.** -/
theorem isTwoPositive_dualMapL_add (b : HilbertBasis ι ℂ H)
    {Φ Ψ : TraceClassOp H →L[ℂ] TraceClassOp H} (hΦ : IsTwoPositive (dualMapL b Φ))
    (hΨ : IsTwoPositive (dualMapL b Ψ)) : IsTwoPositive (dualMapL b (Φ + Ψ)) := by
  rw [dualMapL_add]
  exact hΦ.add hΨ

open OperatorPositiveMap in
/-- **Finite sums.** -/
theorem isTwoPositive_dualMapL_sum (b : HilbertBasis ι ℂ H) {κ : Type*} {s : Finset κ}
    {Ψ : κ → TraceClassOp H →L[ℂ] TraceClassOp H}
    (h : ∀ i ∈ s, IsTwoPositive (dualMapL b (Ψ i))) :
    IsTwoPositive (dualMapL b (∑ i ∈ s, Ψ i)) := by
  rw [dualMapL_sum]
  exact IsTwoPositive.sum h

open OperatorPositiveMap in
/-- **Nonnegative real scalars.** -/
theorem isTwoPositive_dualMapL_smul (b : HilbertBasis ι ℂ H)
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H} {r : ℝ} (hr : 0 ≤ r)
    (hΨ : IsTwoPositive (dualMapL b Ψ)) : IsTwoPositive (dualMapL b (r • Ψ)) := by
  rw [dualMapL_real_smul]
  exact hΨ.smul_of_nonneg hr

open OperatorPositiveMap in
/-- **Iterates.**  This is the `(Σ ∘ R(λ))ⁿ` of a Neumann series. -/
theorem isTwoPositive_dualMapL_pow (b : HilbertBasis ι ℂ H)
    {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H} (hΨ : IsTwoPositive (dualMapL b Ψ)) (n : ℕ) :
    IsTwoPositive (dualMapL b (Ψ ^ n)) := by
  rw [dualMapL_pow]
  exact hΨ.pow n

open OperatorPositiveMap in
/-- **A norm-convergent series.**  `HasSum` is the form that composes with Mathlib's
Neumann-series API: `hasSum_geometric_of_norm_lt_one` produces
`HasSum (fun n => x ^ n) (1 - x)⁻¹` and `HasSum.mul_left` turns it into
`HasSum (fun n => R * (Σ * R) ^ n) (R * (1 - Σ * R)⁻¹)`, which is exactly the resolvent of a
bounded perturbation.  Only the partial sums are used, through
`isTwoPositive_dualMapL_of_tendsto` along `atTop` on `Finset κ`. -/
theorem isTwoPositive_dualMapL_of_hasSum (b : HilbertBasis ι ℂ H) {κ : Type*}
    {Ψn : κ → TraceClassOp H →L[ℂ] TraceClassOp H} {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hTwo : ∀ i, IsTwoPositive (dualMapL b (Ψn i))) (hsum : HasSum Ψn Ψ) :
    IsTwoPositive (dualMapL b Ψ) := by
  have hten : Filter.Tendsto (fun s : Finset κ => ∑ i ∈ s, Ψn i) Filter.atTop (nhds Ψ) := hsum
  refine isTwoPositive_dualMapL_of_tendsto b (l := Filter.atTop)
    (Ψn := fun s : Finset κ => ∑ i ∈ s, Ψn i)
    (fun s => isTwoPositive_dualMapL_sum b fun i _ => hTwo i) fun T => ?_
  have h := ((ContinuousLinearMap.apply ℂ (TraceClassOp H) T).continuous.tendsto Ψ).comp hten
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, sum_apply] using h

open OperatorPositiveMap in
/-- **A summable family.**  The `tsum` form of `isTwoPositive_dualMapL_of_hasSum`. -/
theorem isTwoPositive_dualMapL_tsum (b : HilbertBasis ι ℂ H) {κ : Type*}
    {Ψn : κ → TraceClassOp H →L[ℂ] TraceClassOp H}
    (hTwo : ∀ i, IsTwoPositive (dualMapL b (Ψn i))) (hsum : Summable Ψn) :
    IsTwoPositive (dualMapL b (∑' i, Ψn i)) :=
  isTwoPositive_dualMapL_of_hasSum b hTwo hsum.hasSum

/-! ### The dual of a Kraus sandwich -/

/-- **`tr ((A x A⋆) V) = tr (x (A⋆ V A))`.** -/
theorem trace_mul_sandwich_star (A V : H →L[ℂ] H) (T : TraceClassOp H) :
    trace ((sandwich A (star A) T).toCLM * V) = trace (T.toCLM * (star A * V * A)) := by
  have h1 : (sandwich A (star A) T).toCLM * V = (sandwich A (star A * V) T).toCLM := by
    rw [toCLM_sandwich, toCLM_sandwich]
    noncomm_ring
  rw [h1, trace_sandwich]
  exact (trace_mul_comm T.isTraceClass _).symm

/-- **The dual of the Kraus map `x ↦ A x A⋆` is `V ↦ A⋆ V A`.** -/
theorem dualMap_sandwich_star (b : HilbertBasis ι ℂ H) (A V : H →L[ℂ] H) :
    dualMap (sandwich A (star A)) V = star A * V * A := by
  refine pairing_injective ?_
  rw [pairing_dualMap b]
  refine ContinuousLinearMap.ext fun T => ?_
  rw [ContinuousLinearMap.comp_apply, pairing_apply, pairing_apply]
  exact trace_mul_sandwich_star A V T

/-- **The dual of `x ↦ A x A⋆` is the sandwich `V ↦ A⋆ V A` of
`OperatorPositiveMap.sandwichCLM`.** -/
theorem dualMapL_sandwich_star (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    dualMapL b (sandwich A (star A)) = OperatorPositiveMap.sandwichCLM A :=
  ContinuousLinearMap.ext fun V => by
    rw [dualMapL_apply, dualMap_sandwich_star b, OperatorPositiveMap.sandwichCLM_apply]

open OperatorPositiveMap in
/-- **The dual of a single Kraus sandwich is 2-positive.** -/
theorem isTwoPositive_dualMapL_sandwich_star (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    IsTwoPositive (dualMapL b (sandwich A (star A))) := by
  rw [dualMapL_sandwich_star b A]
  exact isTwoPositive_sandwichCLM A

end TraceClassOp
