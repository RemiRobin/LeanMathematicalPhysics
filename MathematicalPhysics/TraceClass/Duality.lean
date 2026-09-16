/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.TraceClass.Approx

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
Every statement that uses surjectivity therefore takes such a basis `b : HilbertBasis ℕ ℂ H`
as an explicit argument, exactly as `QuantumSemigroup/ImplementedCore.lean` does.  The
*definitions* `ofDual` and `dualMap` do not mention `b`; only the proofs that they do what
they should.  (Mathematically `(𝓢¹(H))⋆ = ℬ(H)` needs no separability; what is missing is a
version of `dense_span_rankOneTC` for an arbitrary index type.)

## Main results

* `TraceClassOp.pairing` — `V ↦ (T ↦ tr (T V))`, with `pairing_mkRankOne` and `pairing_add`,
  `pairing_smul`.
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

## What is used from elsewhere

`enorm_trace_mul_le` and `traceNorm_mul_right_le` (`Trace.lean`) give the bound on the
pairing; `hasSum_inner_rankOne_mul` (`Banach.lean`) gives the matrix element;
`dense_span_rankOneTC` (`Approx.lean`) gives surjectivity; `nonneg_of_forall_inner_nonneg`
(`Defs.lean`) turns the positivity statements into statements about matrix units.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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
theorem pairing_ofDual (b : HilbertBasis ℕ ℂ H) : pairing (ofDual φ) = φ := by
  set S : Set (TraceClassOp H) := Set.range fun p : ℕ × ℕ => rankOneTC b p.1 p.2 with hS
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

theorem pairing_surjective (b : HilbertBasis ℕ ℂ H) :
    Function.Surjective (pairing : (H →L[ℂ] H) → TraceClassOp H →L[ℂ] ℂ) :=
  fun φ => ⟨ofDual φ, pairing_ofDual φ b⟩

theorem norm_ofDual (b : HilbertBasis ℕ ℂ H) (φ : TraceClassOp H →L[ℂ] ℂ) :
    ‖ofDual φ‖ = ‖φ‖ := by
  rw [← norm_pairing (ofDual φ), pairing_ofDual φ b]

/-- **`ℬ(H) ≅ (𝓢¹(H))⋆` isometrically and `ℂ`-linearly**, via `V ↦ (T ↦ tr (T V))`. -/
noncomputable def dualEquiv (b : HilbertBasis ℕ ℂ H) :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] (TraceClassOp H →L[ℂ] ℂ) :=
  LinearIsometryEquiv.ofSurjective pairingLI (pairing_surjective b)

@[simp] theorem dualEquiv_apply (b : HilbertBasis ℕ ℂ H) (V : H →L[ℂ] H) :
    dualEquiv b V = pairing V := rfl

@[simp] theorem dualEquiv_symm_apply (b : HilbertBasis ℕ ℂ H) (φ : TraceClassOp H →L[ℂ] ℂ) :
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

theorem pairing_dualMap (b : HilbertBasis ℕ ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) : pairing (dualMap Ψ V) = (pairing V).comp Ψ :=
  pairing_ofDual _ b

/-- **The defining identity of the dual map**: `tr ((Ψ T) V) = tr (T (Ψ⋆ V))`. -/
theorem trace_dualMap (b : HilbertBasis ℕ ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) (T : TraceClassOp H) :
    trace (T.toCLM * dualMap Ψ V) = trace ((Ψ T).toCLM * V) := by
  have h := congrArg (fun ψ => ψ T) (pairing_dualMap b Ψ V)
  simpa using h

theorem norm_dualMap_le (b : HilbertBasis ℕ ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V : H →L[ℂ] H) : ‖dualMap Ψ V‖ ≤ ‖Ψ‖ * ‖V‖ := by
  rw [← norm_pairing (dualMap Ψ V), pairing_dualMap b]
  calc ‖(pairing V).comp Ψ‖ ≤ ‖pairing V‖ * ‖Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖Ψ‖ * ‖V‖ := by rw [norm_pairing]; ring

theorem dualMap_add (b : HilbertBasis ℕ ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (V W : H →L[ℂ] H) : dualMap Ψ (V + W) = dualMap Ψ V + dualMap Ψ W := by
  refine pairing_injective ?_
  rw [pairing_dualMap b, pairing_add, pairing_add, pairing_dualMap b, pairing_dualMap b,
    ContinuousLinearMap.add_comp]

theorem dualMap_smul (b : HilbertBasis ℕ ℂ H) (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H)
    (c : ℂ) (V : H →L[ℂ] H) : dualMap Ψ (c • V) = c • dualMap Ψ V := by
  refine pairing_injective ?_
  rw [pairing_dualMap b, pairing_smul, pairing_smul, pairing_dualMap b,
    ContinuousLinearMap.smul_comp]

/-- The dual map as a **bounded linear map** `ℬ(H) →L[ℂ] ℬ(H)`. -/
noncomputable def dualMapL (b : HilbertBasis ℕ ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := dualMap Ψ
      map_add' := dualMap_add b Ψ
      map_smul' := dualMap_smul b Ψ }
    ‖Ψ‖ (norm_dualMap_le b Ψ)

@[simp] theorem dualMapL_apply (b : HilbertBasis ℕ ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) (V : H →L[ℂ] H) :
    dualMapL b Ψ V = dualMap Ψ V := rfl

theorem norm_dualMapL_le (b : HilbertBasis ℕ ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : ‖dualMapL b Ψ‖ ≤ ‖Ψ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Ψ) _

/-- **`‖Ψ‖ ≤ ‖Ψ⋆‖`** — the direction the contraction argument needs.  By the variational
formula, `‖Ψ T‖₁` is a supremum of `‖tr (V (Ψ T))‖ = ‖tr (T (Ψ⋆ V))‖` over contractions `V`,
and each of those is at most `‖T‖₁ ‖Ψ⋆ V‖ ≤ ‖T‖₁ ‖Ψ⋆‖`. -/
theorem norm_le_norm_dualMapL (b : HilbertBasis ℕ ℂ H)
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
theorem norm_dualMapL (b : HilbertBasis ℕ ℂ H)
    (Ψ : TraceClassOp H →L[ℂ] TraceClassOp H) : ‖dualMapL b Ψ‖ = ‖Ψ‖ :=
  le_antisymm (norm_dualMapL_le b Ψ) (norm_le_norm_dualMapL b Ψ)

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
theorem dualMap_nonneg (b : HilbertBasis ℕ ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
    (hΨ : ∀ T : TraceClassOp H, 0 ≤ T.toCLM → 0 ≤ (Ψ T).toCLM) {V : H →L[ℂ] H} (hV : 0 ≤ V) :
    0 ≤ dualMap Ψ V := by
  refine nonneg_of_forall_inner_nonneg fun u => ?_
  have h1 : inner ℂ u (dualMap Ψ V u) = trace ((Ψ (mkRankOne u u)).toCLM * V) := by
    rw [← pairing_mkRankOne, pairing_apply, toCLM_mkRankOne, ← toCLM_mkRankOne u u,
      trace_dualMap b Ψ V (mkRankOne u u)]
  rw [h1]
  exact trace_mul_nonneg (hΨ _ (by rw [toCLM_mkRankOne]; exact rankOne_self_nonneg u)) hV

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
theorem dualMap_one_le (b : HilbertBasis ℕ ℂ H) {Ψ : TraceClassOp H →L[ℂ] TraceClassOp H}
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

end TraceClassOp
