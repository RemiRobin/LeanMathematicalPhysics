/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Unbounded inverses of compact self-adjoint operators

An injective bounded self-adjoint operator `R` has dense range.  Its inverse on its range is
therefore a densely defined closed self-adjoint operator.  This file packages that elementary
bridge between the bounded compact spectral theorem and unbounded operators.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace CompactResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unbounded inverse of a bounded operator, with domain exactly its range. -/
def inversePMap (R : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  (R.toLinearMap.toPMap ⊤).inverse

omit [CompleteSpace H] in
private theorem toPMap_ker_eq_bot {R : H →L[ℂ] H} (hR : Function.Injective R) :
    LinearMap.ker (R.toLinearMap.toPMap ⊤).toFun = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply hR
  change R (x : H) = R 0
  change R (x : H) = 0 at hx
  simpa using hx

omit [CompleteSpace H] in
@[simp]
theorem domain_inversePMap (R : H →L[ℂ] H) :
    (inversePMap R).domain = LinearMap.range R.toLinearMap := by
  rw [inversePMap, LinearPMap.inverse_domain]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, Submodule.mem_top⟩, hy⟩

omit [CompleteSpace H] in
theorem mem_domain_inversePMap_iff (R : H →L[ℂ] H) {x : H} :
    x ∈ (inversePMap R).domain ↔ x ∈ LinearMap.range R.toLinearMap := by
  rw [domain_inversePMap]

omit [CompleteSpace H] in
theorem mem_domain_inversePMap_apply (R : H →L[ℂ] H) (x : H) :
    R x ∈ (inversePMap R).domain := by
  rw [domain_inversePMap]
  exact ⟨x, rfl⟩

omit [CompleteSpace H] in
@[simp]
theorem inversePMap_apply_apply {R : H →L[ℂ] H} (hR : Function.Injective R) (x : H) :
    inversePMap R ⟨R x, mem_domain_inversePMap_apply R x⟩ = x := by
  change (R.toLinearMap.toPMap ⊤).inverse _ = x
  let x' : (R.toLinearMap.toPMap ⊤).domain := ⟨x, Submodule.mem_top⟩
  exact LinearPMap.inverse_apply_eq (toPMap_ker_eq_bot hR) (x := x') rfl

omit [CompleteSpace H] in
@[simp]
theorem apply_inversePMap {R : H →L[ℂ] H} (hR : Function.Injective R)
    (x : (inversePMap R).domain) : R (inversePMap R x) = x := by
  have hx : (x : H) ∈ LinearMap.range R.toLinearMap := by
    simpa only [← domain_inversePMap] using x.property
  obtain ⟨y, hy⟩ := hx
  have hxy : x = ⟨R y, mem_domain_inversePMap_apply R y⟩ := Subtype.ext hy.symm
  rw [hxy, inversePMap_apply_apply hR]

/-- The range of an injective self-adjoint bounded operator is dense. -/
theorem dense_range {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (hinj : Function.Injective R) :
    Dense (LinearMap.range R.toLinearMap : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hR.adjoint_eq,
    ← R.orthogonal_ker]
  rw [show R.ker = ⊥ from LinearMap.ker_eq_bot'.2 (fun x hx ↦ hinj (hx.trans (map_zero R).symm))]
  simp

/-- The unbounded inverse has dense domain. -/
theorem dense_domain {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (hinj : Function.Injective R) :
    Dense ((inversePMap R).domain : Set H) := by
  rw [domain_inversePMap]
  exact dense_range hR hinj

omit [CompleteSpace H] in
private theorem toPMap_isClosed (R : H →L[ℂ] H) :
    (R.toLinearMap.toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : ((R.toLinearMap.toPMap ⊤).graph : Set (H × H)) =
      {p | R p.1 = p.2} := by
    ext p
    simp [LinearPMap.mem_graph_iff]
  rw [hgraph]
  exact isClosed_eq (R.continuous.comp continuous_fst) continuous_snd

omit [CompleteSpace H] in
/-- The inverse on the range of an injective bounded operator is closed. -/
theorem isClosed {R : H →L[ℂ] H} (hR : Function.Injective R) :
    (inversePMap R).IsClosed := by
  rw [inversePMap, LinearPMap.inverse_closed_iff (toPMap_ker_eq_bot hR)]
  exact toPMap_isClosed R

/-- The inverse of a self-adjoint bounded operator is formally self-adjoint on its range. -/
theorem isFormalAdjoint_self {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) :
    (inversePMap R).IsFormalAdjoint (inversePMap R) := by
  intro x y
  rw [← apply_inversePMap hinj x, ← apply_inversePMap hinj y]
  exact (hR.isSymmetric _ _).symm

private theorem adjoint_coe_eq_apply {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (y : (inversePMap R).adjoint.domain) :
    (y : H) = R ((inversePMap R).adjoint y) := by
  have hfund := LinearPMap.adjoint_isFormalAdjoint (T := inversePMap R) (dense_domain hR hinj)
  apply ext_inner_right ℂ
  intro u
  calc
    inner ℂ (y : H) u = inner ℂ (y : H)
        (inversePMap R ⟨R u, mem_domain_inversePMap_apply R u⟩) := by
      rw [inversePMap_apply_apply hinj]
    _ = inner ℂ ((inversePMap R).adjoint y) (R u) :=
      (hfund y ⟨R u, mem_domain_inversePMap_apply R u⟩).symm
    _ = inner ℂ (R ((inversePMap R).adjoint y)) u := (hR.isSymmetric _ _).symm

/-- The inverse on the range of an injective self-adjoint bounded operator is self-adjoint. -/
theorem isSelfAdjoint {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) : IsSelfAdjoint (inversePMap R) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro y hy
      let y' : (inversePMap R).adjoint.domain := ⟨y, hy⟩
      have hy' := adjoint_coe_eq_apply hR hinj y'
      change y = R ((inversePMap R).adjoint y') at hy'
      change y ∈ (inversePMap R).domain
      rw [hy']
      exact mem_domain_inversePMap_apply R ((inversePMap R).adjoint y')
    · intro y y' hyy'
      apply hinj
      rw [apply_inversePMap hinj]
      rw [← hyy', adjoint_coe_eq_apply hR hinj y]
  · exact (isFormalAdjoint_self hR hinj).le_adjoint (dense_domain hR hinj)

omit [CompleteSpace H] in
/-- A nonzero eigenvalue of `R` becomes its reciprocal for the unbounded inverse.

The existential witness records that the eigenvector lies in the domain of `inversePMap R`.
-/
theorem apply_eq_smul_iff_inversePMap_apply_eq_inv_smul {R : H →L[ℂ] H}
    (hinj : Function.Injective R) {v : H} {mu : ℂ} (hmu : mu ≠ 0) :
    R v = mu • v ↔
      ∃ hv : v ∈ (inversePMap R).domain, inversePMap R ⟨v, hv⟩ = mu⁻¹ • v := by
  constructor
  · intro hev
    have hrepr : v = R (mu⁻¹ • v) := by
      rw [map_smul, hev, smul_smul]
      simp [hmu]
    have hv : v ∈ (inversePMap R).domain := by
      rw [hrepr]
      exact mem_domain_inversePMap_apply R (mu⁻¹ • v)
    refine ⟨hv, ?_⟩
    apply hinj
    rw [apply_inversePMap hinj]
    rw [map_smul, hev, smul_smul]
    simp [hmu]
  · rintro ⟨hv, hev⟩
    have hscaled : mu⁻¹ • R v = v := by
      rw [← map_smul, ← hev, apply_inversePMap hinj]
    calc
      R v = mu • (mu⁻¹ • R v) := by simp [smul_smul, hmu]
      _ = mu • v := by rw [hscaled]

/-- The nonzero eigenspaces of an injective compact self-adjoint operator have dense span.

Together with `apply_eq_smul_iff_inversePMap_apply_eq_inv_smul`, these are precisely the
eigenspaces of the unbounded inverse, with reciprocal eigenvalues.
-/
theorem orthogonalComplement_iSup_nonzero_eigenspaces_eq_bot {R : H →L[ℂ] H}
    (hcompact : IsCompactOperator R) (hR : IsSelfAdjoint R) (hinj : Function.Injective R) :
    ((⨆ mu : {z : ℂ // z ≠ 0},
      Module.End.eigenspace (R.toLinearMap : Module.End ℂ H) mu.1) : Submodule ℂ H)ᗮ = ⊥ := by
  have hker : R.ker = ⊥ :=
    LinearMap.ker_eq_bot'.2 (fun x hx ↦ hinj (hx.trans (map_zero R).symm))
  have heq :
      (⨆ mu : {z : ℂ // z ≠ 0},
        Module.End.eigenspace (R.toLinearMap : Module.End ℂ H) mu.1) =
        ⨆ mu : ℂ, Module.End.eigenspace (R.toLinearMap : Module.End ℂ H) mu := by
    apply le_antisymm
    · refine iSup_le fun mu ↦ ?_
      exact le_iSup (fun z : ℂ ↦
        Module.End.eigenspace (R.toLinearMap : Module.End ℂ H) z) mu.1
    · refine iSup_le fun mu ↦ ?_
      by_cases hmu : mu = 0
      · subst mu
        simp [Module.End.eigenspace_zero, hker]
      · exact le_iSup (fun z : {z : ℂ // z ≠ 0} ↦
          Module.End.eigenspace (R.toLinearMap : Module.End ℂ H) z.1) ⟨mu, hmu⟩
  rw [heq]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    hcompact hR.isSymmetric

/-- Every nonzero eigenspace of a compact operator is finite-dimensional.  For an injective
self-adjoint `R`, the preceding reciprocal-eigenvalue theorem identifies these with the
eigenspaces of `inversePMap R`. -/
theorem finiteDimensional_eigenspace {R : H →L[ℂ] H}
    (hcompact : IsCompactOperator R) (mu : ℂ) (hmu : mu ≠ 0) :
    FiniteDimensional ℂ
      (Module.End.eigenspace (R.toLinearMap : Module.End ℂ H) mu) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hcompact mu hmu

end CompactResolvent
