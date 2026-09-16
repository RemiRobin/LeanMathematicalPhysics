/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.Integral
import Mathlib.Analysis.Convex.Integral

/-!
# Cores for the generator of a `C₀`-semigroup

The generator `A` of a `C₀`-semigroup is an unbounded operator, and its exact domain `D(A)` is
almost never known explicitly.  What one *can* usually exhibit is a smaller, concrete subspace
`D ⊆ D(A)` on which the generator is computable.  Such a `D` determines `A` completely — it is a
**core** — as soon as it is dense and invariant under the semigroup.  This is Proposition II.1.7
of Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.

## Main results

* `LinearPMap.hasCore_of_graph_le` — a criterion for a core in terms of graphs: for a closed
  operator it suffices that the whole graph lie in the closure of the graph of the restriction.
* `LinearPMap.mem_graph_of_mem_graph_closure` — a continuous map carrying the graph of `A` into
  the graph of a *closed* `B` carries the graph of `A.closure` there too.
* `LinearPMap.snd_eq_of_mem_graph` — the graph of a partial map is the graph of a function.
* `C0Semigroup.graphClosure` — the graph-norm closure of `D`, as a closed subspace of `E × E`.
* `C0Semigroup.mem_graphClosure_average` — the heart of the matter: for *every* `x : E` and every
  `t > 0`, the pair `(t⁻¹ ∫₀ᵗ T s x ds, t⁻¹ (T t x - x))` lies in `graphClosure`.
* `C0Semigroup.hasCore_of_invariant` — **Engel–Nagel II.1.7**: a dense, invariant subspace of
  `D(A)` is a core for `A`.
* `C0Semigroup.exists_seq_tendsto_generator` — the sequential form of the conclusion: every
  point of `D(A)` is a graph-norm limit of points of `D`.

## Implementation notes

The textbook proof approximates `x ∈ D(A)` by `t⁻¹ ∫₀ᵗ T s yₙ ds` with `yₙ ∈ D`, and argues that
these integrals lie in the graph-norm closure of `D` because their Riemann sums do.  Riemann sums
are avoided here: the graph-norm closure of `D` *is* a closed subspace `Γ` of `E × E` (the closure
of the graph of `A` restricted to `D`), the integrand `s ↦ (T s y, T s (A y))` is a continuous
function with values in `Γ`, and the average of such a function stays in `Γ` because a closed
subspace is a closed convex set (`Convex.set_average_mem`).

Two limits then finish the proof, and no diagonal argument is needed because `Γ` is closed:
first `n → ∞` at fixed `t` (density of `D`), then `t → 0⁺` (the two limits defining the
generator).
-/

open Filter Topology Set MeasureTheory

namespace LinearPMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **A criterion for a core, in terms of graphs.**  If `f` is closed, `S ≤ f.domain`, and the
graph of `f` is contained in the closure of the graph of the restriction of `f` to `S`, then `S`
is a core of `f`.

The reverse inclusion is automatic: the closure of the graph of the restriction is the smallest
closed subspace containing it, and the graph of `f` is one such. -/
theorem hasCore_of_graph_le {f : E →ₗ.[𝕜] E} (hf : f.IsClosed) {S : Submodule 𝕜 E}
    (hS : S ≤ f.domain) (hle : f.graph ≤ (f.domRestrict S).graph.topologicalClosure) :
    f.HasCore S := by
  have hres : (f.domRestrict S).IsClosable :=
    hf.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨hS, LinearPMap.eq_of_eq_graph ?_⟩
  rw [← hres.graph_closure_eq_closure_graph]
  exact le_antisymm (Submodule.topologicalClosure_minimal _
    (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hf) hle

/-- The graph of a partial map is the graph of a *function*: two points of the graph with the
same first coordinate have the same second coordinate. -/
theorem snd_eq_of_mem_graph {f : E →ₗ.[𝕜] E} {a c₁ c₂ : E} (h1 : (a, c₁) ∈ f.graph)
    (h2 : (a, c₂) ∈ f.graph) : c₁ = c₂ := by
  obtain ⟨z₁, hz₁, hv₁⟩ := (LinearPMap.mem_graph_iff f).mp h1
  obtain ⟨z₂, hz₂, hv₂⟩ := (LinearPMap.mem_graph_iff f).mp h2
  have hz : z₁ = z₂ := Subtype.ext ((hz₁ : (z₁ : E) = a).trans (hz₂ : (z₂ : E) = a).symm)
  have e1 : f z₁ = c₁ := hv₁
  have e2 : f z₂ = c₂ := hv₂
  rw [← e1, ← e2, hz]

section Intertwine

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **A continuous map that carries the graph of `A` into the graph of a *closed* `B` carries
the graph of `A.closure` there too** — the graph of the closure being the topological closure
of the graph. -/
theorem mem_graph_of_mem_graph_closure {A : X →ₗ.[𝕜] X} {B : Y →ₗ.[𝕜] Y} (F : X × X → Y × Y)
    (hF : Continuous F) (hA : A.IsClosable) (hB : B.IsClosed)
    (hmap : ∀ p ∈ A.graph, F p ∈ B.graph)
    {p : X × X} (hp : p ∈ A.closure.graph) : F p ∈ B.graph := by
  rw [← hA.graph_closure_eq_closure_graph] at hp
  have h1 : F p ∈ _root_.closure (F '' (A.graph : Set (X × X))) :=
    image_closure_subset_closure_image hF (mem_image_of_mem _ hp)
  refine _root_.closure_minimal ?_ hB h1
  rintro _ ⟨q, hq, rfl⟩
  exact hmap q hq

end Intertwine

end LinearPMap

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] (T : C0Semigroup 𝕜 E)
  (D : Submodule 𝕜 E)

/-- The **graph-norm closure of `D`**, as a closed subspace of `E × E`: the closure of the graph
of the generator restricted to `D`.  A pair `(x, y)` lies in it exactly when `x` is a limit of
points `xₙ ∈ D` along which `A xₙ → y`. -/
noncomputable def graphClosure : Submodule 𝕜 (E × E) :=
  (T.generator.domRestrict D).graph.topologicalClosure

variable {T D}

omit [CompleteSpace E] in
lemma graphClosure_def :
    T.graphClosure D = (T.generator.domRestrict D).graph.topologicalClosure := rfl

omit [CompleteSpace E] in
lemma isClosed_graphClosure : IsClosed ((T.graphClosure D : Submodule 𝕜 (E × E)) : Set (E × E)) :=
  Submodule.isClosed_topologicalClosure _

omit [CompleteSpace E] in
/-- Membership in `graphClosure` is membership in the closure of the graph, as a set. -/
lemma mem_graphClosure_iff {p : E × E} :
    p ∈ T.graphClosure D ↔ p ∈ closure ((T.generator.domRestrict D).graph : Set (E × E)) := by
  rw [graphClosure_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]

omit [CompleteSpace E] in
/-- A pair `(x, y)` with `x ∈ D` and `A x = y` lies in `graphClosure`. -/
lemma mem_graphClosure_of_hasGeneratorAt (hD : D ≤ T.genDomain) {x y : E} (hx : x ∈ D)
    (hxy : T.HasGeneratorAt x y) : (x, y) ∈ T.graphClosure D := by
  have hmem : x ∈ (T.generator.domRestrict D).domain := by
    rw [LinearPMap.domRestrict_domain]
    exact ⟨hx, hD hx⟩
  have hval : (T.generator.domRestrict D) ⟨x, hmem⟩ = T.generator ⟨x, hD hx⟩ :=
    LinearPMap.domRestrict_apply rfl
  refine Submodule.le_topologicalClosure _ ?_
  rw [LinearPMap.mem_graph_iff]
  refine ⟨⟨x, hmem⟩, rfl, ?_⟩
  rw [hval]
  exact T.generator_eq hxy

omit [CompleteSpace E] in
/-- The graph-norm closure of `D` is convex as a real subset: it is a `𝕜`-submodule, hence a
real one. -/
lemma convex_graphClosure :
    Convex ℝ ((T.graphClosure D : Submodule 𝕜 (E × E)) : Set (E × E)) := by
  have h := (Submodule.restrictScalars ℝ (T.graphClosure D)).convex
  rwa [Submodule.coe_restrictScalars] at h

section Average

/-- **The averaged orbit of a point of `D` stays in the graph-norm closure of `D`.**

For `y ∈ D` and `t > 0`, the integrand `s ↦ (T s y, T s (A y))` takes its values in the graph of
the restriction of `A` to `D` — by invariance of `D`, and because the semigroup commutes with its
generator — so its average over `(0, t]` lies in the closed convex set `graphClosure`.  The second
component of the average is `t⁻¹ (T t y - y)` by the fundamental identity `sub_eq_integral`. -/
theorem mem_graphClosure_average_of_mem (hD : D ≤ T.genDomain)
    (hinv : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ D, T s x ∈ D) {y z : E} (hy : y ∈ D)
    (hyz : T.HasGeneratorAt y z) {t : ℝ} (ht : 0 < t) :
    (t⁻¹ • ∫ s in (0 : ℝ)..t, T s y, t⁻¹ • (T t y - y)) ∈ T.graphClosure D := by
  have hiy : IntegrableOn (fun s => T s y) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (T.intervalIntegrable_apply y le_rfl ht.le)
  have hiz : IntegrableOn (fun s => T s z) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (T.intervalIntegrable_apply z le_rfl ht.le)
  -- The integrand takes its values in the graph-norm closure of `D`.
  have hmem : ∀ s ∈ Ioc (0 : ℝ) t,
      ((T s y, T s z) : E × E) ∈ ((T.graphClosure D : Submodule 𝕜 (E × E)) : Set (E × E)) :=
    fun s hs => mem_graphClosure_of_hasGeneratorAt hD (hinv s hs.1.le y hy) (hyz.apply T hs.1.le)
  have hvol : volume (Ioc (0 : ℝ) t) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    simpa using ht
  have hvol' : volume (Ioc (0 : ℝ) t) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  -- The average of a continuous function with values in a closed subspace stays there.
  have havg := convex_graphClosure.set_average_mem isClosed_graphClosure hvol hvol'
    (ae_restrict_of_forall_mem measurableSet_Ioc hmem) (hiy.prodMk hiz)
  -- Identify the average.
  have hreal : (volume.real (Ioc (0 : ℝ) t)) = t := by
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le]
  rw [setAverage_eq, hreal, integral_pair hiy hiz] at havg
  have h1 : ∫ s in Ioc (0 : ℝ) t, T s y = ∫ s in (0 : ℝ)..t, T s y :=
    (intervalIntegral.integral_of_le ht.le).symm
  have h2 : ∫ s in Ioc (0 : ℝ) t, T s z = T t y - y := by
    rw [← intervalIntegral.integral_of_le ht.le, ← T.sub_eq_integral hyz ht.le]
  rw [h1, h2, Prod.smul_mk] at havg
  exact havg

/-- **The averaged orbit of an arbitrary point stays in the graph-norm closure of `D`**, as soon
as `D` is dense: perturb the initial vector inside `D` and pass to the limit. -/
theorem mem_graphClosure_average (hD : D ≤ T.genDomain) (hdense : Dense (D : Set E))
    (hinv : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ D, T s x ∈ D) (x : E) {t : ℝ} (ht : 0 < t) :
    (t⁻¹ • ∫ s in (0 : ℝ)..t, T s x, t⁻¹ • (T t x - x)) ∈ T.graphClosure D := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp (hdense x)
  have hstep : ∀ n, ((t⁻¹ • ∫ s in (0 : ℝ)..t, T s (u n), t⁻¹ • (T t (u n) - u n)) : E × E)
      ∈ ((T.graphClosure D : Submodule 𝕜 (E × E)) : Set (E × E)) := fun n =>
    mem_graphClosure_average_of_mem hD hinv (hu n)
      (T.hasGeneratorAt_generator ⟨u n, hD (hu n)⟩) ht
  have hlim1 : Tendsto (fun n => t⁻¹ • ∫ s in (0 : ℝ)..t, T s (u n)) atTop
      (𝓝 (t⁻¹ • ∫ s in (0 : ℝ)..t, T s x)) :=
    (T.tendsto_integral_of_tendsto hux ht.le).const_smul _
  have hlim2 : Tendsto (fun n => t⁻¹ • (T t (u n) - u n)) atTop (𝓝 (t⁻¹ • (T t x - x))) :=
    ((((T t).continuous.tendsto x).comp hux).sub hux).const_smul _
  have hcl := mem_closure_of_tendsto (hlim1.prodMk_nhds hlim2) (Eventually.of_forall hstep)
  rwa [isClosed_graphClosure.closure_eq] at hcl

end Average

/-- **The whole graph of the generator lies in the graph-norm closure of `D`.**

Let `t → 0⁺` in `mem_graphClosure_average`: the first component tends to `x` by the averaging
theorem, and the second is exactly the difference quotient defining the generator. -/
theorem generator_graph_le_graphClosure (hD : D ≤ T.genDomain) (hdense : Dense (D : Set E))
    (hinv : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ D, T s x ∈ D) :
    T.generator.graph ≤ T.graphClosure D := by
  intro p hp
  obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).mp hp
  have hgen : T.HasGeneratorAt p.1 p.2 := by
    rw [← hw1, ← hw2]
    exact T.hasGeneratorAt_generator w
  have hA : Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, T s p.1) (𝓝[>] (0 : ℝ)) (𝓝 p.1) := by
    have h := T.tendsto_average_apply p.1 (le_refl (0 : ℝ))
    rw [T.apply_zero] at h
    simpa using h
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((t⁻¹ • ∫ s in (0 : ℝ)..t, T s p.1, t⁻¹ • (T t p.1 - p.1)) : E × E)
        ∈ ((T.graphClosure D : Submodule 𝕜 (E × E)) : Set (E × E)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using
      mem_graphClosure_average hD hdense hinv p.1 ht
  have hcl := mem_closure_of_tendsto (hA.prodMk_nhds hgen) hmem
  rw [isClosed_graphClosure.closure_eq] at hcl
  simpa using hcl

/-- **Engel–Nagel, Proposition II.1.7.**  A subspace `D` of the domain of the generator which is
dense in `E` and invariant under the semigroup is a **core** for the generator: the generator is
the closure of its restriction to `D`.

This is the standard way to pin down the generator of a semigroup: one rarely knows `D(A)`, but
one often knows a dense invariant subspace on which `A` acts by an explicit formula. -/
theorem hasCore_of_invariant (hD : D ≤ T.genDomain) (hdense : Dense (D : Set E))
    (hinv : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ D, T s x ∈ D) :
    T.generator.HasCore D :=
  LinearPMap.hasCore_of_graph_le T.isClosed_generator hD
    (generator_graph_le_graphClosure hD hdense hinv)

/-- **The sequential form of the core property.**  Every point `x` of the domain of the generator
is a limit of points `uₙ ∈ D` along which the generator converges too: `uₙ → x` and
`A uₙ → A x`.  This is the form in which a core is used in practice. -/
theorem exists_seq_tendsto_generator (hD : D ≤ T.genDomain) (hdense : Dense (D : Set E))
    (hinv : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ D, T s x ∈ D) (x : T.genDomain) :
    ∃ u : ℕ → E, ∃ v : ℕ → E, (∀ n, u n ∈ D) ∧ (∀ n, T.HasGeneratorAt (u n) (v n)) ∧
      Tendsto u atTop (𝓝 (x : E)) ∧ Tendsto v atTop (𝓝 (T.generator x)) := by
  have hgraph : (((x : E), T.generator x) : E × E) ∈ T.generator.graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨x, rfl, rfl⟩
  have hmem := mem_graphClosure_iff.mp
    (generator_graph_le_graphClosure hD hdense hinv hgraph)
  obtain ⟨p, hp, hpx⟩ := mem_closure_iff_seq_limit.mp hmem
  have hkey : ∀ n, (p n).1 ∈ D ∧ T.HasGeneratorAt (p n).1 (p n).2 := by
    intro n
    obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).mp (hp n)
    have hdom : ((T.generator.domRestrict D).domain : Submodule 𝕜 E) ≤ D ⊓ T.generator.domain :=
      le_of_eq (LinearPMap.domRestrict_domain _)
    have hw : (w : E) ∈ D ⊓ T.generator.domain := hdom w.2
    have hval : (T.generator.domRestrict D) w = T.generator ⟨(w : E), hw.2⟩ :=
      LinearPMap.domRestrict_apply rfl
    refine ⟨hw1 ▸ hw.1, ?_⟩
    rw [← hw1, ← hw2, hval]
    exact T.hasGeneratorAt_generator ⟨(w : E), hw.2⟩
  exact ⟨fun n => (p n).1, fun n => (p n).2, fun n => (hkey n).1, fun n => (hkey n).2,
    (continuous_fst.tendsto _).comp hpx, (continuous_snd.tendsto _).comp hpx⟩

end C0Semigroup
