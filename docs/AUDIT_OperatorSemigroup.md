# Audit: mathematical faithfulness of `MathematicalPhysics/OperatorSemigroup/`

Scope: every definition and theorem *statement* in the twelve files of
`MathematicalPhysics/OperatorSemigroup/` (about 3240 lines), read in dependency order
(`Instances`, `Defs`, `Bounded`, `Integral`, `Dissipative`, `BoundedGenerator`, `Resolvent`,
`Yosida`, `LumerPhillips`, `Neumann`, `Laplace`, `Hilbert`) and compared against
Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations* (EN), Pazy, *Semigroups of
Linear Operators and Applications to PDEs* (P), and Reed–Simon vol. 1–2 (RS).  Proofs were
assumed correct (they build, and `grep sorry` finds `sorry` only inside two docstrings).  Where a
question could be settled by Lean it was: the concrete checks listed at the end were run against
the built library.

## Verdict

The development is faithful semigroup theory and is publishable.  `C0Semigroup`, the generator,
`ω`-quasi-dissipativity, `ω`-quasi-contractivity, the resolvent, the Yosida approximation, the
Laplace-transform resolvent, and the three generation theorems all mean what a working analyst
would expect, with the shift convention `lam + ω` used consistently at every one of its six use
sites.  Nothing is vacuous, nothing is trivially satisfiable, and the junk values (`res` below
`ω`, `limFun` at negative times, the Bochner integral in `laplaceFun`) are guarded by
hypotheses in every statement that touches them.  **No critical findings.**  There are several
*notable* points a reader should know about — the most consequential being that "the generator
determines the semigroup" is necessarily stated pointwise for `t ≥ 0` because the `ℝ`-indexing
makes the object-level equality `T = S` false, and that `lumer_phillips` carries an `IsClosable`
hypothesis the textbooks derive — plus a handful of stale docstrings that would mislead a
reader about the completeness of the development and about Mathlib's instance coverage.

## Findings

### Notable

**N1 — FIXED (2026-09-15), by option (b).** `C0Semigroup` now carries the normalising field
`map_neg' : ∀ t < 0, toFun t = 1`; `C0Semigroup.ext` compares semigroups at non-negative times
only; `ext_of_generator_eq` concludes `T = S` and `generator_injective` follows. The only
construction that had to change was `ofBounded`, now `exp (max t 0 • B)`; `limSemigroup`
already truncated. `tendsto_trotter_ofBounded` is now stated for `t ≥ 0` (the `exp`-level
`tendsto_exp_trotter` keeps all real `t`). Original finding below.

**N1. `ext_of_generator_eq` cannot be upgraded to `T = S`, and the file does not say so.**
`Laplace.lean:544–545` proves `T.generator = S.generator → ∀ t ≥ 0, T t = S t`.  Textbooks (EN
Thm II.1.4, P Thm 1.2.6) phrase the conclusion as "the semigroup is uniquely determined".  Because
`C0Semigroup` is indexed by `ℝ` with unconstrained values at `t < 0` (`Defs.lean:78–87`), two
semigroups can have the same generator and still be unequal as terms.  I verified this in Lean:
on `E = ℂ`, `Ttriv t := 1` and `Tjunk t := if 0 ≤ t then 1 else 0` are both valid
`C0Semigroup`s, satisfy `Ttriv.generator = Tjunk.generator` (both are `0` with domain `⊤`),
and `Ttriv ≠ Tjunk`.  So the pointwise statement is the strongest true one, and there is no
`@[ext]` lemma for `C0Semigroup` (the `FunLike` `coe_injective` compares all of `ℝ`).  This is
the one place the negative-time junk leaks into a published statement.  *Suggested fix:* either
(a) document this at `C0Semigroup` and at `ext_of_generator_eq`, or (b) add a normalising axiom
`toFun t = toFun 0` for `t < 0` (equivalently `toFun t = toFun (max t 0)`) so that
`C0Semigroup` becomes extensional on `[0, ∞)`, then prove `T = S`.  `limFun` already truncates,
and `ofBounded` would only need `exp (max t 0 • B)`.  Also add an `ext` lemma either way.

**N2 — FIXED (2026-09-15).** `LinearPMap.IsQuasiDissipative.isClosable` is now proved in
`Dissipative.lean`, and both hypotheses are gone: `lumer_phillips` derives closability from
density, and `IsQuasiDissipative.closure` drops it outright (when `A` is not closable
`A.closure = A` by `LinearPMap.closure_def'`, so the conclusion is the hypothesis).  Original
finding below.

**N2. `lumer_phillips` and `IsQuasiDissipative.closure` assume `A.IsClosable`, which the
textbooks derive.**  `Laplace.lean:648–651` and `Laplace.lean:567–568`.  EN Prop. II.3.14(iv)
and P Thm 1.4.5(c): a densely defined dissipative operator is automatically closable, and its
closure is dissipative.  The same holds for `ω`-quasi-dissipative `A` (apply it to `A - ω`).
The formal `lumer_phillips` therefore has one hypothesis more than EN Thm II.3.15; it is not
wrong (the hypothesis is used, in both directions), but a user must supply a proof of
closability that the theory says is free.  Note also that Mathlib's `LinearPMap.closure` is junk
(`= A`) when `A` is not closable, so dropping `hcl` without proving closability would silently
change the meaning.  *Suggested fix:* prove
`IsQuasiDissipative.isClosable (hdense : Dense A.domain) : A.IsClosable` (the standard argument:
if `xₙ → 0`, `A xₙ → y`, dissipativity applied to `xₙ + t z` for `z ∈ D(A)` gives
`‖y - t A z‖ ≥ ...`, forcing `y ⊥ D(A)` in the sense `‖y‖ ≤ ‖y - tAz‖/... → y = 0`), and remove
`hcl` from both statements.

**N3. `hille_yosida` is the quasi-contractive (`M = 1`) Hille–Yosida, not the general
`‖T t‖ ≤ M e^{ωt}` characterisation.**  `Laplace.lean:593–598`.  The statement is exactly EN
Thm II.3.5 + Cor. II.3.6 (and P Cor. 1.3.8): closed, densely defined, `(ω, ∞) ⊂ ρ(A)` with
`‖R(λ,A)‖ ≤ (λ - ω)⁻¹`, expressed here as bijectivity of `lam - A` on `D(A)` plus
`(lam - ω)‖x‖ ≤ ‖lam x - A x‖`.  That is the theorem the name denotes in EN, so the name is
right.  But the Feller–Miyadera–Phillips form (EN Thm II.3.8, P Thm 1.5.3) with `M > 1` and the
bound `‖R(λ)ⁿ‖ ≤ M/(λ-ω)ⁿ` is *not* covered, and `IsQuasiContraction` (`Dissipative.lean:215`)
hard-wires `M = 1`.  Every `C₀`-semigroup has *some* `(M, ω)` bound (`exists_exp_bound`), but not
necessarily one with `M = 1` in the given norm, so a user with a general semigroup cannot apply
`hille_yosida` to its generator.  *Suggested fix:* say so in the docstring of `hille_yosida` and
of `IsQuasiContraction`.  Relatedly, `eq_zero_of_hasGeneratorAt_smul` (`Integral.lean:480–482`)
takes the `M = 1` bound `‖T s‖ ≤ exp (M s)`; the proof only uses `s = 1` and generalises to
`‖T s‖ ≤ M exp (w s)`, `lam > w + log M` at no cost.

**N4. `IsMQuasiDissipative` is stronger than "m-quasi-dissipative", and its docstring is stale.**
`Resolvent.lean:39–53`.  The structure bundles (i) quasi-dissipativity, (ii) closedness,
(iii) *dense domain*, (iv) dense range of `lam + ω - A` for *every* `lam > 0`.  In the literature
"m-dissipative" means dissipative with `ran(λ - A) = X` for some (hence all) `λ > 0` (EN
Prop. II.3.14(ii), P Thm 1.4.5(a)); dense domain is *not* part of it (it is automatic only in
reflexive spaces, EN Cor. II.3.20) and is genuinely needed here for generation on a general
Banach space.  Closedness follows from (i)+(iv) (EN II.3.14(iii)) and (iv)-for-all follows from
(iv)-for-one — which `Neumann.lean:146–149` (`isMQuasiDissipative_of_dense_quasiRange`) does
prove, so the strong hypothesis is *not* silently doing work; I checked that the only entry point
users are pointed to (`exists_c0Semigroup_of_dense_quasiRange`, `Neumann.lean:164–168`) needs a
single `lam₀`.  The docstring, however, says "Requiring dense range for *every* `lam` … is a
temporary convenience: `dense_quasiRange_of_dense_quasiRange` (still open)", naming a lemma that
does not exist.  *Suggested fix:* rewrite the docstring ("densely defined and `ω`-m-dissipative;
the range condition at all `lam` is redundant, see `isMQuasiDissipative_of_dense_quasiRange`"),
optionally rename to `IsDenselyDefinedMQuasiDissipative` or similar.

**N5. Only right derivatives of orbits are proved.**  `Integral.lean:359–360, 393–394`
(`hasDerivWithinAt_apply`, `hasDerivWithinAt_generator`) give `HasDerivWithinAt … (Ici t) t`.
EN Lemma II.1.3(ii) / P Thm 1.2.4(c) give two-sided differentiability for `t > 0`, with
`d/dt T(t)x = A T(t)x = T(t) A x`.  The docstrings honestly say "right-differentiable", so this
is a gap rather than a misstatement, but a user wanting the classical `HasDerivAt` at `t > 0`
will not find it.  The `A (T t x) = T t (A x)` half is present as `HasGeneratorAt.apply`
(`Integral.lean:343–344`).

**N6. `Instances.lean` misdescribes Mathlib's coverage; the instance is redundant for `ℝ` and
`ℂ` (but there is no diamond).**  `Instances.lean:12–24, 31–33` claims Mathlib "never combines"
`Algebra ℝ (E →L[𝕜] E)` and `NormedSpace ℝ (E →L[𝕜] E)` into a `NormedAlgebra ℝ`.  In fact,
with only Mathlib imported, `#synth NormedAlgebra ℝ (E →L[ℂ] E)` succeeds via
`NormedAlgebra.complexToReal`, and `NormedAlgebra ℝ (E →L[ℝ] E)` via
`ContinuousLinearMap.toNormedAlgebra`.  The claim is true only for an abstract `RCLike 𝕜`.  After
importing the project, `#synth` picks the project's `ContinuousLinearMap.normedAlgebraReal` in
both cases.  I checked with `with_reducible_and_instances rfl` that the project instance is
definitionally equal to Mathlib's in both cases, so there is no diamond and nothing is unsound;
but for a Mathlib PR the docstring must be corrected and a reviewer will ask why the general
instance is not derived by `NormedAlgebra.restrictScalars` from `RCLike`.

### Cosmetic

**C1. Stale "still `sorry`" docstrings.**  `Dissipative.lean:15–16` ("only
`LinearPMap.generates_of_adjoint_quasiDissipative` is still a `sorry`") and `Dissipative.lean:36`
("(still `sorry`)").  The theorem is fully proved in `Hilbert.lean:61–92`; `grep sorry` finds
these two docstrings only.  A reader of the published library would conclude the Hilbert-space
criterion is unproved.  Fix the text.

**C2. `hille_yosida`'s right-hand side includes `A.IsClosed`, which follows from the other
conditions** (a bijection `lam - A : D(A) → E` with bounded inverse has closed graph).  EN and P
include it too, so this is faithful; noting the redundancy in the docstring would help a user
who has to *prove* the RHS.

**C3. `IsQuasiContraction` docstring `Dissipative.lean:213–214`** says "For `ω ≤ 0` this is a
contraction semigroup"; correct, but `IsContraction` is defined as `ω = 0`, so the sentence
could be read as suggesting `IsContraction` covers `ω < 0`.  Minor wording.

**C4. `Hilbert.lean:18–29`** correctly identifies that Prop. 2.8 of Gondolf–Möbus–Rouzé needs
closedness and gives a correct counterexample (`-I` restricted to a dense proper subspace).  The
resulting statement is exactly P Cor. 1.4.4 (with `ω`).  A version concluding about `A.closure`
with no closedness hypothesis would also be true (closure of a densely defined dissipative
operator is closed and dissipative, and `(A.closure)† = A†`), which would recover the paper's
statement as printed; worth a remark since the file frames the paper's statement as false rather
than as a statement about the closure.

## Verified correct

Each item below was compared with the cited source and, where marked `[Lean]`, exercised on a
concrete example in a scratch file against the built library.

*Defs.lean*
- `C0Semigroup` (78–87): `T 0 = 1`, `T (s+t) = T s ∘ T t` for `s, t ≥ 0`, orbits continuous at
  `0` from the right (`𝓝[≥] 0`).  Equivalent to EN Def. I.5.1 / P Def. 1.2.1 on `[0,∞)`: EN
  Prop. I.5.3 says continuity at `0` suffices, and `Bounded.lean:131` (`continuousOn_apply`)
  proves the propagation to `Ici 0`.  Negative-time junk enters no statement except N1.
  `[Lean]` trivial semigroup and `ofBounded (-1)` instantiate it.
- `HasGeneratorAt` (145–146): `t⁻¹ • (T t x - x) → y` along `𝓝[>] 0` — one-sided, punctured,
  real scalar.  EN Def. II.1.2 / P Def. 1.1.  `[Lean]` trivial semigroup: `HasGeneratorAt x 0`;
  `ofBounded (-1)`: `HasGeneratorAt x (-x)`.
- `genDomain` (178–182) is a genuine `Submodule 𝕜 E` (maximal domain); `generator` (190–200) is
  the `Classical.choose` of the unique limit, hence linear, no junk.  `[Lean]` `genDomain = ⊤`
  for the trivial semigroup.

*Bounded.lean*: `exists_bound_near_zero`, `exists_exp_bound` (`∃ M ≥ 1, w`), `exists_bound_Icc`,
`continuousOn_apply` — EN Prop. I.5.5, P Thm 1.2.2.

*Integral.lean*: `tendsto_average_apply`, `hasGeneratorAt_integral` (`A ∫₀ᵗ T s x = T t x - x`),
`dense_genDomain`, `HasGeneratorAt.apply` (`A T(s)x = T(s)Ax`), `hasDerivWithinAt_apply`,
`sub_eq_integral`, `isClosed_generator` (Mathlib `LinearPMap.IsClosed` = closed graph),
`eq_zero_of_hasGeneratorAt_smul` — EN Lemma II.1.3, Thm II.1.4; P Thm 1.2.4, Cor. 1.2.5.

*Dissipative.lean*
- `IsQuasiDissipative ω A` (64–65): `∀ lam > 0, ∀ x ∈ D(A), lam‖x‖ ≤ ‖(lam+ω)x - Ax‖`, i.e.
  `A - ω` dissipative in the sense of EN Def. II.3.13 / P Def. 1.4.1 (after RS/Lumer–Phillips).
  Restated at `73–75` as `(lam - ω)‖x‖ ≤ ‖lam x - A x‖` for `lam > ω`, the resolvent estimate.
  `ω` is on the correct side; `ω = 0` is `IsDissipative`.  `[Lean]` `0 : ℂ →ₗ.[ℂ] ℂ` (domain
  `⊤`) is dissipative and is *not* `(-1)`-quasi-dissipative, as it must not be (`T = 1` is not
  bounded by `e^{-t}`).
- `quasiRange ω lam A` = `ran((lam+ω) - A)` (97–98).  Shift consistent with
  `IsQuasiDissipative` at every use: `isClosed_quasiRange` (120–122), `existsUnique_eq`
  (`Resolvent.lean:62`, via `lam := μ - ω`), `isMQuasiDissipative_of_dense_quasiRange`
  (`Neumann.lean:150`), `hille_yosida` ← (`Laplace.lean:631–635`), `lumer_phillips`
  (`Laplace.lean:667–689`), `shiftMap` (`Hilbert.lean:42–43`).
- `isClosed_quasiRange`, `quasiRange_eq_univ`, `existsUnique_resolvent`, `norm_le_of_resolvent`
  — EN Prop. II.3.14(i)–(iii).
- `IsQuasiContraction ω T` (215–216): `‖T t‖ ≤ e^{ωt}` for `t ≥ 0`, EN's "quasicontractive"
  (Cor. II.3.6).  `[Lean]` trivial semigroup is a contraction and is not `(-1)`-quasi-contractive.
- `isQuasiDissipative_iff_re_inner_le` (253–255): `Re ⟪A x, x⟫ ≤ ω‖x‖²`.  Mathlib's inner
  product is conjugate-linear in the first slot, but `Re ⟪Ax, x⟫ = Re ⟪x, Ax⟫`, so the order is
  immaterial; matches EN Prop. II.3.23 / P Thm 1.4.2 (Hilbert case).

*BoundedGenerator.lean*: `exp_add_of_commute_op`, `norm_exp_le`, `exp_smul_one`,
`hasDerivAt_expOp`, `ofBounded` (`T t = exp(t B)`), `hasGeneratorAt_ofBounded` (generator `B`
on all of `E`) — EN I.3, P Thm 1.1.2.

*Resolvent.lean*: `IsMQuasiDissipative` (see N4), `existsUnique_eq`, `resolvent` with
`norm_resolvent_le : ‖R(μ)‖ ≤ (μ-ω)⁻¹`, `smul_resolvent_sub`, `tendsto_smul_res`
(`μR(μ)z → z`), `res_sub_res` (first resolvent identity), `commute_res`, `yosida`
(`A_μ = μ²R(μ) - μ = μ(μR(μ) - 1)`), `yosida_apply_dom` (`A_μ x = μR(μ)Ax`), `tendsto_yosida`
— EN Lemma II.3.4, P Lemma 1.3.2–1.3.3.  `res` is `0` for `μ ≤ ω` and every statement about it
carries `ω < μ` or is an `atTop` limit.

*Yosida.lean*: `norm_expYosida_le` (`‖e^{tA_μ}‖ ≤ e^{tμω/(μ-ω)}`, the classical bound),
`norm_expYosida_le_uniform` (`≤ e^{2|ω|t}` past `muZero`), `norm_expYosida_sub_le` (Cauchy
estimate) — P proof of Thm 1.3.1, EN proof of Thm II.3.5.  `expYosida μ` is junk for `μ ≤ ω`
and all bounds require `ω < μ` or `muZero ω ≤ μ`.

*LumerPhillips.lean*: `limSemigroup` is a bona fide `C0Semigroup`; `hasGeneratorAt_limSemigroup`
(`A ⊆ B`), `generator_limSemigroup` (`B = A`, via injectivity of `lam - B` and surjectivity of
`lam - A`, EN's standard argument), `isQuasiContraction_limSemigroup` with the *sharp* rate `ω`
(rates `μω/(μ-ω) → ω`), `exists_c0Semigroup`.  `limFun` truncates `t` at `0`; only `limOp t`
for `t ≥ 0` appears in the semigroup axioms, so the truncation is invisible.

*Neumann.lean*: `SurjAt`, `surjAt_of_surjAt` (`|ν-μ| < μ-ω`), `surjAt_of_lt`,
`isMQuasiDissipative_of_dense_quasiRange`, `exists_c0Semigroup_of_dense_quasiRange` — EN
Prop. II.3.14(ii), P Thm 1.4.5(a).  Confirms the single-`lam` form is what users get.

*Laplace.lean*: `HasExpBound M w` (`0 ≤ M`), `laplaceFun` (`∫₀^∞ e^{-λt} T t y`), `laplace` with
`norm_laplace_le : ‖R(λ)‖ ≤ M/(λ-w)`, `hasGeneratorAt_laplaceFun` (`(λ-A)R(λ) = 1`),
`laplaceFun_apply_sub` (`R(λ)(λ-A) = 1` on `D(A)`), `generator_laplace`, `laplace_generator`
— EN Thm II.1.10, P Thm 1.5.3(first half).  `hasGeneratorAt_iff_mem_graph`,
`hasGeneratorAt_congr`, `apply_eq_of_generator_eq`, `ext_of_generator_eq` (see N1).
`IsQuasiDissipative.closure` (see N2).  `hille_yosida` (see N3; direction `→` via Laplace
transform, `←` via Lumer–Phillips at `lam = 1`; bidirectional as in the textbooks).
`lumer_phillips`: bidirectional, about `A.closure`, with `Dense (quasiRange)` rather than
surjectivity — exactly EN Thm II.3.15 (modulo N2).  `[Lean]` `hille_yosida` applied to `A = 0`
on `ℂ` yields the existence of a contraction semigroup with generator `0`, with the RHS
checkable by hand.

*Hilbert.lean*: `shiftMap`, `coe_range_shiftMap`, `generates_of_adjoint_quasiDissipative` —
P Cor. 1.4.4 specialised to Hilbert space with `ω`.  Mathlib's `LinearPMap.adjoint` uses the
convention `⟪A† y, x⟫ = ⟪y, A x⟫` (`adjoint_apply_eq`), which is what the proof's `hkey` feeds
it, so `A† z = (1+ω) z` is derived correctly and dissipativity of `A†` at `lam = 1` kills `z`.

*Instances.lean*: `ContinuousLinearMap.normedAlgebraReal` — `[Lean]` definitionally equal
(`with_reducible_and_instances rfl`) to `NormedAlgebra.complexToReal` for `𝕜 = ℂ` and to
`ContinuousLinearMap.toNormedAlgebra` for `𝕜 = ℝ`; no diamond (see N6 for the docstring).

## Not covered

- Proofs: assumed correct throughout (they type-check without `sorry`).
- Two-sided differentiability of orbits for `t > 0` (N5) — not present, so not checked.
- The general `(M, ω)` Hille–Yosida / Feller–Miyadera–Phillips theorem — not present.
- Whether `IsClosable` is derivable from dense domain plus quasi-dissipativity inside this
  library (N2) — it is a textbook theorem but is not formalised, so I did not attempt it in Lean.
- The application files outside `OperatorSemigroup/` (Lindblad, Fock space, trace class): out of
  scope; in particular I did not check how `generates_of_adjoint_quasiDissipative` is invoked.
- `generates_of_adjoint_quasiDissipative` was not exercised on a concrete *unbounded* example.
- Reed–Simon was used only for the general definitions (RS I §VIII.4, RS II §X.8); the
  `ω`-quasi forms are compared against EN and P, where they are stated.

## Concrete Lean checks performed

All in a scratch file importing `MathematicalPhysics.OperatorSemigroup.Hilbert`, on
`𝕜 = E = ℂ`; all compile with no errors.

1. `Ttriv t := 1` and `Tjunk t := if 0 ≤ t then 1 else 0` are `C0Semigroup ℂ ℂ`.
2. `∀ t ≥ 0, Ttriv t = Tjunk t`, `Ttriv ≠ Tjunk`, and `Ttriv.generator = Tjunk.generator`
   (proved via graph equality and `hasGeneratorAt_iff_mem_graph`).
3. `Ttriv.HasGeneratorAt x 0`, `Tjunk.HasGeneratorAt x 0`, `Ttriv.genDomain = ⊤`.
4. `Ttriv.IsContraction`; `¬ Ttriv.IsQuasiContraction (-1)`.
5. `(0 : ℂ →ₗ.[ℂ] ℂ).domain = ⊤` (by `rfl`); `(0 : ℂ →ₗ.[ℂ] ℂ).IsDissipative`;
   `¬ (0 : ℂ →ₗ.[ℂ] ℂ).IsQuasiDissipative (-1)`.
6. `(ofBounded (-1)).HasGeneratorAt x (-x)`.
7. `∃ T : C0Semigroup ℂ ℂ, T.IsQuasiContraction 0 ∧ T.generator = 0` obtained by *rewriting with*
   `hille_yosida` and discharging the right-hand side directly.
8. `#print` of `LinearPMap.closure`, `LinearPMap.adjoint`, `adjointDomain`, `IsClosed`,
   `IsClosable`, `adjoint_apply_eq` to confirm the Mathlib conventions relied on above.
9. `#synth NormedAlgebra ℝ (E →L[ℂ] E)` with Mathlib alone (finds `NormedAlgebra.complexToReal`)
   and with the project (finds `ContinuousLinearMap.normedAlgebraReal`);
   `with_reducible_and_instances rfl` between the two, for `𝕜 = ℂ` and `𝕜 = ℝ`.
