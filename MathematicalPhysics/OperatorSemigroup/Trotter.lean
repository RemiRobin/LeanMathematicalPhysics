/-
Copyright (c) 2026 Rémi Robin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémi Robin
-/
import MathematicalPhysics.OperatorSemigroup.BoundedGenerator

/-!
# The Trotter product formula for bounded generators

For bounded `A`, `B` on a Banach space `E`,

`exp (t (A + B)) = lim_{n → ∞} (exp ((t/n) A) exp ((t/n) B)) ^ n`

in the **operator norm**, for every real `t`.  This is the elementary half of the Trotter–Kato
theory: with bounded generators no approximation theorem, no resolvent convergence and no
semigroup theory at all are needed — everything is a norm estimate on the exponential series.

## The proof in three lines

Write `X = exp ((t/n)(A+B))` and `Y = exp ((t/n) A) exp ((t/n) B)`.  Then

* `X ^ n = exp (t (A+B))` exactly (`C0Semigroup.exp_smul_pow`);
* `‖X‖, ‖Y‖ ≤ exp (a/n)` with `a = |t| (‖A‖ + ‖B‖)`, so `‖·‖ ^ (n-1) ≤ exp a` uniformly in `n`;
* `‖X - Y‖ = O(n⁻²)`, because both `X` and `Y` equal `1 + (t/n)(A+B)` up to `O(n⁻²)`
  (`C0Semigroup.norm_exp_sub_one_sub_self_le` and `norm_mul_sub_one_sub_add_le`).

The telescoping estimate `norm_pow_sub_pow_le` then gives
`‖X ^ n - Y ^ n‖ ≤ n · exp a · O(n⁻²) = O(n⁻¹)`.

## Main results

* `pow_sub_pow_eq_sum_mul_sub_mul` and `norm_pow_sub_pow_le` — telescoping in a normed **ring**,
  with no commutativity and no `NormOneClass`.  These are stated in the generality they deserve
  and are Mathlib candidates as they stand.
* `norm_mul_sub_one_sub_add_le` — a product of first-order approximations is a first-order
  approximation, again in a normed ring.
* `C0Semigroup.norm_exp_sub_one_sub_self_le` — `‖exp Z - 1 - Z‖ ≤ ‖Z‖² exp ‖Z‖ / 2`.  Mathlib
  has this only for `ℝ` and `ℂ` (`Real.norm_exp_sub_one_sub_id_le`, and only for `‖x‖ ≤ 1`).
* `C0Semigroup.tendsto_exp_trotter` — the product formula.
* `C0Semigroup.tendsto_trotter_ofBounded` — the same statement read off the semigroups
  `C0Semigroup.ofBounded`.
-/

open Filter Topology NormedSpace

/-! ### Telescoping a difference of powers -/

section Telescope

variable {R : Type*}

/-- **Telescoping**: `X ^ n - Y ^ n = ∑ i < n, X ^ i (X - Y) Y ^ (n - 1 - i)`, valid in any
ring, `X` and `Y` not assumed to commute. -/
theorem pow_sub_pow_eq_sum_mul_sub_mul [Ring R] (X Y : R) (n : ℕ) :
    X ^ n - Y ^ n = ∑ i ∈ Finset.range n, X ^ i * (X - Y) * Y ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ i ∈ Finset.range n, X ^ (i + 1) * (X - Y) * Y ^ (n + 1 - 1 - (i + 1))
        = X * (X ^ i * (X - Y) * Y ^ (n - 1 - i)) := by
      intro i _
      have he : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [he, pow_succ']
      simp [mul_assoc]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl h, ← Finset.mul_sum, ← ih]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    noncomm_ring
    simp [← pow_succ, ← pow_succ']

variable [NormedRing R]

private theorem norm_pow_mul_mul_pow_le {X Y : R} {c : ℝ} (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c)
    (Z : R) (i j : ℕ) : ‖X ^ i * Z * Y ^ j‖ ≤ c ^ i * ‖Z‖ * c ^ j := by
  have hc : 0 ≤ c := (norm_nonneg X).trans hX
  have hpow : ∀ W : R, ‖W‖ ≤ c → ∀ k : ℕ, 0 < k → ‖W ^ k‖ ≤ c ^ k := fun W hW k hk =>
    (norm_pow_le' W hk).trans (pow_le_pow_left₀ (norm_nonneg W) hW k)
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · calc ‖X ^ 0 * Z * Y ^ j‖ ≤ ‖Z‖ * ‖Y ^ j‖ := by simpa using norm_mul_le Z (Y ^ j)
      _ ≤ ‖Z‖ * c ^ j := mul_le_mul_of_nonneg_left (hpow Y hY j hj) (norm_nonneg Z)
      _ = c ^ 0 * ‖Z‖ * c ^ j := by ring
  · calc ‖X ^ i * Z * Y ^ 0‖ ≤ ‖X ^ i‖ * ‖Z‖ := by simpa using norm_mul_le (X ^ i) Z
      _ ≤ c ^ i * ‖Z‖ := mul_le_mul_of_nonneg_right (hpow X hX i hi) (norm_nonneg Z)
      _ = c ^ i * ‖Z‖ * c ^ 0 := by ring
  · calc ‖X ^ i * Z * Y ^ j‖ ≤ ‖X ^ i * Z‖ * ‖Y ^ j‖ := norm_mul_le _ _
      _ ≤ ‖X ^ i‖ * ‖Z‖ * ‖Y ^ j‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ c ^ i * ‖Z‖ * c ^ j :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hpow X hX i hi) (norm_nonneg Z))
            (hpow Y hY j hj) (norm_nonneg _) (by positivity)

/-- **The telescoping estimate** `‖X ^ n - Y ^ n‖ ≤ n c ^ (n - 1) ‖X - Y‖` in a normed ring,
for `X` and `Y` of norm at most `c`.  No commutativity is assumed, and no `NormOneClass`: the
edge terms `i = 0` and `i = n - 1` of the telescoping sum are bounded separately, so the
(possibly large) norm of `1` never enters. -/
theorem norm_pow_sub_pow_le {X Y : R} {c : ℝ} (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c) (n : ℕ) :
    ‖X ^ n - Y ^ n‖ ≤ n * c ^ (n - 1) * ‖X - Y‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [pow_sub_pow_eq_sum_mul_sub_mul]
  calc ‖∑ i ∈ Finset.range n, X ^ i * (X - Y) * Y ^ (n - 1 - i)‖
      ≤ ∑ i ∈ Finset.range n, ‖X ^ i * (X - Y) * Y ^ (n - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, c ^ (n - 1) * ‖X - Y‖ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < n := Finset.mem_range.mp hi
        have he : c ^ (n - 1) = c ^ i * c ^ (n - 1 - i) := by
          rw [← pow_add]
          congr 1
          omega
        calc ‖X ^ i * (X - Y) * Y ^ (n - 1 - i)‖ ≤ c ^ i * ‖X - Y‖ * c ^ (n - 1 - i) :=
              norm_pow_mul_mul_pow_le hX hY _ i _
          _ = c ^ (n - 1) * ‖X - Y‖ := by rw [he]; ring
    _ = n * c ^ (n - 1) * ‖X - Y‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- **A product of two first-order approximations is a first-order approximation.**

If `X = 1 + U + O(p)` and `Y = 1 + V + O(q)` then `X Y = 1 + (U + V) + O(p + q + (p+u)(q+v))`,
the last term being the cross term `(X - 1)(Y - 1)`.  With `p`, `q` of order `h²` and `u`, `v`
of order `h` this is the `O(h²)` that the Trotter estimate needs. -/
theorem norm_mul_sub_one_sub_add_le {X Y U V : R} {p q u v : ℝ} (hX : ‖X - 1 - U‖ ≤ p)
    (hY : ‖Y - 1 - V‖ ≤ q) (hU : ‖U‖ ≤ u) (hV : ‖V‖ ≤ v) :
    ‖X * Y - 1 - (U + V)‖ ≤ p + q + (p + u) * (q + v) := by
  have key : X * Y - 1 - (U + V) = (X - 1) * (Y - 1) + (X - 1 - U) + (Y - 1 - V) := by
    noncomm_ring
  have h1 : ‖X - 1‖ ≤ p + u := by
    calc ‖X - 1‖ = ‖(X - 1 - U) + U‖ := by congr 1; abel
      _ ≤ ‖X - 1 - U‖ + ‖U‖ := norm_add_le _ _
      _ ≤ p + u := add_le_add hX hU
  have h2 : ‖Y - 1‖ ≤ q + v := by
    calc ‖Y - 1‖ = ‖(Y - 1 - V) + V‖ := by congr 1; abel
      _ ≤ ‖Y - 1 - V‖ + ‖V‖ := norm_add_le _ _
      _ ≤ q + v := add_le_add hY hV
  calc ‖X * Y - 1 - (U + V)‖ = ‖(X - 1) * (Y - 1) + (X - 1 - U) + (Y - 1 - V)‖ := by rw [key]
    _ ≤ ‖(X - 1) * (Y - 1)‖ + ‖X - 1 - U‖ + ‖Y - 1 - V‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (p + u) * (q + v) + p + q :=
        add_le_add (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))) hX) hY
    _ = p + q + (p + u) * (q + v) := by ring

end Telescope
/-! ### The second-order estimate on the exponential -/

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- **`‖exp Z - 1 - Z‖ ≤ ‖Z‖² exp ‖Z‖ / 2`.**  Mathlib has this only for `ℝ` and `ℂ`
(`Real.norm_exp_sub_one_sub_id_le`, and then only for `‖x‖ ≤ 1`); here it is proved from the
tail of the exponential series, using `(k + 2)! ≥ 2 · k!`. -/
theorem norm_exp_sub_one_sub_self_le (Z : E →L[𝕜] E) :
    ‖exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ / 2 := by
  have hsum : Summable fun k : ℕ => ((k.factorial : 𝕜))⁻¹ • Z ^ k :=
    expSeries_summable' (𝕂 := 𝕜) Z
  have htail : exp Z - 1 - Z = ∑' k : ℕ, (((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2) := by
    have h := hsum.sum_add_tsum_nat_add 2
    have he : exp Z = (∑ i ∈ Finset.range 2, ((i.factorial : 𝕜))⁻¹ • Z ^ i)
        + ∑' k : ℕ, (((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2) := by
      rw [h, exp_eq_tsum 𝕜]
    rw [he]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, zero_add]
    abel
  have hnorms : Summable fun k : ℕ => ‖(((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2)‖ :=
    (summable_nat_add_iff 2).mpr (norm_expSeries_summable' (𝕂 := 𝕜) Z)
  have hmajsum : Summable fun k : ℕ => ‖Z‖ ^ 2 / 2 * (((k.factorial : ℝ))⁻¹ * ‖Z‖ ^ k) := by
    refine Summable.mul_left _ ?_
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖Z‖
  have hterm : ∀ k : ℕ, ‖(((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2)‖
      ≤ ‖Z‖ ^ 2 / 2 * (((k.factorial : ℝ))⁻¹ * ‖Z‖ ^ k) := by
    intro k
    have hfac : ((k + 2).factorial : ℝ)
        = ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * k.factorial) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hk0 : (0 : ℝ) < k.factorial := by
      exact_mod_cast k.factorial_pos
    have hle : (2 : ℝ) * k.factorial ≤ ((k + 2).factorial : ℝ) := by
      have h1 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
        have : (2 : ℕ) ≤ k + 2 := by omega
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ k + 1 := by omega
        exact_mod_cast this
      calc (2 : ℝ) * k.factorial = 2 * (1 * k.factorial) := by ring
        _ ≤ ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * k.factorial) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hk0.le) (by positivity) (by linarith)
        _ = ((k + 2).factorial : ℝ) := hfac.symm
    have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ 2⁻¹ * ((k.factorial : ℝ))⁻¹ := by
      rw [← mul_inv]
      gcongr
    calc ‖(((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2)‖
        = (((k + 2).factorial : ℝ))⁻¹ * ‖Z ^ (k + 2)‖ := by
          rw [norm_smul, norm_inv, RCLike.norm_natCast]
      _ ≤ (2⁻¹ * ((k.factorial : ℝ))⁻¹) * ‖Z‖ ^ (k + 2) := by
          gcongr
          exact norm_pow_le' Z (by omega)
      _ = ‖Z‖ ^ 2 / 2 * (((k.factorial : ℝ))⁻¹ * ‖Z‖ ^ k) := by
          rw [pow_add]
          ring
  calc ‖exp Z - 1 - Z‖ = ‖∑' k : ℕ, (((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2)‖ := by rw [htail]
    _ ≤ ∑' k : ℕ, ‖(((k + 2).factorial : 𝕜))⁻¹ • Z ^ (k + 2)‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' k : ℕ, ‖Z‖ ^ 2 / 2 * (((k.factorial : ℝ))⁻¹ * ‖Z‖ ^ k) :=
        Summable.tsum_mono hnorms hmajsum hterm
    _ = ‖Z‖ ^ 2 / 2 * Real.exp ‖Z‖ := by
        rw [tsum_mul_left]
        congr 1
        rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ]
        simp [smul_eq_mul]
    _ = ‖Z‖ ^ 2 * Real.exp ‖Z‖ / 2 := by ring


omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The second-order estimate, stated against an upper bound for `‖Z‖`. -/
theorem norm_exp_sub_one_sub_self_le' (Z : E →L[𝕜] E) {r : ℝ} (hZ : ‖Z‖ ≤ r) :
    ‖exp Z - 1 - Z‖ ≤ r ^ 2 * Real.exp r / 2 := by
  refine (norm_exp_sub_one_sub_self_le Z).trans ?_
  have h0 : (0 : ℝ) ≤ ‖Z‖ := norm_nonneg Z
  gcongr

omit [CompleteSpace E] in
/-- `‖exp (s B)‖ ≤ exp (|s| ‖B‖)`. -/
theorem norm_exp_smul_le (B : E →L[𝕜] E) (s : ℝ) : ‖exp (s • B)‖ ≤ Real.exp (|s| * ‖B‖) := by
  simpa [norm_smul, Real.norm_eq_abs] using norm_exp_le (s • B)

/-- `exp (s B) ^ n = exp ((n s) B)`: the exponential turns the sum `n s` into a power. -/
theorem exp_smul_pow (B : E →L[𝕜] E) (s : ℝ) (n : ℕ) :
    exp (s • B) ^ n = exp (((n : ℝ) * s) • B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm : Commute (((n : ℝ) * s) • B) (s • B) :=
      Commute.smul_left (Commute.smul_right (Commute.refl B) _) _
    have hcast : (n : ℝ) * s + s = ((n + 1 : ℕ) : ℝ) * s := by push_cast; ring
    rw [pow_succ, ih, ← exp_add_of_commute_op hcomm, ← add_smul, hcast]

/-! ### The Trotter product formula -/

/-- The real-variable heart of the `O(n⁻²)` estimate: with `r = a / n` the second-order
remainders of the two sides of a Trotter step are bounded by `r²` times a constant depending
only on `a`. -/
private theorem trotter_real_bound {r a : ℝ} (hr0 : 0 ≤ r) (hra : r ≤ a) :
    r ^ 2 * Real.exp r / 2 + (r ^ 2 * Real.exp r / 2 + r ^ 2 * Real.exp r / 2
        + (r ^ 2 * Real.exp r / 2 + r) * (r ^ 2 * Real.exp r / 2 + r))
      ≤ r ^ 2 * (3 / 2 * Real.exp a + (a * Real.exp a / 2 + 1) ^ 2) := by
  have ha0 : 0 ≤ a := hr0.trans hra
  have hea : Real.exp r ≤ Real.exp a := Real.exp_le_exp.mpr hra
  have her : (0 : ℝ) < Real.exp r := Real.exp_pos r
  have hre : r * Real.exp r ≤ a * Real.exp a := mul_le_mul hra hea her.le ha0
  have hq : r ^ 2 * Real.exp r / 2 ≤ r * (a * Real.exp a / 2) := by nlinarith
  have h1 : 3 * (r ^ 2 * Real.exp r / 2) ≤ r ^ 2 * (3 / 2 * Real.exp a) := by
    nlinarith [sq_nonneg r]
  have hle : r ^ 2 * Real.exp r / 2 + r ≤ r * (a * Real.exp a / 2 + 1) := by nlinarith
  have h0 : 0 ≤ r ^ 2 * Real.exp r / 2 + r := by positivity
  have h2 : (r ^ 2 * Real.exp r / 2 + r) * (r ^ 2 * Real.exp r / 2 + r)
      ≤ r ^ 2 * (a * Real.exp a / 2 + 1) ^ 2 := by nlinarith [hle, h0]
  nlinarith [h1, h2]

/-- **The Trotter product formula for bounded generators.**

`exp (t (A + B)) = lim_n (exp ((t/n) A) exp ((t/n) B)) ^ n` in the operator norm, for every
real `t` and all bounded `A`, `B`.

The proof is elementary.  Write `X = exp ((t/n) (A+B))` and `Y = exp ((t/n) A) exp ((t/n) B)`;
then `X ^ n = exp (t (A+B))` exactly, both `X` and `Y` have norm at most `exp (a/n)` with
`a = |t| (‖A‖ + ‖B‖)`, and both agree with `1 + (t/n)(A+B)` to order `n⁻²`.  The telescoping
estimate `norm_pow_sub_pow_le` turns that into

`‖X ^ n - Y ^ n‖ ≤ n · exp a · O(n⁻²) = O(n⁻¹)`.

No semigroup theory and no Kato-type approximation theorem: those are needed only when the
generators are unbounded. -/
theorem tendsto_exp_trotter (A B : E →L[𝕜] E) (t : ℝ) :
    Tendsto (fun n : ℕ => (exp ((t / n) • A) * exp ((t / n) • B)) ^ n) atTop
      (𝓝 (exp (t • (A + B)))) := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖A‖ + ‖B‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = |t| * M := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 3 / 2 * Real.exp a + (a * Real.exp a / 2 + 1) ^ 2 := ⟨_, rfl⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (Real.exp a * (a ^ 2 * C₀)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = t / n := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = a / n := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  have hra : r ≤ a := by rw [hrdef]; exact div_le_self ha0 hn1
  have hsr : |s| * M = r := by
    rw [hsdef, hrdef, hadef, abs_div, abs_of_pos hn0]
    ring
  have hsA : ‖s • A‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, ← hsr]
    exact mul_le_mul_of_nonneg_left (by rw [hMdef]; linarith [norm_nonneg B]) (abs_nonneg s)
  have hsB : ‖s • B‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, ← hsr]
    exact mul_le_mul_of_nonneg_left (by rw [hMdef]; linarith [norm_nonneg A]) (abs_nonneg s)
  have hsAB : ‖s • (A + B)‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, ← hsr, hMdef]
    exact mul_le_mul_of_nonneg_left (norm_add_le A B) (abs_nonneg s)
  -- `exp (s (A+B)) ^ n` is exactly the exponential we are after.
  have hXn : exp (s • (A + B)) ^ n = exp (t • (A + B)) := by
    rw [exp_smul_pow, hsdef]
    congr 2
    field_simp
  -- Uniform norm bounds on the two factors.
  have hXnorm : ‖exp (s • (A + B))‖ ≤ Real.exp r :=
    (norm_exp_le _).trans (Real.exp_le_exp.mpr hsAB)
  have hYnorm : ‖exp (s • A) * exp (s • B)‖ ≤ Real.exp r := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖exp (s • A)‖ * ‖exp (s • B)‖ ≤ Real.exp ‖s • A‖ * Real.exp ‖s • B‖ :=
          mul_le_mul (norm_exp_le _) (norm_exp_le _) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (‖s • A‖ + ‖s • B‖) := (Real.exp_add _ _).symm
      _ ≤ Real.exp r := by
          refine Real.exp_le_exp.mpr (le_of_eq ?_)
          simp only [norm_smul, Real.norm_eq_abs]
          rw [← hsr, hMdef]
          ring
  -- The two steps agree to second order.
  have hdiff : ‖exp (s • (A + B)) - exp (s • A) * exp (s • B)‖ ≤ a ^ 2 * C₀ / n ^ 2 := by
    have hX2 := norm_exp_sub_one_sub_self_le' (s • (A + B)) hsAB
    have hY2 : ‖exp (s • A) * exp (s • B) - 1 - (s • A + s • B)‖
        ≤ r ^ 2 * Real.exp r / 2 + r ^ 2 * Real.exp r / 2
          + (r ^ 2 * Real.exp r / 2 + r) * (r ^ 2 * Real.exp r / 2 + r) :=
      norm_mul_sub_one_sub_add_le (norm_exp_sub_one_sub_self_le' _ hsA)
        (norm_exp_sub_one_sub_self_le' _ hsB) hsA hsB
    have key : exp (s • (A + B)) - exp (s • A) * exp (s • B)
        = (exp (s • (A + B)) - 1 - s • (A + B))
          - (exp (s • A) * exp (s • B) - 1 - (s • A + s • B)) := by
      rw [smul_add]
      abel
    have hsplit : ‖exp (s • (A + B)) - exp (s • A) * exp (s • B)‖
        ≤ r ^ 2 * Real.exp r / 2 + (r ^ 2 * Real.exp r / 2 + r ^ 2 * Real.exp r / 2
          + (r ^ 2 * Real.exp r / 2 + r) * (r ^ 2 * Real.exp r / 2 + r)) := by
      rw [key]
      exact (norm_sub_le _ _).trans (add_le_add hX2 hY2)
    refine (hsplit.trans (trotter_real_bound hr0 hra)).trans (le_of_eq ?_)
    rw [← hC₀, hrdef]
    field_simp
  -- Telescope.
  have hpow : (Real.exp r) ^ (n - 1) ≤ Real.exp a := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc ((n - 1 : ℕ) : ℝ) * r ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right hcast hr0
      _ = a := by rw [hrdef]; field_simp
  calc ‖(exp ((t / n) • A) * exp ((t / n) • B)) ^ n - exp (t • (A + B))‖
      = ‖(exp (s • A) * exp (s • B)) ^ n - exp (s • (A + B)) ^ n‖ := by rw [hXn, hsdef]
    _ ≤ (n : ℝ) * (Real.exp r) ^ (n - 1) * ‖exp (s • A) * exp (s • B) - exp (s • (A + B))‖ :=
        norm_pow_sub_pow_le hYnorm hXnorm n
    _ = (n : ℝ) * (Real.exp r) ^ (n - 1) * ‖exp (s • (A + B)) - exp (s • A) * exp (s • B)‖ := by
        rw [norm_sub_rev]
    _ ≤ (n : ℝ) * Real.exp a * (a ^ 2 * C₀ / n ^ 2) := by gcongr
    _ = Real.exp a * (a ^ 2 * C₀) / n := by field_simp

/-- **The Trotter product formula, in semigroup form.**

If `S`, `T` and `U` are the norm-continuous semigroups generated by the bounded operators `A`,
`B` and `A + B`, then `U t = lim_n (S (t/n) T (t/n)) ^ n`, the product of operators being
composition.

Stated for `t ≥ 0`, the only times at which a `C0Semigroup` carries content; the underlying
`tendsto_exp_trotter` holds for every real `t`. -/
theorem tendsto_trotter_ofBounded (A B : E →L[𝕜] E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ((ofBounded A) (t / n) * (ofBounded B) (t / n)) ^ n) atTop
      (𝓝 ((ofBounded (A + B)) t)) := by
  rw [ofBounded_apply _ ht]
  refine (tendsto_exp_trotter A B t).congr fun n => ?_
  have hn : (0 : ℝ) ≤ t / n := div_nonneg ht n.cast_nonneg
  rw [ofBounded_apply _ hn, ofBounded_apply _ hn]

end C0Semigroup
