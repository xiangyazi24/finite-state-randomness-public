import Agafonov.Wall1949.WallSparseDigitSeries
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Liouville approximation of sparse factorial-digit series

Wall's remark following Theorem 3 in *Normal Numbers* (1949), Part One.
Every Boolean factorial-digit series having infinitely many selected
coefficients has arbitrarily accurate, nontrivial rational truncations.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

/-- The numerator obtained by putting the first j + 1 factorial
terms over the common denominator r ^ j!. -/
private def sparseRationalNumerator
    (r : ℕ) (a : ℕ → Bool) (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (j + 1),
    (if a t then r ^ (j.factorial - t.factorial) else 0)

/-- A sparse factorial prefix is a rational with a single integral
numerator and the factorial-power denominator. -/
private theorem sparsePrefix_fraction
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool) (j : ℕ) :
    (∑ t ∈ Finset.range (j + 1), wallSparseTerm r a t) =
      (sparseRationalNumerator r a j : ℝ) /
        (r : ℝ) ^ j.factorial := by
  have hrR : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (by omega : 0 < r)
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrR
  have hterm (t : ℕ) (ht : t ∈ Finset.range (j + 1)) :
      wallSparseTerm r a t =
        (((if a t then r ^ (j.factorial - t.factorial) else 0) : ℕ) : ℝ) *
          ((r : ℝ) ^ j.factorial)⁻¹ := by
    have htj : t ≤ j := by
      exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    have hfact : t.factorial ≤ j.factorial := Nat.factorial_le htj
    have hpower :
        (r : ℝ) ^ (j.factorial - t.factorial) *
            ((r : ℝ) ^ j.factorial)⁻¹ =
          ((r : ℝ) ^ t.factorial)⁻¹ := by
      rw [pow_sub₀ (r : ℝ) hr0 hfact]
      field_simp [pow_ne_zero _ hr0]
    cases ha : a t with
    | false =>
        simp [wallSparseTerm, ha]
    | true =>
        simpa [wallSparseTerm, ha, Nat.cast_pow] using hpower.symm
  unfold sparseRationalNumerator
  rw [Nat.cast_sum]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun t ht => hterm t ht)

/-- Nonnegative terms of the Boolean factorial-digit series. -/
private theorem sparseTerm_nonneg
    (r : ℕ) (a : ℕ → Bool) (j : ℕ) :
    0 ≤ wallSparseTerm r a j := by
  cases ha : a j <;> simp [wallSparseTerm, ha]

/-- Any selected factorial term has strictly positive mass when the
base is at least two. -/
private theorem sparseTerm_pos
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool) (j : ℕ)
    (ha : a j = true) :
    0 < wallSparseTerm r a j := by
  have hrR : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (by omega : 0 < r)
  simpa [wallSparseTerm, ha] using
    (inv_pos.mpr (pow_pos hrR j.factorial))

/-- Every factorial tail is positive when the Boolean sequence has
arbitrarily late true coefficients. -/
private theorem sparseTail_pos
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (hinf : ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ a j = true)
    (j : ℕ) :
    0 < ∑' k : ℕ, wallSparseTerm r a (k + (j + 1)) := by
  obtain ⟨t, ht, hat⟩ := hinf (j + 1)
  have hs : Summable (fun k : ℕ => wallSparseTerm r a (k + (j + 1))) :=
    (summable_nat_add_iff (j + 1)).mpr
      (wallSparseTerm_summable r hr a)
  have hpos : 0 < wallSparseTerm r a ((t - (j + 1)) + (j + 1)) := by
    rw [Nat.sub_add_cancel ht]
    exact sparseTerm_pos r hr a t hat
  exact hs.tsum_pos (fun k => sparseTerm_nonneg r a _) (t - (j + 1)) hpos

/-- Sparse tails are bounded by the full factorial Liouville remainder,
without making any assumption on the first two coefficients. -/
private theorem sparseTail_le_remainder
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool) (j : ℕ) :
    (∑' k : ℕ, wallSparseTerm r a (k + (j + 1))) ≤
      LiouvilleNumber.remainder (r : ℝ) j := by
  have hrR : (1 : ℝ) < (r : ℝ) := by
    exact_mod_cast (by omega : 1 < r)
  have hs : Summable (fun k : ℕ => wallSparseTerm r a (k + (j + 1))) :=
    (summable_nat_add_iff (j + 1)).mpr
      (wallSparseTerm_summable r hr a)
  have ht : Summable (fun k : ℕ => 1 / (r : ℝ) ^ (k + (j + 1)).factorial) :=
    LiouvilleNumber.remainder_summable hrR j
  change (∑' k : ℕ, wallSparseTerm r a (k + (j + 1))) ≤
    ∑' k : ℕ, 1 / (r : ℝ) ^ (k + (j + 1)).factorial
  refine Summable.tsum_le_tsum (fun k => ?_) hs ht
  cases ha : a (k + (j + 1)) with
  | false =>
      simp [wallSparseTerm, ha]
  | true =>
      simp [wallSparseTerm, ha, one_div]

/-- A finite factorial-digit prefix and its later tail add up to
the full sparse value. -/
private theorem sparsePrefix_add_tail
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool) (j : ℕ) :
    wallSparseValue r a =
      (∑ t ∈ Finset.range (j + 1), wallSparseTerm r a t) +
        ∑' k : ℕ, wallSparseTerm r a (k + (j + 1)) := by
  exact ((wallSparseTerm_summable r hr a).sum_add_tsum_nat_add (j + 1)).symm

/-- Every sparsely selected factorial series with arbitrarily late
nonzero terms is Liouville. Wall, Part One, after Theorem 3. -/
theorem wallSparse_liouville
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (hinf : ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ a j = true) :
    Liouville (wallSparseValue r a) := by
  intro n
  let j : ℕ := n + 2
  let P : ℕ := sparseRationalNumerator r a j
  let Q : ℕ := r ^ j.factorial
  have hrOne : (1 : ℝ) < (r : ℝ) := by
    exact_mod_cast (by omega : 1 < r)
  have hrTwo : (2 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hr
  have hQnat : 1 < Q := by
    dsimp [Q]
    exact one_lt_pow₀ (by omega : 1 < r) (Nat.factorial_ne_zero j)
  have hQint : (1 : ℤ) < (Q : ℤ) := by
    exact_mod_cast hQnat
  have hQreal : (Q : ℝ) = (r : ℝ) ^ j.factorial := by
    simp [Q]
  have hQbase : (1 : ℝ) ≤ (r : ℝ) ^ j.factorial :=
    (one_lt_pow₀ hrOne (Nat.factorial_ne_zero j)).le
  have hprefix :
      (∑ t ∈ Finset.range (j + 1), wallSparseTerm r a t) =
        (P : ℝ) / (Q : ℝ) := by
    simpa only [hQreal] using sparsePrefix_fraction r hr a j
  have hdiff :
      wallSparseValue r a - (P : ℝ) / (Q : ℝ) =
        ∑' k : ℕ, wallSparseTerm r a (k + (j + 1)) := by
    rw [sparsePrefix_add_tail r hr a j, hprefix]
    ring
  have htailPos :
      0 < ∑' k : ℕ, wallSparseTerm r a (k + (j + 1)) :=
    sparseTail_pos r hr a hinf j
  have htailUpper :
      (∑' k : ℕ, wallSparseTerm r a (k + (j + 1))) <
        1 / (Q : ℝ) ^ n := by
    have horder : n ≤ j := by
      dsimp [j]
      omega
    have hpow :
        ((r : ℝ) ^ j.factorial) ^ n ≤
          ((r : ℝ) ^ j.factorial) ^ j :=
      pow_le_pow_right₀ hQbase horder
    calc
      _ ≤ LiouvilleNumber.remainder (r : ℝ) j :=
        sparseTail_le_remainder r hr a j
      _ < 1 / ((r : ℝ) ^ j.factorial) ^ j :=
        LiouvilleNumber.remainder_lt j hrTwo
      _ ≤ 1 / ((r : ℝ) ^ j.factorial) ^ n :=
        one_div_le_one_div_of_le
          (pow_pos (pow_pos (zero_lt_one.trans hrOne) _) _) hpow
      _ = 1 / (Q : ℝ) ^ n := by rw [hQreal]
  refine ⟨(P : ℤ), (Q : ℤ), hQint, ?_, ?_⟩
  · change wallSparseValue r a ≠ (P : ℝ) / (Q : ℝ)
    intro heq
    rw [heq, sub_self] at hdiff
    exact (ne_of_gt htailPos) hdiff.symm
  · change |wallSparseValue r a - (P : ℝ) / (Q : ℝ)| <
      1 / (Q : ℝ) ^ n
    rw [hdiff, abs_of_pos htailPos]
    exact htailUpper

/-- Every such Liouville sparse factorial series is irrational.
Wall, Part One, after Theorem 3. -/
theorem wallSparse_irrational
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (hinf : ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ a j = true) :
    Irrational (wallSparseValue r a) :=
  (wallSparse_liouville r hr a hinf).irrational

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallSparse_liouville
#print axioms Agafonov.Wall1949.wallSparse_irrational
