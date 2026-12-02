import Agafonov.Wall1949.WallSparseDigitSeries
import Agafonov.Wall1949.WallClassTwo
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- The zero digit in a radix at least two.
Wall (1949), Part One, remark after Theorem 3. -/
private def wallSparseZero (r : ℕ) (hr : 2 ≤ r) : Fin r :=
  ⟨0, by omega⟩

/-- Except for the second factorial, a factorial is divisible by three.
Consequently a nonzero sparse digit cannot occur away from the
residue class two modulo three, except at index one.
Wall (1949), Part One, remark after Theorem 3. -/
private theorem wallSparse_zero_of_mod_three
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false)
    (q : ℕ) (hq : q ≠ 1) (hmod : (q + 1) % 3 ≠ 0) :
    wallDigit r hr (wallSparseValue r a) q = wallSparseZero r hr := by
  classical
  apply Fin.ext
  rw [wallSparse_digit r hr a h0 h1 q]
  have hnone : ¬ ∃ j : ℕ, 2 ≤ j ∧
      j.factorial = q + 1 ∧ a j = true := by
    rintro ⟨j, hj, hfact, _⟩
    by_cases hjthree : 3 ≤ j
    · have hdiv : 3 ∣ j.factorial :=
        dvd_trans (by decide : 3 ∣ (3 : ℕ).factorial)
          (Nat.factorial_dvd_factorial hjthree)
      have hdivq : 3 ∣ q + 1 := by
        simpa only [hfact] using hdiv
      exact hmod (Nat.mod_eq_zero_of_dvd hdivq)
    · have hjtwo : j = 2 := by omega
      subst j
      have hqone : q = 1 := by
        norm_num at hfact
        omega
      exact hq hqone
  simp [hnone, wallSparseZero]

/-- Each position divisible by three has a zero digit.
Wall (1949), Part One, remark after Theorem 3. -/
private theorem wallSparse_zero_three_mul
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false) (k : ℕ) :
    wallDigit r hr (wallSparseValue r a) (3 * k) =
      wallSparseZero r hr := by
  apply wallSparse_zero_of_mod_three r hr a h0 h1
  · omega
  · omega

/-- After the first triple, the second position in every triple
also contains a zero digit.
Wall (1949), Part One, remark after Theorem 3. -/
private theorem wallSparse_zero_three_mul_add_one
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false)
    (k : ℕ) (hk : 0 < k) :
    wallDigit r hr (wallSparseValue r a) (3 * k + 1) =
      wallSparseZero r hr := by
  apply wallSparse_zero_of_mod_three r hr a h0 h1
  · omega
  · omega

/-- Appending one starting position changes a one-letter block count
by its indicator. Wall (1949), Part One, Theorem 1 conventions. -/
private theorem wallSparse_single_count_succ {r : ℕ}
    (d : ℕ → Fin r) (z : Fin r) (n : ℕ) :
    Agafonov.blockCount d [z] (n + 1) =
      Agafonov.blockCount d [z] n + if d n = z then 1 else 0 := by
  simp [Agafonov.blockCount, List.range_succ, List.countP_append,
    Agafonov.prefixList]

/-- The exact three-position increment of a single-letter count.
Wall (1949), Part One, Theorem 1 conventions. -/
private theorem wallSparse_single_count_add_three {r : ℕ}
    (d : ℕ → Fin r) (z : Fin r) (n : ℕ) :
    Agafonov.blockCount d [z] (n + 3) =
      Agafonov.blockCount d [z] n +
        (if d n = z then 1 else 0) +
        (if d (n + 1) = z then 1 else 0) +
        (if d (n + 2) = z then 1 else 0) := by
  have hfirst := wallSparse_single_count_succ d z (n + 2)
  have hsecond := wallSparse_single_count_succ d z (n + 1)
  have hthird := wallSparse_single_count_succ d z n
  calc
    Agafonov.blockCount d [z] (n + 3) =
        Agafonov.blockCount d [z] (n + 2) +
          (if d (n + 2) = z then 1 else 0) := by
            rw [show (n + 2) + 1 = n + 3 by omega] at hfirst
            exact hfirst
    _ = (Agafonov.blockCount d [z] (n + 1) +
          (if d (n + 1) = z then 1 else 0)) +
          (if d (n + 2) = z then 1 else 0) := by
            rw [show (n + 1) + 1 = n + 2 by omega] at hsecond
            rw [hsecond]
    _ = _ := by
      rw [hthird]

/-- At least two thirds of the positions in complete triples are
zero, up to the single exceptional second-factorial position.
The inequality avoids natural-number subtraction.
Wall (1949), Part One, remark after Theorem 3. -/
private theorem wallSparse_zero_count_bound
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false) (k : ℕ) :
    2 * k ≤
      Agafonov.blockCount (wallDigit r hr (wallSparseValue r a))
        [wallSparseZero r hr] (3 * k) + 1 := by
  let d : ℕ → Fin r := wallDigit r hr (wallSparseValue r a)
  let z : Fin r := wallSparseZero r hr
  change 2 * k ≤ Agafonov.blockCount d [z] (3 * k) + 1
  induction k with
  | zero =>
      simp [Agafonov.blockCount]
  | succ k ih =>
      have hshape : 3 * (k + 1) = 3 * k + 3 := by omega
      have hstep := wallSparse_single_count_add_three d z (3 * k)
      rw [hshape, hstep]
      have hzfirst : d (3 * k) = z :=
        wallSparse_zero_three_mul r hr a h0 h1 k
      by_cases hk : k = 0
      · subst hk
        rw [if_pos hzfirst]
        omega
      · have hkpos : 0 < k := by omega
        have hzsecond : d (3 * k + 1) = z :=
          wallSparse_zero_three_mul_add_one r hr a h0 h1 k hkpos
        simp [hzfirst, hzsecond]
        omega

/-- A uniform lower bound on the zero-digit frequency along
lengths divisible by three. It suffices to refute simple normality,
without formalizing the full zero-density factorial estimate.
Wall (1949), Part One, remark after Theorem 3. -/
private theorem wallSparse_zero_ratio_lower
    (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false)
    (k : ℕ) (hk : 5 ≤ k) :
    (3 : ℝ) / 5 ≤
      (Agafonov.blockCount (wallDigit r hr (wallSparseValue r a))
        [wallSparseZero r hr] (3 * k) : ℝ) / (3 * k : ℝ) := by
  have hcount := wallSparse_zero_count_bound r hr a h0 h1 k
  have hreal :
      (2 : ℝ) * (k : ℝ) ≤
        (Agafonov.blockCount (wallDigit r hr (wallSparseValue r a))
          [wallSparseZero r hr] (3 * k) : ℝ) + 1 := by
    exact_mod_cast hcount
  have hkreal : (5 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have hden : (0 : ℝ) < (3 * k : ℝ) := by
    exact_mod_cast (show 0 < 3 * k by omega)
  apply (le_div_iff₀ hden).mpr
  have hmul :
      (3 : ℝ) / 5 * (3 * k : ℝ) = (9 : ℝ) / 5 * (k : ℝ) := by
    ring
  rw [hmul]
  linarith

/-- Wall's factorial-place digit series is not simply normal in
any integer radix at least two. The periodic residue obstruction
already gives zero frequency at least three fifths along infinitely
many prefixes, contradicting the required frequency one over r.
Wall (1949), Part One, remark after Theorem 3. -/
theorem wallSparse_not_classI (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false) :
    ¬ WallClassI r hr (wallSparseValue r a) := by
  intro hclass
  let z : Fin r := wallSparseZero r hr
  let F : ℕ → ℝ := fun n =>
    (Agafonov.blockCount (wallDigit r hr (wallSparseValue r a))
      [z] n : ℝ) / (n : ℝ)
  have hfreq : Tendsto F atTop (𝓝 ((r : ℝ)⁻¹)) :=
    hclass z
  have hradix : (2 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    linarith
  have hinv : ((r : ℝ)⁻¹) ≤ (1 / 2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hrpos).mpr
    linarith
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp hfreq) (1 / 20) (by norm_num)
  let k : ℕ := max N 5
  have hk : 5 ≤ k := le_max_right N 5
  have hNk : N ≤ 3 * k := by
    have hNk' : N ≤ k := le_max_left N 5
    omega
  have hlow : (3 : ℝ) / 5 ≤ F (3 * k) := by
    have h := wallSparse_zero_ratio_lower r hr a h0 h1 k hk
    show (3 : ℝ) / 5 ≤
      (Agafonov.blockCount (wallDigit r hr (wallSparseValue r a)) [z] (3 * k) : ℝ) /
        ((3 * k : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact h
  have hdist : |F (3 * k) - (r : ℝ)⁻¹| < (1 / 20 : ℝ) := by
    simpa only [Real.dist_eq] using hN (3 * k) hNk
  have hhigh : F (3 * k) < (11 / 20 : ℝ) := by
    have ht := (abs_lt.mp hdist).2
    linarith
  linarith

/-- A Class-II number is Class I, so Wall's sparse factorial series
cannot be Class II. Wall (1949), Part One, remark after Theorem 3. -/
theorem wallSparse_not_classII (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool)
    (h0 : a 0 = false) (h1 : a 1 = false) :
    ¬ WallClassII r hr (wallSparseValue r a) := by
  intro h
  exact (wallSparse_not_classI r hr a h0 h1)
    (wallClassII_implies_classI r hr (wallSparseValue r a) h)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallSparse_not_classI
#print axioms Agafonov.Wall1949.wallSparse_not_classII
