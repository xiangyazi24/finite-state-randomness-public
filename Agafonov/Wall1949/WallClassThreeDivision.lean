import Agafonov.Wall1949.WallInterleaving
import Agafonov.Wall1949.WallClassTwoDivision
import Agafonov.Wall1949.WallClassThree
import Mathlib.NumberTheory.FermatPsp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Division in Wall's Class III

Wall, *Normal Numbers* (1949), Section 3, Theorem 6: division by any nonzero
integer preserves Class III. For a prime dividing the radix, Theorem 5 is
applied at every power radix; for a prime not dividing it, Fermat's theorem
gives a common interleaving length `p - 1`, and Koksma's difference criterion
with the interleaving lemma concludes. Composite divisors follow by strong
induction over prime factors, negative ones by multiplication by `-1`. The
hypothesis `b ≠ 0` is necessary.
-/

namespace Agafonov.Wall1949

/-- Class III at radix r gives Class II at every positive
power radix r ^ a.
Wall (1949), Section 3, Theorem 6. -/
private theorem wallClassIII_power_classII
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (a : ℕ) (ha : 0 < a) :
    WallClassII (r ^ a) (wall_two_le_pow r a hr (by omega)) x := by
  change WallUD (fun j : ℕ => x * ((r ^ a : ℕ) : ℝ) ^ j)
  simpa only [Nat.cast_pow, pow_mul] using hx a ha

/-- Class II division at a power radix provides the corresponding
uniformly distributed subsequence.
Wall (1949), Section 3, Theorems 5 and 6. -/
private theorem wallClassIII_div_power
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (p a : ℕ) (ha : 0 < a)
    (hdvd : (p : ℤ) ∣ ((r ^ a : ℕ) : ℤ) ∨
      (p : ℤ) ∣ ((r ^ a : ℕ) : ℤ) - 1) :
    WallUD (fun j : ℕ =>
      (x / (p : ℝ)) * (r : ℝ) ^ (a * j)) := by
  have hR : 2 ≤ r ^ a :=
    wall_two_le_pow r a hr (by omega)
  have hC : WallClassII (r ^ a) hR x :=
    wallClassIII_power_classII r hr x hx a ha
  have hD : WallClassII (r ^ a) hR
      (x / ((p : ℤ) : ℝ)) :=
    wallClassII_div (r ^ a) hR x hC (p : ℤ) hdvd
  change WallUD (fun j : ℕ =>
    (x / ((p : ℤ) : ℝ)) * ((r ^ a : ℕ) : ℝ) ^ j) at hD
  simpa only [Int.cast_natCast, Nat.cast_pow, pow_mul] using hD

/-- Fermat's little theorem gives the integer divisibility
needed in the prime-to-radix case.
Wall (1949), Section 3, Theorem 6. -/
private theorem wallFermat_prime_divisor
    (r p : ℕ) (hp : p.Prime) (hcop : ¬ p ∣ r) :
    (p : ℤ) ∣ (r : ℤ) ^ (p - 1) - 1 := by
  have hc : p.Coprime r :=
    (Nat.coprime_or_dvd_of_prime hp r).resolve_right hcop
  have hci : IsCoprime (r : ℤ) (p : ℤ) :=
    hc.symm.isCoprime
  have hm : (r : ℤ) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] :=
    Int.ModEq.pow_card_sub_one_eq_one hp hci
  exact Int.ModEq.dvd hm.symm

/-- Every positive multiple of the Fermat exponent produces
a radix power congruent to one modulo the prime.
Wall (1949), Section 3, Theorem 6. -/
private theorem wallFermat_power_divisor
    (r p : ℕ) (hp : p.Prime) (hcop : ¬ p ∣ r)
    (k : ℕ) :
    (p : ℤ) ∣ ((r ^ (k * (p - 1)) : ℕ) : ℤ) - 1 := by
  have hf := wallFermat_prime_divisor r p hp hcop
  have hpw :
      (p : ℤ) ∣ ((r : ℤ) ^ (p - 1)) ^ k - 1 :=
    hf.trans (sub_one_dvd_pow_sub_one ((r : ℤ) ^ (p - 1)) k)
  have heq :
      ((r : ℤ) ^ (p - 1)) ^ k =
        ((r ^ (k * (p - 1)) : ℕ) : ℤ) := by
    calc
      ((r : ℤ) ^ (p - 1)) ^ k =
          (r : ℤ) ^ ((p - 1) * k) := by rw [pow_mul]
      _ = (r : ℤ) ^ (k * (p - 1)) := by
          rw [Nat.mul_comm (p - 1) k]
      _ = ((r ^ (k * (p - 1)) : ℕ) : ℤ) := by
          norm_cast
  rw [heq] at hpw
  exact hpw

/-- Wall's Theorem 6 for a positive prime divisor.
When p divides r use Class II at every power radix; otherwise use
Fermat, Class II at radices r ^ (k * (p-1)), and the common
interleaving length p-1.
Wall (1949), Section 3, Theorem 6 (s03:20–22,52–54). -/
theorem wallClassIII_div_prime
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (p : ℕ) (hp : p.Prime) :
    WallClassIII r hr (x / (p : ℝ)) := by
  by_cases hd : p ∣ r
  · intro a ha
    have hdivN : p ∣ r ^ a :=
      hd.trans (dvd_pow_self r (Nat.ne_of_gt ha))
    have hdivZ : (p : ℤ) ∣ ((r ^ a : ℕ) : ℤ) := by
      exact_mod_cast hdivN
    exact wallClassIII_div_power r hr x hx p a ha (Or.inl hdivZ)
  · have hL : 0 < p - 1 := by
      have hpTwo := hp.two_le
      omega
    apply wallClassIII_of_interleaved
      r hr (x / (p : ℝ)) (p - 1) hL
    intro k hk
    have ha : 0 < k * (p - 1) :=
      Nat.mul_pos hk hL
    exact wallClassIII_div_power r hr x hx p
      (k * (p - 1)) ha
      (Or.inr (wallFermat_power_divisor r p hp hd k))

/-- Multiplication by a nonzero integer preserves every positive
power-step uniform distribution and hence Class III.
Wall (1949), Section 3, Theorem 6. -/
theorem wallClassIII_int_mul
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (c : ℤ) (hc : c ≠ 0) :
    WallClassIII r hr ((c : ℝ) * x) := by
  intro a ha
  simpa only [mul_assoc] using
    (wallUD_int_mul
      (fun j : ℕ => x * (r : ℝ) ^ (a * j))
      (hx a ha) c hc)

/-- Division by any positive natural number preserves Class III.
The strong-induction hypothesis is polymorphic in the Class-III
input, allowing it to apply after prime division.
Wall (1949), Section 3, Theorem 6. -/
private theorem wallClassIII_div_nat
    (r : ℕ) (hr : 2 ≤ r) :
    ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      WallClassIII r hr x →
        WallClassIII r hr (x / (n : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn x hx
      by_cases hone : n = 1
      · subst n
        simpa using hx
      · obtain ⟨p, hp, hpdvd⟩ :=
          Nat.exists_prime_and_dvd hone
        obtain ⟨m, hm⟩ := hpdvd
        have hmne : m ≠ 0 := by
          intro hmzero
          have hnzero : n = 0 := by
            simpa [hmzero] using hm
          omega
        have hmpos : 0 < m :=
          Nat.pos_of_ne_zero hmne
        have hmlt : m < n := by
          have ht : m < 2 * m := by omega
          have hu : 2 * m ≤ p * m :=
            Nat.mul_le_mul_right m hp.two_le
          rw [hm]
          exact lt_of_lt_of_le ht hu
        have hxprime :
            WallClassIII r hr (x / (p : ℝ)) :=
          wallClassIII_div_prime r hr x hx p hp
        have hrec :
            WallClassIII r hr
              ((x / (p : ℝ)) / (m : ℝ)) :=
          ih m hmlt hmpos (x / (p : ℝ)) hxprime
        have hcast : (n : ℝ) = (p : ℝ) * (m : ℝ) := by
          exact_mod_cast hm
        have hquot :
            x / (n : ℝ) =
              (x / (p : ℝ)) / (m : ℝ) := by
          rw [hcast, ← div_div]
        rw [hquot]
        exact hrec

/-- Wall's Theorem 6: Class III is preserved by division by
every nonzero signed integer. Division by zero is excluded.
Wall (1949), Section 3, Theorem 6 (s03:20–22,52–54). -/
theorem wallClassIII_div
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (b : ℤ) (hb : b ≠ 0) :
    WallClassIII r hr (x / (b : ℝ)) := by
  cases b with
  | ofNat n =>
      have hn : 0 < n := by
        by_contra h
        have hz : n = 0 := Nat.eq_zero_of_not_pos h
        subst n
        exact hb rfl
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
        (wallClassIII_div_nat r hr n hn x hx)
  | negSucc n =>
      have hpos : 0 < n + 1 := by omega
      have hdiv :
          WallClassIII r hr (x / ((n + 1 : ℕ) : ℝ)) :=
        wallClassIII_div_nat r hr (n + 1) hpos x hx
      have hcast :
          ((Int.negSucc n : ℤ) : ℝ) =
            -((n + 1 : ℕ) : ℝ) := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      have hneg :
          x / ((Int.negSucc n : ℤ) : ℝ) =
            (-1 : ℝ) * (x / ((n + 1 : ℕ) : ℝ)) := by
        rw [hcast, div_neg]
        ring
      rw [hneg]
      have hm1 := wallClassIII_int_mul r hr _ hdiv (-1) (by norm_num)
      rwa [Int.cast_neg, Int.cast_one] at hm1

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallClassIII_div_prime
#print axioms Agafonov.Wall1949.wallClassIII_int_mul
#print axioms Agafonov.Wall1949.wallClassIII_div
