import Agafonov.Wall1949.WallGreedyOrbit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Parity and nonoverlapping windows in Wall's greedy cycle

This module formalizes the parity/rotation observation in Wall (1949),
Part Three, Section 4, lines 76--78, and the nonoverlapping sampling
observation in Part Three, Section 5, lines 90--92.

The cyclic length-n window beginning at position j is exactly the
binary expansion of the greedy state at j. The last bit of that
window is the parity of its state, and is the leading bit of the
state n-1 positions later. Sampling windows at multiples of n
therefore gives consecutive disjoint blocks; when n divides 2^n,
these blocks partition one full period.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

private theorem wallCycleParity_modulus (n : ℕ) (_hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ, Nat.mul_comm]

private theorem wallCycleParity_low_step (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    (wallOrbitState n hn (j + 1)).val / 2 =
      (wallOrbitState n hn j).val % (2 ^ (n - 1)) := by
  obtain ⟨b, hb⟩ := wallOrbitState_step n hn j
  have hdiv :
      (2 * (wallOrbitState n hn j).val + b.val) / 2 =
        (wallOrbitState n hn j).val := by
    have hbnd := b.isLt
    omega
  calc
    (wallOrbitState n hn (j + 1)).val / 2 =
        ((2 * (wallOrbitState n hn j).val + b.val) % (2 ^ n)) / 2 := by
          rw [hb]
    _ =
        ((2 * (wallOrbitState n hn j).val + b.val) %
          (2 * 2 ^ (n - 1))) / 2 := by
          rw [wallCycleParity_modulus n hn]
    _ =
        ((2 * (wallOrbitState n hn j).val + b.val) / 2) %
          (2 ^ (n - 1)) :=
      Nat.mod_mul_right_div_self _ 2 _
    _ = (wallOrbitState n hn j).val % (2 ^ (n - 1)) := by rw [hdiv]

private theorem wallCycleParity_oldbits (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    ∀ k : ℕ, k ≤ n →
      (wallOrbitState n hn (j + k)).val / 2 ^ k =
        (wallOrbitState n hn j).val % 2 ^ (n - k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.add_zero, pow_zero, Nat.div_one, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt (wallOrbitState n hn j).isLt).symm
  | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hsplit : n - 1 = k + (n - 1 - k) := by omega
      have hp : 2 ^ (n - 1) = 2 ^ k * 2 ^ (n - 1 - k) := by
        calc
          2 ^ (n - 1) = 2 ^ (k + (n - 1 - k)) :=
            congrArg (fun e : ℕ => 2 ^ e) hsplit
          _ = 2 ^ k * 2 ^ (n - 1 - k) := by rw [pow_add]
      have hnext : n - k = (n - 1 - k) + 1 := by omega
      have hpow : 2 ^ (n - k) = 2 ^ (n - 1 - k) * 2 := by
        rw [hnext, pow_succ]
      have hrest : n - (k + 1) = n - 1 - k := by omega
      calc
        (wallOrbitState n hn (j + (k + 1))).val / 2 ^ (k + 1) =
            (wallOrbitState n hn ((j + k) + 1)).val / 2 / 2 ^ k := by
              rw [Nat.add_assoc, pow_succ, Nat.div_div_eq_div_mul]
              ac_rfl
        _ = ((wallOrbitState n hn (j + k)).val % (2 ^ (n - 1))) /
              2 ^ k := by
              rw [wallCycleParity_low_step n hn (j + k)]
        _ = ((wallOrbitState n hn (j + k)).val / 2 ^ k) %
              2 ^ (n - 1 - k) := by
              rw [hp, Nat.mod_mul_right_div_self]
        _ = ((wallOrbitState n hn j).val % 2 ^ (n - k)) %
              2 ^ (n - 1 - k) := by rw [ih (Nat.le_of_lt hk')]
        _ = (wallOrbitState n hn j).val % 2 ^ (n - (k + 1)) := by
              rw [hrest, hpow, Nat.mod_mul_right_mod]

private theorem wallCycleParity_bit_of_shift (n : ℕ) (hn : 1 ≤ n)
    (j k : ℕ) (hk : k < n) :
    (wallOrbitState n hn (j + k)).val / 2 ^ (n - 1) =
      ((wallOrbitState n hn j).val / 2 ^ (n - 1 - k)) % 2 := by
  have hsplit : n - 1 = k + (n - 1 - k) := by omega
  have hp : 2 ^ (n - 1) = 2 ^ k * 2 ^ (n - 1 - k) := by
    calc
      2 ^ (n - 1) = 2 ^ (k + (n - 1 - k)) :=
        congrArg (fun e : ℕ => 2 ^ e) hsplit
      _ = 2 ^ k * 2 ^ (n - 1 - k) := by rw [pow_add]
  have hnext : n - k = (n - 1 - k) + 1 := by omega
  have hpow : 2 ^ (n - k) = 2 ^ (n - 1 - k) * 2 := by
    rw [hnext, pow_succ]
  calc
    (wallOrbitState n hn (j + k)).val / 2 ^ (n - 1) =
        ((wallOrbitState n hn (j + k)).val / 2 ^ k) /
          2 ^ (n - 1 - k) := by rw [hp, Nat.div_div_eq_div_mul]
    _ = ((wallOrbitState n hn j).val % 2 ^ (n - k)) /
          2 ^ (n - 1 - k) := by
            rw [wallCycleParity_oldbits n hn j k (Nat.le_of_lt hk)]
    _ = ((wallOrbitState n hn j).val / 2 ^ (n - 1 - k)) % 2 := by
          rw [hpow, Nat.mod_mul_right_div_self]

/-- The parity of a greedy state is the leading bit of the state
n-1 positions later. Wall (1949), Part Three, Section 4, lines 76--78. -/
theorem wallOrbitState_parity_eq_shifted_leading_bit
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    (wallOrbitState n hn x).val % 2 =
      (wallOrbitState n hn (x + n - 1)).val / 2 ^ (n - 1) := by
  have hk : n - 1 < n := by omega
  have hshift :=
    wallCycleParity_bit_of_shift n hn x (n - 1) hk
  have hindex : x + (n - 1) = x + n - 1 := by omega
  rw [hindex] at hshift
  have hexp : n - 1 - (n - 1) = 0 := by omega
  rw [hexp, pow_zero, Nat.div_one] at hshift
  exact hshift.symm

/-- The parity word is the periodic cycle word shifted by n-1.
Wall (1949), Part Three, Section 4, lines 76--78. -/
theorem wallOrbitState_parity_eq_cycleBit
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    (wallOrbitState n hn x).val % 2 =
      (wallCycleBit n hn (x + n - 1)).val := by
  rw [wallOrbitState_parity_eq_shifted_leading_bit]
  rfl

/-- The state sampled at position k*n is the binary value of the
corresponding nonoverlapping length-n cycle window. Wall (1949),
Part Three, Section 5, lines 90--92. -/
theorem wallCycle_sampled_state_eq_window_value
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (wallOrbitState n hn (k * n)).val =
      ∑ i ∈ Finset.range n,
        (wallCycleBit n hn (k * n + i)).val * 2 ^ (n - 1 - i) := by
  rw [Finset.sum_range, ← wallCycle_window_index n hn (k * n)]
  unfold wallWordIndex
  apply Finset.sum_congr rfl
  intro i _
  have he : n - 1 - i.val = n - (i.val + 1) := by omega
  rw [he]

/-- The sampled length-n intervals are pairwise disjoint when their
indices are distinct. -/
theorem wallCycle_sampled_windows_pairwise_disjoint
    (n : ℕ) :
    ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      Disjoint (Finset.Ico (k₁ * n) (k₁ * n + n))
        (Finset.Ico (k₂ * n) (k₂ * n + n)) := by
  intro k₁ k₂ hne
  apply Finset.disjoint_left.mpr
  intro x hx₁ hx₂
  simp only [Finset.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep : k₁ * n + n ≤ k₂ * n := by
      calc
        k₁ * n + n = (k₁ + 1) * n := by ring
        _ ≤ k₂ * n := Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hlt)
    omega
  · have hsep : k₂ * n + n ≤ k₁ * n := by
      calc
        k₂ * n + n = (k₂ + 1) * n := by ring
        _ ≤ k₁ * n := Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hgt)
    omega

/-- The intervals occupied by the sampled windows cover exactly one
period when n divides 2^n. Together with pairwise disjointness, this
is the finite tiling assertion in Wall (1949), Part Three, Section 5. -/
theorem wallCycle_sampled_windows_tile
    (n : ℕ) (hn : 1 ≤ n) (hdiv : n ∣ 2 ^ n) :
    (Finset.range (2 ^ n / n)).biUnion
        (fun k => Finset.Ico (k * n) (k * n + n)) =
      Finset.range (2 ^ n) := by
  have hnpos : 0 < n := by omega
  have hmul : (2 ^ n / n) * n = 2 ^ n :=
    Nat.div_mul_cancel hdiv
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, hxlo, hxhi⟩
    have hkbound : k * n + n ≤ 2 ^ n := by
      calc
        k * n + n = (k + 1) * n := by ring
        _ ≤ (2 ^ n / n) * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hk)
        _ = 2 ^ n := hmul
    omega
  · intro hx
    refine ⟨x / n, ?_, ?_, ?_⟩
    · apply (Nat.div_lt_iff_lt_mul hnpos).2
      calc
        x < 2 ^ n := hx
        _ = (2 ^ n / n) * n := hmul.symm
    · exact Nat.div_mul_le_self x n
    · have hmod := Nat.mod_lt x hnpos
      have hdm := Nat.div_add_mod' x n
      omega

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallOrbitState_parity_eq_shifted_leading_bit
#print axioms Agafonov.Wall1949.wallOrbitState_parity_eq_cycleBit
#print axioms Agafonov.Wall1949.wallCycle_sampled_state_eq_window_value
#print axioms Agafonov.Wall1949.wallCycle_sampled_windows_pairwise_disjoint
#print axioms Agafonov.Wall1949.wallCycle_sampled_windows_tile
