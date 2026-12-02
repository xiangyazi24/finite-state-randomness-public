import Agafonov.Wall1949.WallGreedyOrbit
import Agafonov.Wall1949.WallGreedyCycle
import Agafonov.Wall1949.WallGreedyExtremal

/-!
# Appended bits in Wall's greedy cycle

The bit appended on the transition from the state at time j to the
state at time j+1 is the low bit of the new state. A zero appended
bit means that the odd successor was already visited. These are the
digit and visit witnesses used in Wall's greedy-cycle argument,
Normal numbers (1949), Part Three, Section 5.
-/

namespace Agafonov.Wall1949

private theorem wallGreedyBitWitness_modulus (n : ℕ) (hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ, Nat.mul_comm]

private theorem wallGreedyBitWitness_orbitState_low_step
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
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
          rw [wallGreedyBitWitness_modulus n hn]
    _ =
        ((2 * (wallOrbitState n hn j).val + b.val) / 2) %
          (2 ^ (n - 1)) :=
      Nat.mod_mul_right_div_self _ 2 _
    _ = (wallOrbitState n hn j).val % (2 ^ (n - 1)) := by rw [hdiv]

private theorem wallGreedyBitWitness_orbitState_oldbits
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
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
              rw [wallGreedyBitWitness_orbitState_low_step n hn (j + k)]
        _ = ((wallOrbitState n hn (j + k)).val / 2 ^ k) %
              2 ^ (n - 1 - k) := by
              rw [hp, Nat.mod_mul_right_div_self]
        _ = ((wallOrbitState n hn j).val % 2 ^ (n - k)) %
              2 ^ (n - 1 - k) := by rw [ih (Nat.le_of_lt hk')]
        _ = (wallOrbitState n hn j).val % 2 ^ (n - (k + 1)) := by
              rw [hrest, hpow, Nat.mod_mul_right_mod]

private theorem wallGreedyBitWitness_orbitState_bit_of_shift
    (n : ℕ) (hn : 1 ≤ n) (j k : ℕ) (hk : k < n) :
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
            rw [wallGreedyBitWitness_orbitState_oldbits n hn j k (Nat.le_of_lt hk)]
    _ = ((wallOrbitState n hn j).val / 2 ^ (n - 1 - k)) % 2 := by
          rw [hpow, Nat.mod_mul_right_div_self]

private theorem wallGreedyBitWitness_odd_val_mod
    (H : ℕ) (p : Fin (2 * H)) :
    (wallOdd H p).val = (2 * p.val + 1) % (2 * H) := by
  change
    2 * (if p.val < H then p.val else p.val - H) + 1 =
      (2 * p.val + 1) % (2 * H)
  by_cases hp : p.val < H
  · rw [if_pos hp]
    have hlt : 2 * p.val + 1 < 2 * H := by omega
    rw [Nat.mod_eq_of_lt hlt]
  · have hge : H ≤ p.val := by omega
    have hlt : 2 * (p.val - H) + 1 < 2 * H := by omega
    have hdecomp :
        2 * p.val + 1 = 2 * H + (2 * (p.val - H) + 1) := by omega
    rw [if_neg hp, hdecomp, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hlt]

/-- The rotated cycle bit at j is the low bit of the greedy state
at time j+1. Wall (1949), Part Three, Section 5: the appended digit
on the transition v_j to v_(j+1) is c_(j+n). -/
theorem wallGreedyRotated_bit_eq_succ_low
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ)
    (hj : j + 1 < 2 ^ n) :
    (wallGreedyRotated n hn ⟨j, by omega⟩).val =
      (wallGreedy n (j + 1)).val % 2 := by
  have hshift :=
    wallGreedyBitWitness_orbitState_bit_of_shift n hn (j + 1)
      (n - 1) (by omega)
  have hindex : (j + 1) + (n - 1) = n + j := by omega
  rw [hindex] at hshift
  have hstate :
      (wallOrbitState n hn (j + 1)).val =
        (wallGreedy n (j + 1)).val := by
    change (wallGreedy n ((j + 1) % 2 ^ n)).val =
      (wallGreedy n (j + 1)).val
    rw [Nat.mod_eq_of_lt hj]
  have hbit :
      (wallCycleBit n hn (n + j)).val =
        (wallGreedy n (j + 1)).val % 2 := by
    rw [Nat.sub_self, pow_zero, Nat.div_one, hstate] at hshift
    exact hshift
  change (wallCycleBit n hn (n + j)).val =
    (wallGreedy n (j + 1)).val % 2
  exact hbit

/-- A zero appended digit means that the preferred odd successor
was already visited. The visited-set characterization then supplies
an earlier visit index. Wall (1949), Part Three, Section 5. -/
theorem wallGreedy_odd_visited_of_bit_zero
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ)
    (hj : j + 1 < 2 ^ n)
    (hG : wallGreedyRotated n hn ⟨j, by omega⟩ = 0) :
    ∃ k : ℕ, k ≤ j ∧
      (wallGreedy n k).val =
        (2 * (wallGreedy n j).val + 1) % 2 ^ n := by
  let H : ℕ := 2 ^ (n - 1)
  have hmod : 2 * H = 2 ^ n := by
    dsimp [H]
    exact wallGreedyBitWitness_modulus n hn
  have hGval :
      (wallGreedyRotated n hn ⟨j, by omega⟩).val = 0 := by
    exact congrArg Fin.val hG
  have hlow :=
    wallGreedyRotated_bit_eq_succ_low n hn j hj
  have hzero : (wallGreedy n (j + 1)).val % 2 = 0 := by
    rw [hGval] at hlow
    exact hlow.symm
  have hmem :
      wallOdd H (wallGreedy n j) ∈ wallGreedyVisited n j := by
    by_contra hnot
    have hstep := wallGreedy_step_mod n j
    rw [if_neg hnot] at hstep
    have hparity :
        ((2 * (wallGreedy n j).val + 1) % (2 * 2 ^ (n - 1))) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _
        (show 2 ∣ 2 * 2 ^ (n - 1) from ⟨2 ^ (n - 1), rfl⟩)]
      omega
    have hcontra :=
      congrArg (fun x : ℕ => x % 2) hstep
    rw [hzero, hparity] at hcontra
    omega
  obtain ⟨k, hk, hvisit⟩ :=
    (wallGreedyVisited_mem_iff n j
      (wallOdd H (wallGreedy n j))).mp hmem
  refine ⟨k, hk, ?_⟩
  rw [hvisit, wallGreedyBitWitness_odd_val_mod H]
  exact congrArg (fun M => (2 * (wallGreedy n j).val + 1) % M) hmod

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallGreedyRotated_bit_eq_succ_low
#print axioms Agafonov.Wall1949.wallGreedy_odd_visited_of_bit_zero
