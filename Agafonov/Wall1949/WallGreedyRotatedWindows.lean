import Agafonov.Wall1949.WallGreedyWrapBlocker
import Agafonov.Wall1949.WallDeBruijnConcat
import Agafonov.Wall1949.WallGreedyOrbit
import Agafonov.Wall1949.WallGreedyExtremal
import Mathlib.Data.Nat.ModEq

/-!
# Cyclic windows of the rotated greedy cycle

The rotation of Wall's periodic greedy cycle by n positions is again
a cyclic de Bruijn word. Its window beginning at p is the greedy state
at orbit time n + p, with the time reduced modulo the cycle length.
These are the rotation and window-state bridges used in Wall's
lexicographic extremality argument, Normal numbers (1949), Section 5.
-/

namespace Agafonov.Wall1949

private theorem wallGreedyRotated_nat_lt_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hp : 0 < 2 ^ n :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      calc
        n + 1 ≤ 2 ^ n := by omega
        _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          omega

private theorem wallCycleBit_periodic_mul
    (n : ℕ) (hn : 1 ≤ n) (j k : ℕ) :
    wallCycleBit n hn (j + k * 2 ^ n) = wallCycleBit n hn j := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hindex :
          j + (k + 1) * 2 ^ n = (j + k * 2 ^ n) + 2 ^ n := by
        rw [Nat.succ_mul]
        omega
      rw [hindex, wallCycleBit_periodic, ih]

/-- Periodicity identifies a time with its remainder modulo the cycle
length. -/
private theorem wallCycleBit_mod
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    wallCycleBit n hn (k % 2 ^ n) = wallCycleBit n hn k := by
  have h := wallCycleBit_periodic_mul n hn (k % 2 ^ n) (k / 2 ^ n)
  rw [Nat.mod_add_div' k (2 ^ n)] at h
  exact h.symm

/-- Periodicity also identifies a time with its remainder modulo the
cycle length, including after an arbitrary fixed offset. -/
private theorem wallCycleBit_add_mod
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    wallCycleBit n hn (n + j % 2 ^ n) =
      wallCycleBit n hn (n + j) := by
  have hdecomp :
      n + j = (n + j % 2 ^ n) + (j / 2 ^ n) * 2 ^ n := by
    calc
      n + j = n + (j % 2 ^ n + 2 ^ n * (j / 2 ^ n)) :=
        congrArg (fun x : ℕ => n + x) (Nat.mod_add_div j (2 ^ n)).symm
      _ = (n + j % 2 ^ n) + (j / 2 ^ n) * 2 ^ n := by
        rw [Nat.mul_comm (2 ^ n) (j / 2 ^ n), ← Nat.add_assoc]
  rw [hdecomp]
  exact (wallCycleBit_periodic_mul n hn (n + j % 2 ^ n) (j / 2 ^ n)).symm

/-- A wrapped window of the rotated word is the corresponding
consecutive window of the periodic greedy bit stream. -/
private theorem wallGreedyRotated_window_eq
    (n : ℕ) (hn : 1 ≤ n) (p : Fin (2 ^ n)) :
    wallCyclicWindow n (wallGreedyRotated n hn) p =
      fun t : Fin n => wallCycleBit n hn (n + p.val + t.val) := by
  funext t
  change
    wallCycleBit n hn (n + (p.val + t.val) % 2 ^ n) =
      wallCycleBit n hn (n + p.val + t.val)
  simpa only [Nat.add_assoc] using
    wallCycleBit_add_mod n hn (p.val + t.val)

/-- Rotating a cyclic de Bruijn word preserves the unique occurrence
of every length-n word. Wall (1949), Section 5. -/
theorem wallGreedyRotated_isCyclicDeBruijn
    (n : ℕ) (hn : 1 ≤ n) :
    IsCyclicDeBruijn n (wallGreedyRotated n hn) := by
  have hMpos : 0 < 2 ^ n :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  intro w
  obtain ⟨j, hj, hjuniq⟩ := wallCycle_deBruijn n hn w
  let pval : ℕ :=
    if n ≤ j.val then j.val - n else j.val + 2 ^ n - n
  have hpval_lt : pval < 2 ^ n := by
    have hnlt' := wallGreedyRotated_nat_lt_pow n
    dsimp [pval]
    split_ifs with h
    · omega
    · have hnlt := wallGreedyRotated_nat_lt_pow n
      omega
  let p : Fin (2 ^ n) := ⟨pval, hpval_lt⟩
  have hpstart : (n + p.val) % (2 ^ n) = j.val := by
    change (n + pval) % (2 ^ n) = j.val
    have hnlt' := wallGreedyRotated_nat_lt_pow n
    dsimp [pval]
    split_ifs with h
    · rw [show n + (j.val - n) = j.val by omega,
        Nat.mod_eq_of_lt j.isLt]
    · rw [show n + (j.val + 2 ^ n - n) = j.val + 2 ^ n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hmodStart : Nat.ModEq (2 ^ n) (n + p.val) j.val := by
    change (n + p.val) % (2 ^ n) = j.val % (2 ^ n)
    rw [hpstart, Nat.mod_eq_of_lt j.isLt]
  have hwindow :
      wallCyclicWindow n (wallGreedyRotated n hn) p = w := by
    funext t
    rw [wallGreedyRotated_window_eq]
    have hshift := hmodStart.add_right t.val
    change
      (n + p.val + t.val) % (2 ^ n) =
        (j.val + t.val) % (2 ^ n) at hshift
    calc
      wallCycleBit n hn (n + p.val + t.val) =
          wallCycleBit n hn ((n + p.val + t.val) % (2 ^ n)) :=
        (wallCycleBit_mod n hn (n + p.val + t.val)).symm
      _ = wallCycleBit n hn ((j.val + t.val) % (2 ^ n)) :=
        congrArg (wallCycleBit n hn) hshift
      _ = wallCycleBit n hn (j.val + t.val) :=
        wallCycleBit_mod n hn (j.val + t.val)
      _ = w t := congrFun hj t
  refine ⟨p, hwindow, ?_⟩
  intro p' hp'
  have hshiftWindow :
      (fun t : Fin n =>
        wallCycleBit n hn (n + p'.val + t.val)) = w := by
    simpa only [wallGreedyRotated_window_eq] using hp'
  let j' : Fin (2 ^ n) :=
    ⟨(n + p'.val) % (2 ^ n), Nat.mod_lt _ hMpos⟩
  have hmodStart' : Nat.ModEq (2 ^ n) (n + p'.val) j'.val := by
    change
      (n + p'.val) % (2 ^ n) = j'.val % (2 ^ n)
    simp [j']
  have hcycle :
      (fun t : Fin n => wallCycleBit n hn (j'.val + t.val)) = w := by
    funext t
    have hshift := hmodStart'.add_right t.val
    change
      (n + p'.val + t.val) % (2 ^ n) =
        (j'.val + t.val) % (2 ^ n) at hshift
    calc
      wallCycleBit n hn (j'.val + t.val) =
          wallCycleBit n hn ((j'.val + t.val) % (2 ^ n)) :=
        (wallCycleBit_mod n hn (j'.val + t.val)).symm
      _ = wallCycleBit n hn ((n + p'.val + t.val) % (2 ^ n)) :=
        congrArg (wallCycleBit n hn) hshift.symm
      _ = wallCycleBit n hn (n + p'.val + t.val) :=
        wallCycleBit_mod n hn (n + p'.val + t.val)
      _ = w t := congrFun hshiftWindow t
  have hj' : j' = j := hjuniq j' hcycle
  have hpstart' : (n + p'.val) % (2 ^ n) = j.val := by
    simpa [j'] using congrArg Fin.val hj'
  have hshiftMod :
      Nat.ModEq (2 ^ n) (n + p.val) (n + p'.val) := by
    change
      (n + p.val) % (2 ^ n) = (n + p'.val) % (2 ^ n)
    rw [hpstart, hpstart']
  have hcancel :=
    Nat.ModEq.add_left_cancel' n hshiftMod
  have hval : p.val = p'.val :=
    Nat.ModEq.eq_of_lt_of_lt hcancel p.isLt p'.isLt
  exact Fin.ext hval.symm

/-- The length-n window at position p of the rotated greedy word
encodes the greedy state at time n+p modulo 2^n. The cast from the
original half-modulus state type preserves its natural-number value.
Wall (1949), Section 5, window/state correspondence. -/
theorem wallGreedyRotated_window_value
    (n : ℕ) (hn : 1 ≤ n) (p : Fin (2 ^ n)) :
    wallWordIndex 2 n
      (wallCyclicWindow n (wallGreedyRotated n hn) p) =
        (wallGreedy n ((n + p.val) % 2 ^ n)).val := by
  calc
    wallWordIndex 2 n
        (wallCyclicWindow n (wallGreedyRotated n hn) p) =
      wallWordIndex 2 n
        (fun t : Fin n => wallCycleBit n hn (n + p.val + t.val)) := by
          rw [wallGreedyRotated_window_eq]
    _ = (wallOrbitState n hn (n + p.val)).val :=
      wallCycle_window_index n hn (n + p.val)
    _ = (wallGreedy n ((n + p.val) % 2 ^ n)).val := rfl

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallGreedyRotated_isCyclicDeBruijn
#print axioms Agafonov.Wall1949.wallGreedyRotated_window_value
