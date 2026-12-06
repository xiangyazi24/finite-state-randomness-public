module
public import Agafonov.Wall1949.WallGreedyOrbit
public import Agafonov.Wall1949.WallDeBruijnConcat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# The greedy de Bruijn cycle begins with ones after rotation

Wall (1949), Section 5, line 76, remarks that the greedy de Bruijn
cycle is the largest one and its complement the smallest. This module
defines the length-`2^n` word obtained by rotating Wall's periodic greedy
cycle by `n` positions and proves that its first `n` coordinates are all
one: the initial greedy states are `2^j - 1` for `j ≤ n`, so the window at
orbit index `n` is the all-ones word. The full lexicographic extremality
of the rooted cycle is not proved here.
-/

namespace Agafonov.Wall1949

private theorem wallGreedyVisited_zero_local (n : ℕ) :
    wallGreedyVisited n 0 = {wallGreedy n 0} := rfl

private theorem wallGreedyVisited_succ_local (n j : ℕ) :
    wallGreedyVisited n (j + 1) =
      insert (wallGreedy n (j + 1)) (wallGreedyVisited n j) := rfl

/-- Membership in the visited set of Wall's greedy walk: exactly the
states at indices up to `j`. Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedyVisited_mem_iff (n j : ℕ)
    (p : Fin (2 * 2 ^ (n - 1))) :
    p ∈ wallGreedyVisited n j ↔
      ∃ k : ℕ, k ≤ j ∧ wallGreedy n k = p := by
  induction j with
  | zero =>
      rw [wallGreedyVisited_zero_local]
      constructor
      · intro h
        exact ⟨0, le_rfl, (Finset.mem_singleton.mp h).symm⟩
      · rintro ⟨k, hk, hp⟩
        have hk0 : k = 0 := by omega
        subst k
        exact Finset.mem_singleton.mpr hp.symm
  | succ j ih =>
      rw [wallGreedyVisited_succ_local, Finset.mem_insert, ih]
      constructor
      · rintro (h | ⟨k, hk, hp⟩)
        · exact ⟨j + 1, le_rfl, h.symm⟩
        · exact ⟨k, by omega, hp⟩
      · rintro ⟨k, hk, hp⟩
        by_cases hkj : k ≤ j
        · exact Or.inr ⟨k, hkj, hp⟩
        · have hkeq : k = j + 1 := by omega
          subst k
          exact Or.inl hp.symm

theorem wallNat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hp : 0 < 2 ^ n := pow_pos (by decide : 0 < (2 : ℕ)) _
      calc
        n + 1 ≤ 2 ^ n := by omega
        _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          omega

/-- The initial segment of Wall's greedy orbit is the sequence of
binary integers `0, 1, 3, 7, ...`. Wall (1949), Section 4. -/
theorem wallGreedy_initial_values (n : ℕ) :
    ∀ j : ℕ, j ≤ n →
      ∀ k : ℕ, k ≤ j →
        (wallGreedy n k).val = 2 ^ k - 1 := by
  intro j
  induction j with
  | zero =>
      intro _hj k hk
      have hk0 : k = 0 := by omega
      subst k
      rfl
  | succ j ih =>
      intro hj k hk
      by_cases hkj : k ≤ j
      · exact ih (by omega) k hkj
      · have hkeq : k = j + 1 := by omega
        subst k
        let H : ℕ := 2 ^ (n - 1)
        have hstate : (wallGreedy n j).val = 2 ^ j - 1 :=
          ih (by omega) j le_rfl
        have hpow : 2 ^ j ≤ H := by
          dsimp [H]
          exact pow_le_pow_right₀
            (show (1 : ℕ) ≤ 2 by decide) (by omega)
        have hlow : (wallGreedy n j).val < H := by
          rw [hstate]
          omega
        have hpos : 0 < 2 ^ j :=
          pow_pos (by decide : 0 < (2 : ℕ)) _
        have hoddval :
            (wallOdd H (wallGreedy n j)).val = 2 ^ (j + 1) - 1 := by
          change 2 * (if (wallGreedy n j).val < H then
            (wallGreedy n j).val else (wallGreedy n j).val - H) + 1 =
              2 ^ (j + 1) - 1
          rw [ite_eq_left hlow, hstate, pow_succ]
          omega
        have hnot :
            wallOdd H (wallGreedy n j) ∉ wallGreedyVisited n j := by
          intro hmem
          obtain ⟨r, hrj, hr⟩ :=
            (wallGreedyVisited_mem_iff n j
              (wallOdd H (wallGreedy n j))).mp hmem
          have hrv : (wallGreedy n r).val = 2 ^ r - 1 :=
            ih (by omega) r hrj
          have heq := congrArg Fin.val hr
          rw [hoddval] at heq
          have hpowle : 2 ^ r ≤ 2 ^ j :=
            pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) hrj
          have hsmall : 2 ^ r - 1 ≤ 2 ^ j - 1 := by omega
          have hlarge : 2 ^ j - 1 < 2 ^ (j + 1) - 1 := by
            rw [pow_succ]
            omega
          omega
        have hstep := wallGreedy_step n j
        rw [ite_eq_right hnot] at hstep
        have hval := congrArg Fin.val hstep
        change (wallGreedy n (j + 1)).val =
          (wallOdd H (wallGreedy n j)).val at hval
        rw [hoddval] at hval
        exact hval

private theorem wallWordIndex_head (k : ℕ) (w : Fin (k + 1) → Fin 2) :
    wallWordIndex 2 (k + 1) w =
      (w 0).val * 2 ^ k +
        wallWordIndex 2 k (fun i : Fin k => w i.succ) := by
  have hs (i : Fin k) :
      k + 1 - (i.succ.val + 1) = k - (i.val + 1) := by
    simp only [Fin.val_succ]
    omega
  unfold wallWordIndex
  rw [Fin.sum_univ_succ]
  simp_rw [hs]
  simp

private theorem wallWordIndex_eq_max_all_ones (k : ℕ)
    (w : Fin k → Fin 2)
    (h : wallWordIndex 2 k w = 2 ^ k - 1) :
    ∀ i : Fin k, w i = 1 := by
  induction k with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ k ih =>
      have htail_lt :
          wallWordIndex 2 k (fun i : Fin k => w i.succ) < 2 ^ k :=
        wallWordIndex_lt_pow 2 k (fun i : Fin k => w i.succ)
      have hheadval : (w 0).val = 1 := by
        by_contra _hne
        have hzero : (w 0).val = 0 := by
          have hb := (w 0).isLt
          omega
        rw [wallWordIndex_head, hzero, pow_succ] at h
        omega
      have htail :
          wallWordIndex 2 k (fun i : Fin k => w i.succ) = 2 ^ k - 1 := by
        rw [wallWordIndex_head, hheadval, pow_succ] at h
        omega
      have hhead : w 0 = 1 := Fin.ext hheadval
      have htailAll := ih (fun i : Fin k => w i.succ) htail
      intro i
      cases i using Fin.cases with
      | zero => exact hhead
      | succ i => exact htailAll i

/-- The length-2^n word obtained by shifting Wall's periodic greedy cycle
by n positions. Coordinates are read from left to right, with coordinate
zero the most significant digit; thus lexicographic order agrees with
binary-integer order. The shift is rooted at the all-ones n-window.
Wall (1949), Section 5, line 76. -/
def wallGreedyRotated (n : ℕ) (hn : 1 ≤ n) :
    Fin (2 ^ n) → Fin 2 :=
  fun j => wallCycleBit n hn (n + j.val)

/-- The first n digits of the rotated greedy word are all one.
Wall (1949), Section 5, line 76. -/
theorem wallGreedyRotated_first_n (n : ℕ) (hn : 1 ≤ n) :
    ∀ i : Fin n,
      wallGreedyRotated n hn
        ⟨i.val, Nat.lt_trans i.isLt (wallNat_lt_two_pow n)⟩ = 1 := by
  have hnlt : n < 2 ^ n := wallNat_lt_two_pow n
  have hstate : (wallOrbitState n hn n).val = 2 ^ n - 1 := by
    change (wallGreedy n (n % 2 ^ n)).val = 2 ^ n - 1
    rw [Nat.mod_eq_of_lt hnlt]
    exact wallGreedy_initial_values n n le_rfl n le_rfl
  have hwindow := wallCycle_window_index n hn n
  rw [hstate] at hwindow
  have hbits := wallWordIndex_eq_max_all_ones n
    (fun i : Fin n => wallCycleBit n hn (n + i.val)) hwindow
  intro i
  exact hbits i


end Agafonov.Wall1949
