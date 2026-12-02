import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Agafonov.Wall1949

/-!
# Wall 1949, Section 4, Theorem 9: the greedy doubling walk

D. D. Wall, *Normal numbers* (1949), Section 4, Theorem 9. The greedy walk on
residues mod `2^n` starts at `0` and moves from `v` to `2v + 1` unless that
residue was already visited, and otherwise to `2v`. Its first `2^n` values
are a permutation of the residues (`wallGreedy_theoremNine`); the walk then
returns to `0` (`wallGreedy_return`) from `2^(n-1)` (`wallGreedy_last`, the
corollary). The printed proof cancels the doubling modulo `2^n` and loses the
second preimage `2^(n-1)`; the proof here uses both preimages: every visited
nonzero even state has both doubling preimages visited earlier
(`wallGreedy_two_parents`), so the first repetition returns to `0`
(`wallGreedy_first_repeat_root`), the visited set is closed under doubling
preimages, hence everything, and the first repetition is at index `2^n`
(`wallGreedy_first_repeat_ge`).
-/

open scoped BigOperators

/-- The lower representative in a pair of states separated by half
the modulus. -/
private def wallLow (H : ℕ) (p : Fin (2 * H)) : ℕ :=
  if p.val < H then p.val else p.val - H

private theorem wallLow_lt (H : ℕ) (p : Fin (2 * H)) :
    wallLow H p < H := by
  unfold wallLow
  split_ifs with hp
  · exact hp
  · have := p.isLt
    omega

/-- Doubling modulo twice the half-modulus, using canonical
representatives. Wall (1949), Section 4, Theorem 9. -/
def wallEven (H : ℕ) (p : Fin (2 * H)) : Fin (2 * H) :=
  ⟨2 * wallLow H p, by have h := wallLow_lt H p; omega⟩

/-- The preferred odd successor in Wall's greedy walk.
Wall (1949), Section 4, Theorem 9. -/
def wallOdd (H : ℕ) (p : Fin (2 * H)) : Fin (2 * H) :=
  ⟨2 * wallLow H p + 1, by have h := wallLow_lt H p; omega⟩

private theorem wallEven_val (H : ℕ) (p : Fin (2 * H)) :
    (wallEven H p).val = 2 * wallLow H p := rfl

private theorem wallOdd_val (H : ℕ) (p : Fin (2 * H)) :
    (wallOdd H p).val = 2 * wallLow H p + 1 := rfl

private theorem wallOdd_ne_even (H : ℕ)
    (p q : Fin (2 * H)) : wallOdd H p ≠ wallEven H q := by
  intro h
  have hv := congrArg Fin.val h
  rw [wallOdd_val, wallEven_val] at hv
  omega

private theorem wallEven_of_odd_eq (H : ℕ)
    (p q : Fin (2 * H))
    (h : wallOdd H p = wallOdd H q) :
    wallEven H p = wallEven H q := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [wallOdd_val] at hv
  simp only [wallEven_val]
  omega

/-- The lower preimage of a doubled residue.
Wall (1949), Section 4, Theorem 9. -/
def wallParentLow (H : ℕ) (p : Fin (2 * H)) :
    Fin (2 * H) :=
  ⟨wallLow H p, by have h := wallLow_lt H p; omega⟩

/-- The upper preimage, differing by half the modulus.
Wall (1949), Section 4, Theorem 9. -/
def wallParentHigh (H : ℕ) (p : Fin (2 * H)) :
    Fin (2 * H) :=
  ⟨wallLow H p + H, by have h := wallLow_lt H p; omega⟩

private theorem wallLow_parentLow (H : ℕ) (p : Fin (2 * H)) :
    wallLow H (wallParentLow H p) = wallLow H p := by
  change (if wallLow H p < H then wallLow H p
    else wallLow H p - H) = wallLow H p
  rw [if_pos (wallLow_lt H p)]

private theorem wallLow_parentHigh (H : ℕ) (p : Fin (2 * H)) :
    wallLow H (wallParentHigh H p) = wallLow H p := by
  have hnot : ¬ wallLow H p + H < H := by omega
  change (if wallLow H p + H < H then wallLow H p + H
    else wallLow H p + H - H) = wallLow H p
  rw [if_neg hnot]
  omega

/-- Every doubled state has precisely its lower and upper
half-modulus preimages, including the two distinct preimages
of zero. Wall (1949), Section 4, Theorem 9, repaired
first-repetition argument. -/
theorem wallGreedy_doubling_preimages (H : ℕ)
    (p : Fin (2 * H)) :
    (∀ q : Fin (2 * H),
      wallEven H q = wallEven H p ↔
        q = wallParentLow H p ∨ q = wallParentHigh H p) ∧
    wallParentLow H p ≠ wallParentHigh H p := by
  constructor
  · intro q
    constructor
    · intro heq
      have hlow : wallLow H q = wallLow H p := by
        have hh := congrArg Fin.val heq
        simp only [wallEven_val] at hh
        omega
      by_cases hq : q.val < H
      · left
        apply Fin.ext
        change q.val = wallLow H p
        have h : wallLow H q = q.val := by
          simp [wallLow, hq]
        rwa [h] at hlow
      · right
        apply Fin.ext
        change q.val = wallLow H p + H
        have h : wallLow H q = q.val - H := by
          simp [wallLow, hq]
        rw [h] at hlow
        have hh : H ≤ q.val := by omega
        omega
    · rintro (rfl | rfl)
      · apply Fin.ext
        simp only [wallEven_val, wallLow_parentLow]
      · apply Fin.ext
        simp only [wallEven_val, wallLow_parentHigh]
  · intro h
    have hh := congrArg Fin.val h
    have hH : 0 < H := by
      have hp := p.isLt
      omega
    change wallLow H p = wallLow H p + H at hh
    omega

private theorem wallEven_fiber_exhaust (H : ℕ)
    (u v p : Fin (2 * H)) (huv : u ≠ v)
    (hvu : wallEven H v = wallEven H u)
    (hpu : wallEven H p = wallEven H u) :
    p = u ∨ p = v := by
  let lo := wallParentLow H u
  let hi := wallParentHigh H u
  have hu : u = lo ∨ u = hi :=
    ((wallGreedy_doubling_preimages H u).1 u).mp rfl
  have hv : v = lo ∨ v = hi :=
    ((wallGreedy_doubling_preimages H u).1 v).mp hvu
  have hp : p = lo ∨ p = hi :=
    ((wallGreedy_doubling_preimages H u).1 p).mp hpu
  rcases hu with hu | hu
  · rcases hv with hv | hv
    · exact (huv (hu.trans hv.symm)).elim
    · rcases hp with hp | hp
      · exact Or.inl (hp.trans hu.symm)
      · exact Or.inr (hp.trans hv.symm)
  · rcases hv with hv | hv
    · rcases hp with hp | hp
      · exact Or.inr (hp.trans hv.symm)
      · exact Or.inl (hp.trans hu.symm)
    · exact (huv (hu.trans hv.symm)).elim

/-- The finite visited history of Wall's greedy walk, including
the current state. Its successor chooses the odd branch exactly
when that candidate is absent from the recorded past.
Wall (1949), Section 4, Theorem 9. -/
private def wallGreedyRecord (H : ℕ) (hH : 0 < H) :
    ℕ → Fin (2 * H) × Finset (Fin (2 * H))
  | 0 =>
      let z : Fin (2 * H) := ⟨0, by omega⟩
      (z, {z})
  | j + 1 =>
      let s := wallGreedyRecord H hH j
      let next := if wallOdd H s.1 ∈ s.2
        then wallEven H s.1 else wallOdd H s.1
      (next, insert next s.2)

/-- The greedy state at position j in the modulus
2 * 2^(n-1) = 2^n (for n ≥ 1).
Wall (1949), Section 4, Theorem 9. -/
def wallGreedy (n j : ℕ) : Fin (2 * 2 ^ (n - 1)) :=
  (wallGreedyRecord (2 ^ (n - 1))
    (pow_pos (by decide : 0 < (2 : ℕ)) _) j).1

/-- Exactly the states visited at positions 0 through j.
Wall (1949), Section 4, Theorem 9. -/
def wallGreedyVisited (n j : ℕ) :
    Finset (Fin (2 * 2 ^ (n - 1))) :=
  (wallGreedyRecord (2 ^ (n - 1))
    (pow_pos (by decide : 0 < (2 : ℕ)) _) j).2

private theorem wallGreedy_zero (n : ℕ) :
    wallGreedy n 0 = 0 := rfl

private theorem wallGreedyVisited_zero (n : ℕ) :
    wallGreedyVisited n 0 = {wallGreedy n 0} := rfl

private theorem wallGreedyVisited_succ (n j : ℕ) :
    wallGreedyVisited n (j + 1) =
      insert (wallGreedy n (j + 1)) (wallGreedyVisited n j) := rfl

/-- Wall's literal prefer-odd step equation: choose 2v+1
modulo 2^n if unvisited, and 2v modulo 2^n otherwise.
Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_step (n j : ℕ) :
    wallGreedy n (j + 1) =
      if wallOdd (2 ^ (n - 1)) (wallGreedy n j) ∈
          wallGreedyVisited n j
      then wallEven (2 ^ (n - 1)) (wallGreedy n j)
      else wallOdd (2 ^ (n - 1)) (wallGreedy n j) := rfl

private theorem wallGreedyVisited_iff (n j : ℕ)
    (p : Fin (2 * 2 ^ (n - 1))) :
    p ∈ wallGreedyVisited n j ↔
      ∃ k : ℕ, k ≤ j ∧ wallGreedy n k = p := by
  induction j with
  | zero =>
      rw [wallGreedyVisited_zero]
      constructor
      · intro h
        exact ⟨0, le_rfl,
          (Finset.mem_singleton.mp h).symm⟩
      · rintro ⟨k, hk, hp⟩
        have : k = 0 := by omega
        subst k
        exact Finset.mem_singleton.mpr hp.symm
  | succ j ih =>
      rw [wallGreedyVisited_succ, Finset.mem_insert, ih]
      constructor
      · rintro (h | ⟨k, hk, hp⟩)
        · exact ⟨j + 1, le_rfl, h.symm⟩
        · exact ⟨k, Nat.le_succ_of_le hk, hp⟩
      · rintro ⟨k, hk, hp⟩
        by_cases hkj : k ≤ j
        · exact Or.inr ⟨k, hkj, hp⟩
        · have hkeq : k = j + 1 := by omega
          subst k
          exact Or.inl hp.symm


private theorem wallGreedy_one (n : ℕ) :
    (wallGreedy n 1).val = 1 := by
  let H := 2 ^ (n - 1)
  have hH : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hodd : wallOdd H (wallGreedy n 0) ≠ wallGreedy n 0 := by
    intro h
    have hv := congrArg Fin.val h
    have hzero : (wallGreedy n 0).val = 0 := by
      simp [wallGreedy_zero]
    rw [wallOdd_val, hzero] at hv
    have hlow : wallLow H (wallGreedy n 0) = 0 := by
      simp [wallGreedy_zero, wallLow, hH]
    rw [hlow] at hv
    omega
  have hnot :
      wallOdd H (wallGreedy n 0) ∉ wallGreedyVisited n 0 := by
    rw [wallGreedyVisited_zero]
    simpa only [Finset.mem_singleton] using hodd
  change (wallGreedy n (0 + 1)).val = 1
  rw [wallGreedy_step, if_neg hnot, wallOdd_val]
  simp [wallGreedy_zero, wallLow]

/-- Before the first repetition, every visited nonzero even
state has both distinct doubling parents earlier in the walk.
The witness t is the earlier visit to the rejected odd successor.
Wall (1949), Section 4, Theorem 9, repaired first-repetition proof. -/
theorem wallGreedy_two_parents (n b j : ℕ)
    (hj : 0 < j) (hjb : j < b)
    (hfirst : ∀ a c : ℕ, a < c → c < b →
      wallGreedy n a ≠ wallGreedy n c)
    (heven : ∃ p : Fin (2 * 2 ^ (n - 1)),
      wallEven (2 ^ (n - 1)) p = wallGreedy n j) :
    ∃ t : ℕ, 0 < t ∧ t < j ∧
      wallEven (2 ^ (n - 1)) (wallGreedy n (j - 1)) =
        wallGreedy n j ∧
      wallEven (2 ^ (n - 1)) (wallGreedy n (t - 1)) =
        wallGreedy n j ∧
      wallGreedy n (j - 1) ≠ wallGreedy n (t - 1) := by
  let H := 2 ^ (n - 1)
  have hjid : j - 1 + 1 = j := by omega
  have hstep := wallGreedy_step n (j - 1)
  rw [hjid] at hstep
  by_cases hchoose :
      wallOdd H (wallGreedy n (j - 1)) ∈
        wallGreedyVisited n (j - 1)
  · have hyEven :
        wallGreedy n j = wallEven H (wallGreedy n (j - 1)) := by
      simpa only [H, if_pos hchoose] using hstep
    obtain ⟨t, htLe, htOdd⟩ :=
      (wallGreedyVisited_iff n (j - 1)
        (wallOdd H (wallGreedy n (j - 1)))).mp hchoose
    have htPos : 0 < t := by
      by_contra htNot
      have ht0 : t = 0 := by omega
      subst t
      have hOddZero :
          wallOdd H (wallGreedy n (j - 1)) ≠ wallGreedy n 0 := by
        intro hz
        have hv := congrArg Fin.val hz
        have hzero : (wallGreedy n 0).val = 0 := by
          simp [wallGreedy_zero]
        rw [wallOdd_val, hzero] at hv
        omega
      exact hOddZero htOdd.symm
    have htlt : t < j := by omega
    have htid : t - 1 + 1 = t := by omega
    have htStep := wallGreedy_step n (t - 1)
    rw [htid] at htStep
    have htNot :
        wallOdd H (wallGreedy n (t - 1)) ∉
          wallGreedyVisited n (t - 1) := by
      intro hmem
      have hEvenAt :
          wallGreedy n t = wallEven H (wallGreedy n (t - 1)) := by
        simpa only [H, if_pos hmem] using htStep
      exact (wallOdd_ne_even H (wallGreedy n (j - 1))
        (wallGreedy n (t - 1))) (htOdd.symm.trans hEvenAt)
    have hOddAt :
        wallGreedy n t = wallOdd H (wallGreedy n (t - 1)) := by
      simpa only [H, if_neg htNot] using htStep
    have hEqualEven :
        wallEven H (wallGreedy n (j - 1)) =
          wallEven H (wallGreedy n (t - 1)) :=
      wallEven_of_odd_eq H _ _
        (htOdd.symm.trans hOddAt)
    have hDistinct :
        wallGreedy n (j - 1) ≠ wallGreedy n (t - 1) := by
      intro h
      exact (hfirst (t - 1) (j - 1) (by omega) (by omega)) h.symm
    exact ⟨t, htPos, htlt, hyEven.symm,
      hEqualEven.symm.trans hyEven.symm, hDistinct⟩
  · have hyOdd :
        wallGreedy n j = wallOdd H (wallGreedy n (j - 1)) := by
      simpa only [H, if_neg hchoose] using hstep
    obtain ⟨p, hp⟩ := heven
    exact ((wallOdd_ne_even H (wallGreedy n (j - 1)) p)
      (hyOdd.symm.trans hp.symm)).elim

private theorem wallGreedy_repeat_even (n b a : ℕ)
    (hb : 0 < b) (ha : a < b)
    (hr : wallGreedy n b = wallGreedy n a) :
    wallEven (2 ^ (n - 1)) (wallGreedy n (b - 1)) =
      wallGreedy n b := by
  let H := 2 ^ (n - 1)
  have hbid : b - 1 + 1 = b := by omega
  have hs := wallGreedy_step n (b - 1)
  rw [hbid] at hs
  by_cases hOld :
      wallOdd H (wallGreedy n (b - 1)) ∈
        wallGreedyVisited n (b - 1)
  · have h : wallGreedy n b =
        wallEven H (wallGreedy n (b - 1)) := by
      simpa only [H, if_pos hOld] using hs
    exact h.symm
  · have hOdd : wallGreedy n b =
        wallOdd H (wallGreedy n (b - 1)) := by
      simpa only [H, if_neg hOld] using hs
    have hmem :
        wallOdd H (wallGreedy n (b - 1)) ∈
          wallGreedyVisited n (b - 1) :=
      (wallGreedyVisited_iff n (b - 1) _).mpr
        ⟨a, by omega, (hOdd.symm.trans hr).symm⟩
    exact (hOld hmem).elim

/-- The repeated state at the first collision must be the initial
zero, and its predecessor must be the *other* preimage of zero,
namely the half-modulus. This does not cancel doubling.
Wall (1949), Section 4, Theorem 9 and its corollary. -/
theorem wallGreedy_first_repeat_root (n b a : ℕ)
    (hb : 0 < b) (ha : a < b)
    (hr : wallGreedy n b = wallGreedy n a)
    (hfirst : ∀ i j : ℕ, i < j → j < b →
      wallGreedy n i ≠ wallGreedy n j) :
    a = 0 ∧
      wallGreedy n b = wallGreedy n 0 ∧
      wallGreedy n (b - 1) =
        wallParentHigh (2 ^ (n - 1)) (wallGreedy n 0) := by
  let H := 2 ^ (n - 1)
  have hH : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hEven :=
    wallGreedy_repeat_even n b a hb ha hr
  have ha0 : a = 0 := by
    by_contra han
    have hap : 0 < a := by omega
    have heven :
        ∃ p : Fin (2 * 2 ^ (n - 1)),
          wallEven H p = wallGreedy n a :=
      ⟨wallGreedy n (b - 1), hEven.trans hr⟩
    obtain ⟨t, htPos, htlt, hParentU, hParentW, hDifferent⟩ :=
      wallGreedy_two_parents n b a hap ha hfirst heven
    have hPU :
        wallEven H (wallGreedy n (b - 1)) =
          wallEven H (wallGreedy n (a - 1)) :=
      (hEven.trans hr).trans hParentU.symm
    have hWU :
        wallEven H (wallGreedy n (t - 1)) =
          wallEven H (wallGreedy n (a - 1)) :=
      hParentW.trans hParentU.symm
    rcases wallEven_fiber_exhaust H
      (wallGreedy n (a - 1)) (wallGreedy n (t - 1))
      (wallGreedy n (b - 1)) hDifferent hWU hPU with hp | hp
    · exact (hfirst (a - 1) (b - 1)
        (by omega) (by omega)) hp.symm
    · exact (hfirst (t - 1) (b - 1)
        (by omega) (by omega)) hp.symm
  subst a
  have hRepeatZero : wallGreedy n b = wallGreedy n 0 := hr
  have hbTwo : 2 ≤ b := by
    by_contra hnot
    have hbOne : b = 1 := by omega
    subst b
    have hv := congrArg Fin.val hRepeatZero
    rw [wallGreedy_zero] at hv
    have hone := wallGreedy_one n
    have hzero : ((0 : Fin (2 * 2 ^ (n - 1))) : ℕ) = 0 := Nat.zero_mod _
    omega
  have hEvenZero :
      wallEven H (wallGreedy n 0) = wallGreedy n 0 := by
    apply Fin.ext
    rw [wallEven_val]
    simp [wallGreedy_zero, wallLow, hH]
  have hLowZero :
      wallParentLow H (wallGreedy n 0) = wallGreedy n 0 := by
    apply Fin.ext
    change wallLow H (wallGreedy n 0) =
      (wallGreedy n 0).val
    simp [wallGreedy_zero, wallLow, hH]
  have hE :
      wallEven H (wallGreedy n (b - 1)) =
        wallEven H (wallGreedy n 0) :=
    (hEven.trans hRepeatZero).trans hEvenZero.symm
  rcases ((wallGreedy_doubling_preimages H
      (wallGreedy n 0)).1 (wallGreedy n (b - 1))).mp hE with hp | hp
  · have hh : wallGreedy n (b - 1) = wallGreedy n 0 :=
      hp.trans hLowZero
    exact ((hfirst 0 (b - 1) (by omega) (by omega)) hh.symm).elim
  · exact ⟨rfl, hRepeatZero, hp⟩


private theorem wallLow_eq_mod (H : ℕ) (_hH : 0 < H)
    (p : Fin (2 * H)) :
    wallLow H p = p.val % H := by
  by_cases hp : p.val < H
  · simp [wallLow, hp, Nat.mod_eq_of_lt hp]
  · have hle : H ≤ p.val := by omega
    have hsub : p.val - H < H := by
      have := p.isLt
      omega
    calc
      wallLow H p = p.val - H := by simp [wallLow, hp]
      _ = p.val % H := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub]

private theorem wallEven_val_mod (H : ℕ) (hH : 0 < H)
    (p : Fin (2 * H)) :
    (wallEven H p).val = (2 * p.val) % (2 * H) := by
  rw [wallEven_val, wallLow_eq_mod H hH p,
    Nat.mul_mod_mul_left]

private theorem wallOdd_val_mod (H : ℕ) (hH : 0 < H)
    (p : Fin (2 * H)) :
    (wallOdd H p).val = (2 * p.val + 1) % (2 * H) := by
  have hsmall : 2 * (p.val % H) + 1 < 2 * H := by
    have := Nat.mod_lt p.val hH
    omega
  have hone : 1 < 2 * H := by omega
  rw [wallOdd_val, wallLow_eq_mod H hH p,
    Nat.add_mod, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt hone, Nat.mod_eq_of_lt hsmall]

/-- The literal residue form of the greedy step. Both branches
are computed by reducing 2v and 2v+1 modulo the power-of-two
modulus, while the decision uses the visited prefix.
Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_step_mod (n j : ℕ) :
    (wallGreedy n (j + 1)).val =
      if wallOdd (2 ^ (n - 1)) (wallGreedy n j) ∈
          wallGreedyVisited n j then
        (2 * (wallGreedy n j).val) % (2 * 2 ^ (n - 1))
      else
        (2 * (wallGreedy n j).val + 1) % (2 * 2 ^ (n - 1)) := by
  have hH : 0 < 2 ^ (n - 1) :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  rw [wallGreedy_step]
  by_cases h : wallOdd (2 ^ (n - 1)) (wallGreedy n j) ∈
      wallGreedyVisited n j
  · rw [if_pos h, if_pos h]
    exact wallEven_val_mod (2 ^ (n - 1)) hH (wallGreedy n j)
  · rw [if_neg h, if_neg h]
    exact wallOdd_val_mod (2 ^ (n - 1)) hH (wallGreedy n j)

/-- Repeatedly append a zero bit to a residue by doubling
modulo twice the half-modulus. -/
private def wallEvenIter (H : ℕ) : ℕ → Fin (2 * H) → Fin (2 * H)
  | 0, p => p
  | k + 1, p => wallEvenIter H k (wallEven H p)

private theorem wallEvenIter_val (H : ℕ) (hH : 0 < H)
    (k : ℕ) (p : Fin (2 * H)) :
    (wallEvenIter H k p).val =
      (2 ^ k * p.val) % (2 * H) := by
  induction k generalizing p with
  | zero =>
      change p.val = (1 * p.val) % (2 * H)
      rw [one_mul, Nat.mod_eq_of_lt p.isLt]
  | succ k ih =>
      change (wallEvenIter H k (wallEven H p)).val =
        (2 ^ (k + 1) * p.val) % (2 * H)
      calc
        (wallEvenIter H k (wallEven H p)).val =
            (2 ^ k * (wallEven H p).val) % (2 * H) := ih _
        _ = (2 ^ k * ((2 * p.val) % (2 * H))) % (2 * H) := by
          rw [wallEven_val_mod H hH p]
        _ = (2 ^ k * (2 * p.val)) % (2 * H) := by
          simp only [Nat.mul_mod, Nat.mod_mod]
        _ = (2 ^ (k + 1) * p.val) % (2 * H) := by
          rw [pow_succ]
          congr 1
          ring

private theorem wallModulus_eq_pow (n : ℕ) (hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := by
    cases n with
    | zero => omega
    | succ k => exact ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel_right, pow_succ]
  ring

/-- Doubling n times annihilates every residue modulo 2^n.
This supplies the spanning backward-in-tree in Wall's proof. -/
private theorem wallEvenIter_zero (n : ℕ) (hn : 1 ≤ n)
    (p : Fin (2 * 2 ^ (n - 1))) :
    wallEvenIter (2 ^ (n - 1)) n p = 0 := by
  let H := 2 ^ (n - 1)
  have hH : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hmod : 2 * H = 2 ^ n :=
    wallModulus_eq_pow n hn
  have hdvd : 2 * H ∣ 2 ^ n * p.val :=
    Dvd.dvd.mul_right (⟨1, by rw [mul_one, hmod]⟩ : 2 * H ∣ 2 ^ n) p.val
  apply Fin.ext
  rw [wallEvenIter_val H hH n p]
  simp only [Nat.mod_eq_zero_of_dvd hdvd]
  rfl

private theorem wallEven_backward_iter (H : ℕ)
    (S : Finset (Fin (2 * H)))
    (hback : ∀ p : Fin (2 * H),
      wallEven H p ∈ S → p ∈ S) :
    ∀ k : ℕ, ∀ p : Fin (2 * H),
      wallEvenIter H k p ∈ S → p ∈ S := by
  intro k
  induction k with
  | zero =>
      intro p hp
      exact hp
  | succ k ih =>
      intro p hp
      exact hback p (ih (wallEven H p) hp)

/-- The repaired backward-closure proof: any first repeated
value forces the entire 2^n-state space to have appeared.
Consequently a first repetition cannot occur before index 2^n.
Wall (1949), Section 4, Theorem 9, replacement for the
invalid cancellation of doubling. -/
theorem wallGreedy_first_repeat_ge (n b : ℕ) (hn : 1 ≤ n)
    (hb : 0 < b)
    (hr : ∃ a : ℕ, a < b ∧
      wallGreedy n b = wallGreedy n a)
    (hfirst : ∀ i j : ℕ, i < j → j < b →
      wallGreedy n i ≠ wallGreedy n j) :
    2 ^ n ≤ b := by
  classical
  let H := 2 ^ (n - 1)
  let S := wallGreedyVisited n (b - 1)
  obtain ⟨a, ha, hrep⟩ := hr
  obtain ⟨_ha0, _hZero, hLast⟩ :=
    wallGreedy_first_repeat_root n b a hb ha hrep hfirst
  have hz : wallGreedy n 0 ∈ S :=
    (wallGreedyVisited_iff n (b - 1) _).mpr
      ⟨0, by omega, rfl⟩
  have hLowZero :
      wallParentLow H (wallGreedy n 0) = wallGreedy n 0 := by
    have hH : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
    apply Fin.ext
    change wallLow H (wallGreedy n 0) =
      (wallGreedy n 0).val
    simp [wallGreedy_zero, wallLow, hH]
  have hEvenZero :
      wallEven H (wallGreedy n 0) = wallGreedy n 0 := by
    have hH : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
    apply Fin.ext
    rw [wallEven_val]
    simp [wallGreedy_zero, wallLow, hH]
  have hback :
      ∀ p : Fin (2 * H), wallEven H p ∈ S → p ∈ S := by
    intro p hp
    obtain ⟨j, hj, hval⟩ :=
      (wallGreedyVisited_iff n (b - 1) _).mp hp
    by_cases hj0 : j = 0
    · subst j
      have hEvenP :
          wallEven H p = wallEven H (wallGreedy n 0) :=
        hval.symm.trans hEvenZero.symm
      rcases ((wallGreedy_doubling_preimages H
          (wallGreedy n 0)).1 p).mp hEvenP with hplo | hphi
      · rw [hplo, hLowZero]
        exact hz
      · have hpLast : p = wallGreedy n (b - 1) :=
          hphi.trans hLast.symm
        rw [hpLast]
        exact (wallGreedyVisited_iff n (b - 1) _).mpr
          ⟨b - 1, le_rfl, rfl⟩
    · have hjpos : 0 < j := by omega
      have hjb : j < b := by omega
      have heven :
          ∃ u : Fin (2 * H), wallEven H u = wallGreedy n j :=
        ⟨p, hval.symm⟩
      obtain ⟨t, htpos, htlt, hu, hw, hdiff⟩ :=
        wallGreedy_two_parents n b j hjpos hjb hfirst heven
      have hPU : wallEven H p =
          wallEven H (wallGreedy n (j - 1)) :=
        hval.symm.trans hu.symm
      have hWU :
          wallEven H (wallGreedy n (t - 1)) =
            wallEven H (wallGreedy n (j - 1)) :=
        hw.trans hu.symm
      rcases wallEven_fiber_exhaust H
          (wallGreedy n (j - 1))
          (wallGreedy n (t - 1)) p hdiff hWU hPU with hpu | hpw
      · rw [hpu]
        exact (wallGreedyVisited_iff n (b - 1) _).mpr
          ⟨j - 1, by omega, rfl⟩
      · rw [hpw]
        exact (wallGreedyVisited_iff n (b - 1) _).mpr
          ⟨t - 1, by omega, rfl⟩
  have hAll : ∀ p : Fin (2 * H), p ∈ S := by
    intro p
    apply wallEven_backward_iter H S hback n p
    change wallEvenIter (2 ^ (n - 1)) n p ∈ S
    rw [wallEvenIter_zero n hn p]
    simpa only [wallGreedy_zero] using hz
  let f : Fin b → Fin (2 * H) := fun i => wallGreedy n i.val
  have hSurj : Function.Surjective f := by
    intro p
    obtain ⟨j, hj, hval⟩ :=
      (wallGreedyVisited_iff n (b - 1) _).mp (hAll p)
    refine ⟨⟨j, by omega⟩, ?_⟩
    exact hval
  have hCard :
      2 * H ≤ b := by
    have hc := Fintype.card_le_of_surjective f hSurj
    simpa only [Fintype.card_fin] using hc
  change 2 * 2 ^ (n - 1) ≤ b at hCard
  rw [wallModulus_eq_pow n hn] at hCard
  exact hCard


private theorem wallGreedy_exists_collision (n : ℕ) :
    ∃ a b : ℕ,
      a < b ∧ b ≤ 2 * 2 ^ (n - 1) ∧
        wallGreedy n b = wallGreedy n a := by
  classical
  let M := 2 * 2 ^ (n - 1)
  let f : Fin (M + 1) → Fin M := fun i => wallGreedy n i.val
  by_contra hnone
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · apply hnone
      refine ⟨i.val, j.val, hij, ?_, heq.symm⟩
      have := j.isLt
      omega
    · apply hnone
      refine ⟨j.val, i.val, hji, ?_, heq⟩
      have := i.isLt
      omega
  have hcard := Fintype.card_le_of_injective f hinj
  have hfalse : M + 1 ≤ M := by
    simpa only [Fintype.card_fin] using hcard
  omega

/-- The first repetition is exactly at index 2^n; it is a
return to zero, and the preceding state has value 2^(n-1).
The proof applies the backward-closure lower bound to the
least collision and the finite pigeonhole upper bound.
Wall (1949), Section 4, Theorem 9 and its corollary. -/
theorem wallGreedy_first_repeat (n : ℕ) (hn : 1 ≤ n) :
    (∀ a b : ℕ, a < b → b < 2 ^ n →
      wallGreedy n a ≠ wallGreedy n b) ∧
    wallGreedy n (2 ^ n) = wallGreedy n 0 ∧
    (wallGreedy n (2 ^ n - 1)).val = 2 ^ (n - 1) := by
  classical
  obtain ⟨a, b, hab, hbBound, hrep⟩ :=
    wallGreedy_exists_collision n
  let P : ℕ → Prop := fun k =>
    ∃ j : ℕ, j < k ∧ wallGreedy n k = wallGreedy n j
  have hExist : ∃ k : ℕ, P k := ⟨b, a, hab, hrep⟩
  let first : ℕ := Nat.find hExist
  have hFirst : P first := Nat.find_spec hExist
  have hFirstLe : first ≤ b :=
    Nat.find_min' hExist ⟨a, hab, hrep⟩
  have hFirstPos : 0 < first := by
    obtain ⟨j, hj, _⟩ := hFirst
    omega
  have hDistinct : ∀ i j : ℕ, i < j → j < first →
      wallGreedy n i ≠ wallGreedy n j := by
    intro i j hij hjFirst hEq
    have hj : P j := ⟨i, hij, hEq.symm⟩
    have hle := Nat.find_min' hExist hj
    omega
  have hLower :
      2 ^ n ≤ first :=
    wallGreedy_first_repeat_ge n first hn
      hFirstPos hFirst hDistinct
  have hUpper : first ≤ 2 ^ n := by
    have hMod := wallModulus_eq_pow n hn
    omega
  have hFirstEq : first = 2 ^ n := by omega
  obtain ⟨j, hj, hrepFirst⟩ := hFirst
  obtain ⟨_, hZero, hLast⟩ :=
    wallGreedy_first_repeat_root n first j
      hFirstPos hj hrepFirst hDistinct
  let H := 2 ^ (n - 1)
  have hH : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hLastVal :
      (wallGreedy n (first - 1)).val = H := by
    rw [hLast]
    change wallLow H (wallGreedy n 0) + H = H
    simp [wallGreedy_zero, wallLow, hH]
  constructor
  · intro i j hij hj
    exact hDistinct i j hij (by omega)
  constructor
  · rw [← hFirstEq]
    exact hZero
  · rw [← hFirstEq]
    exact hLastVal

/-- Wall's Theorem 9: the first 2^n greedy states are a
permutation of all residues. The Fin.cast transport only
identifies the equal moduli 2 * 2^(n-1) and 2^n.
Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_theoremNine (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective
      (fun i : Fin (2 ^ n) =>
        Fin.cast (wallModulus_eq_pow n hn) (wallGreedy n i.val)) := by
  let f : Fin (2 ^ n) → Fin (2 ^ n) :=
    fun i => Fin.cast (wallModulus_eq_pow n hn) (wallGreedy n i.val)
  have hdistinct := (wallGreedy_first_repeat n hn).1
  have hinj : Function.Injective f := by
    intro i j heq
    have hv : wallGreedy n i.val = wallGreedy n j.val := by
      apply Fin.ext
      have hh := congrArg Fin.val heq
      simpa only [f, Fin.val_cast] using hh
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (hdistinct i.val j.val hij j.isLt hv).elim
    · exact (hdistinct j.val i.val hji i.isLt hv.symm).elim
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, rfl⟩

/-- Wall's last-state corollary, with the half-modulus as the
canonical natural-number representative.
Wall (1949), Section 4, corollary after Theorem 9. -/
theorem wallGreedy_last (n : ℕ) (hn : 1 ≤ n) :
    (wallGreedy n (2 ^ n - 1)).val = 2 ^ (n - 1) :=
  (wallGreedy_first_repeat n hn).2.2

/-- The harmless extension to the first repeated step returns
exactly to zero. Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_return (n : ℕ) (hn : 1 ≤ n) :
    wallGreedy n (2 ^ n) = 0 := by
  have h := (wallGreedy_first_repeat n hn).2.1
  simpa only [wallGreedy_zero] using h

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallGreedy_step
#print axioms Agafonov.Wall1949.wallGreedy_step_mod
#print axioms Agafonov.Wall1949.wallGreedy_doubling_preimages
#print axioms Agafonov.Wall1949.wallGreedy_two_parents
#print axioms Agafonov.Wall1949.wallGreedy_first_repeat_root
#print axioms Agafonov.Wall1949.wallGreedy_first_repeat_ge
#print axioms Agafonov.Wall1949.wallGreedy_first_repeat
#print axioms Agafonov.Wall1949.wallGreedy_theoremNine
#print axioms Agafonov.Wall1949.wallGreedy_last
#print axioms Agafonov.Wall1949.wallGreedy_return
