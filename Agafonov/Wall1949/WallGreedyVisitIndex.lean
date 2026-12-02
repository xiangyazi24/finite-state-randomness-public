import Agafonov.Wall1949.WallGreedyOrder

/-!
# Visit indices of states in Wall's greedy cycle

This file determines the first visit to an odd state from its two binary
predecessors, and the corresponding visit to a nonzero even state. The
arguments use the permutation theorem and the return-to-zero corollary in
Wall (1949), Section 4, Theorem 9; these visit-order facts are used in the
lexicographic extremality argument of Section 5.
-/

namespace Agafonov.Wall1949

private theorem wallGreedyVisitIndex_modulus (n : ℕ) (hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ]
      ring

/-- The first period has no repeated state values: equal values at indices
strictly below 2^n have equal indices. This is the injectivity part of
Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_index_eq_of_val_eq (n : ℕ) (hn : 1 ≤ n)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hval : (wallGreedy n i).val = (wallGreedy n j).val) :
    i = j := by
  have hmod := wallGreedyVisitIndex_modulus n hn
  have hinj : Function.Injective
      (fun k : Fin (2 ^ n) =>
        Fin.cast hmod (wallGreedy n k.val)) :=
    (wallGreedy_theoremNine n hn).1
  have hcast :
      Fin.cast hmod (wallGreedy n i) =
        Fin.cast hmod (wallGreedy n j) := by
    apply Fin.ext
    simpa only [Fin.val_cast] using hval
  have hindex := @hinj ⟨i, hi⟩ ⟨j, hj⟩ hcast
  exact congrArg Fin.val hindex

private theorem wallGreedy_zero_visit (n : ℕ) :
    wallGreedy n 0 = 0 := rfl

private theorem wallOdd_val_if (H : ℕ) (p : Fin (2 * H)) :
    (wallOdd H p).val =
      2 * (if p.val < H then p.val else p.val - H) + 1 := rfl

private theorem wallEven_val_if (H : ℕ) (p : Fin (2 * H)) :
    (wallEven H p).val =
      2 * (if p.val < H then p.val else p.val - H) := rfl

private theorem wallOdd_val_mod_local (H : ℕ) (p : Fin (2 * H)) :
    (wallOdd H p).val = (2 * p.val + 1) % (2 * H) := by
  rw [wallOdd_val_if]
  by_cases hp : p.val < H
  · have hlt : 2 * p.val + 1 < 2 * H := by omega
    rw [if_pos hp, Nat.mod_eq_of_lt hlt]
  · have hge : H ≤ p.val := by omega
    have hlt : 2 * (p.val - H) + 1 < 2 * H := by omega
    have hdecomp :
        2 * p.val + 1 = 2 * H + (2 * (p.val - H) + 1) := by omega
    rw [if_neg hp, hdecomp, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hlt]

private theorem wallEven_val_mod_local (H : ℕ) (p : Fin (2 * H)) :
    (wallEven H p).val = (2 * p.val) % (2 * H) := by
  rw [wallEven_val_if]
  by_cases hp : p.val < H
  · have hlt : 2 * p.val < 2 * H := by omega
    rw [if_pos hp, Nat.mod_eq_of_lt hlt]
  · have hge : H ≤ p.val := by omega
    have hlt : 2 * (p.val - H) < 2 * H := by omega
    have hdecomp : 2 * p.val = 2 * H + 2 * (p.val - H) := by omega
    rw [if_neg hp, hdecomp, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hlt]

private theorem wallGreedy_odd_parent_value (n : ℕ) (hn : 1 ≤ n)
    (s : ℕ) (hs : s < 2 ^ n) (hodd : s % 2 = 1)
    (p : Fin (2 * 2 ^ (n - 1)))
    (hp : p.val = s / 2 ∨ p.val = s / 2 + 2 ^ (n - 1)) :
    (wallOdd (2 ^ (n - 1)) p).val = s := by
  have hmod := wallGreedyVisitIndex_modulus n hn
  have hsH : s < 2 * 2 ^ (n - 1) := by rw [hmod]; exact hs
  rw [wallOdd_val_mod_local]
  rcases hp with hp | hp
  · rw [hp]
    have hcalc : 2 * (s / 2) + 1 = s := by omega
    rw [hcalc, Nat.mod_eq_of_lt hsH]
  · rw [hp]
    have hcalc :
        2 * (s / 2 + 2 ^ (n - 1)) + 1 =
          2 * 2 ^ (n - 1) + s := by omega
    rw [hcalc, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hsH]

private theorem wallGreedy_even_parent_value (n : ℕ) (hn : 1 ≤ n)
    (s : ℕ) (hs : s < 2 ^ n) (heven : s % 2 = 0)
    (p : Fin (2 * 2 ^ (n - 1)))
    (hp : p.val = s / 2 ∨ p.val = s / 2 + 2 ^ (n - 1)) :
    (wallEven (2 ^ (n - 1)) p).val = s := by
  have hmod := wallGreedyVisitIndex_modulus n hn
  have hsH : s < 2 * 2 ^ (n - 1) := by rw [hmod]; exact hs
  rw [wallEven_val_mod_local]
  rcases hp with hp | hp
  · rw [hp]
    have hcalc : 2 * (s / 2) = s := by omega
    rw [hcalc, Nat.mod_eq_of_lt hsH]
  · rw [hp]
    have hcalc :
        2 * (s / 2 + 2 ^ (n - 1)) =
          2 * 2 ^ (n - 1) + s := by omega
    rw [hcalc, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hsH]

/-- For an odd state, the first of its two binary predecessors is immediately
followed by that state. Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_odd_visit_index (n : ℕ) (hn : 1 ≤ n)
    (s : ℕ) (hs : s < 2 ^ n) (hodd : s % 2 = 1)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvi : (wallGreedy n i).val = s / 2)
    (hvj : (wallGreedy n j).val = s / 2 + 2 ^ (n - 1)) :
    min i j + 1 < 2 ^ n ∧
      (wallGreedy n (min i j + 1)).val = s := by
  let H := 2 ^ (n - 1)
  obtain ⟨t, ht⟩ := (wallGreedy_theoremNine n hn).2 ⟨s, hs⟩
  have htval : (wallGreedy n t.val).val = s := by
    have h := congrArg Fin.val ht
    simpa only [Fin.val_cast] using h
  have htlt : t.val < 2 ^ n := t.isLt
  have hspos : 0 < s := by omega
  have hzero : (wallGreedy n 0).val = 0 := by
    rw [wallGreedy_zero_visit]
    rfl
  have htpos : 0 < t.val := by
    by_contra hnot
    have ht0 : t.val = 0 := by omega
    rw [ht0, hzero] at htval
    omega
  have hpredIndex : t.val - 1 = i ∨ t.val - 1 = j := by
    rcases wallGreedy_predecessor_value n t.val htpos with hpred | hpred
    · left
      apply wallGreedy_index_eq_of_val_eq n hn (t.val - 1) i
        (by omega) hi
      calc
        (wallGreedy n (t.val - 1)).val = s / 2 := by
          rw [hpred, htval]
        _ = (wallGreedy n i).val := hvi.symm
    · right
      apply wallGreedy_index_eq_of_val_eq n hn (t.val - 1) j
        (by omega) hj
      calc
        (wallGreedy n (t.val - 1)).val =
            s / 2 + 2 ^ (n - 1) := by
          rw [hpred, htval]
        _ = (wallGreedy n j).val := hvj.symm
  have hparent_le : min i j ≤ t.val - 1 := by
    rcases hpredIndex with h | h
    · rw [h]
      exact Nat.min_le_left i j
    · rw [h]
      exact Nat.min_le_right i j
  have hminlt : min i j < 2 ^ n :=
    lt_of_le_of_lt (Nat.min_le_left i j) hi
  have hcur :
      (wallGreedy n (min i j)).val = s / 2 ∨
        (wallGreedy n (min i j)).val = s / 2 + 2 ^ (n - 1) := by
    by_cases hij : i ≤ j
    · rw [Nat.min_eq_left hij]
      exact Or.inl hvi
    · rw [Nat.min_eq_right (le_of_not_ge hij)]
      exact Or.inr hvj
  have hOddCandidate :=
    wallGreedy_odd_parent_value n hn s hs hodd
      (wallGreedy n (min i j)) hcur
  have hnot :
      wallOdd H (wallGreedy n (min i j)) ∉
        wallGreedyVisited n (min i j) := by
    intro hmem
    obtain ⟨k, hk, hEq⟩ :=
      (wallGreedyVisited_mem_iff n (min i j)
        (wallOdd H (wallGreedy n (min i j)))).mp hmem
    have hkv : (wallGreedy n k).val = s := by
      rw [hEq]
      exact hOddCandidate
    have hki := wallGreedy_index_eq_of_val_eq n hn k t.val
      (lt_of_le_of_lt hk hminlt) htlt (hkv.trans htval.symm)
    omega
  have hstep := wallGreedy_step n (min i j)
  rw [if_neg hnot] at hstep
  have hnext : (wallGreedy n (min i j + 1)).val = s := by
    have h := congrArg Fin.val hstep
    rw [hOddCandidate] at h
    exact h
  have hbound : min i j + 1 < 2 ^ n :=
    lt_of_le_of_lt (by omega : min i j + 1 ≤ t.val) htlt
  exact ⟨hbound, hnext⟩

/-- For a nonzero even state, the later of its two binary predecessors is
immediately followed by that state. The odd sibling has already been visited,
so the greedy rule takes the even branch. Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_even_visit_index (n : ℕ) (hn : 1 ≤ n)
    (s : ℕ) (hs : s < 2 ^ n) (hs0 : s ≠ 0) (heven : s % 2 = 0)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvi : (wallGreedy n i).val = s / 2)
    (hvj : (wallGreedy n j).val = s / 2 + 2 ^ (n - 1)) :
    max i j + 1 < 2 ^ n ∧
      (wallGreedy n (max i j + 1)).val = s := by
  let H := 2 ^ (n - 1)
  have hpowEven : (2 ^ n) % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    simp
  have hsPlus : s + 1 < 2 ^ n := by
    by_contra hnot
    have heq : s + 1 = 2 ^ n := by omega
    omega
  have hoddPlus : (s + 1) % 2 = 1 := by omega
  have hhalf : (s + 1) / 2 = s / 2 := by omega
  have hvi' : (wallGreedy n i).val = (s + 1) / 2 := by
    rw [hhalf]
    exact hvi
  have hvj' : (wallGreedy n j).val =
      (s + 1) / 2 + 2 ^ (n - 1) := by
    rw [hhalf]
    exact hvj
  have hoddResult := wallGreedy_odd_visit_index n hn (s + 1)
    hsPlus hoddPlus i j hi hj hvi' hvj'
  have hneq : i ≠ j := by
    intro hij
    subst j
    have hHpos : 0 < H :=
      pow_pos (by decide : 0 < (2 : ℕ)) _
    rw [hvi] at hvj
    omega
  have hminmax : min i j + 1 ≤ max i j := by
    rcases lt_or_gt_of_ne hneq with hij | hji
    · rw [Nat.min_eq_left hij.le, Nat.max_eq_right hij.le]
      omega
    · rw [Nat.min_eq_right hji.le, Nat.max_eq_left hji.le]
      omega
  have hcur :
      (wallGreedy n (max i j)).val = (s + 1) / 2 ∨
        (wallGreedy n (max i j)).val = (s + 1) / 2 + 2 ^ (n - 1) := by
    by_cases hij : i ≤ j
    · rw [Nat.max_eq_right hij]
      exact Or.inr hvj'
    · rw [Nat.max_eq_left (le_of_not_ge hij)]
      exact Or.inl hvi'
  have hOddCandidate :=
    wallGreedy_odd_parent_value n hn (s + 1) hsPlus hoddPlus
      (wallGreedy n (max i j)) hcur
  have hvisit :
      wallOdd H (wallGreedy n (max i j)) ∈
        wallGreedyVisited n (max i j) := by
    apply (wallGreedyVisited_mem_iff n (max i j)
      (wallOdd H (wallGreedy n (max i j)))).mpr
    refine ⟨min i j + 1, hminmax, ?_⟩
    apply Fin.ext
    rw [hOddCandidate]
    exact hoddResult.2
  have hEvenCandidate :=
    wallGreedy_even_parent_value n hn s hs heven
      (wallGreedy n (max i j)) (by rw [← hhalf]; exact hcur)
  have hstep := wallGreedy_step n (max i j)
  rw [if_pos hvisit] at hstep
  have hnext : (wallGreedy n (max i j + 1)).val = s := by
    have h := congrArg Fin.val hstep
    rw [hEvenCandidate] at h
    exact h
  have hmaxlt : max i j < 2 ^ n := by
    by_cases hij : i ≤ j
    · rw [Nat.max_eq_right hij]
      exact hj
    · rw [Nat.max_eq_left (le_of_not_ge hij)]
      exact hi
  have hstrict : max i j + 1 < 2 ^ n := by
    by_contra hnot
    have heq : max i j + 1 = 2 ^ n := by omega
    have hzero : (wallGreedy n (max i j + 1)).val = 0 := by
      rw [heq, wallGreedy_return n hn]
      rfl
    exact hs0 (hnext.symm.trans hzero)
  exact ⟨hstrict, hnext⟩

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallGreedy_index_eq_of_val_eq
#print axioms Agafonov.Wall1949.wallGreedy_odd_visit_index
#print axioms Agafonov.Wall1949.wallGreedy_even_visit_index

