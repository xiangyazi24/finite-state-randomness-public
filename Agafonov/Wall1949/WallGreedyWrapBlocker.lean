import Agafonov.Wall1949.WallGreedyPrefixOrder
import Mathlib.Tactic.Ring

/-!
# The wrap-blocking states of Wall's greedy de Bruijn cycle

The first 2 ^ n greedy states form a permutation. The special states
w k = 2 ^ (n - 1) + 2 ^ (k - 1) - 1 are visited in reverse order of k,
and the nonzero even state u t = 2 ^ (t + 1) - 2 immediately follows
w (t + 1). Wall, *Normal numbers* (1949), Sections 4–5; this is the
non-strict wrap-blocker comparison used in the lexicographic argument.
-/

namespace Agafonov.Wall1949

private theorem wallGreedy_wrap_nat_lt_pow (n : ℕ) :
    n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
      have hp : 0 < 2 ^ m :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      rw [pow_succ]
      omega

private theorem wallGreedy_wrap_state_lt
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 ^ (n - 1) + 2 ^ (k - 1) - 1 < 2 ^ n := by
  have hpow :
      2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hle : 2 ^ (k - 1) ≤ 2 ^ (n - 1) :=
    pow_le_pow_right₀
      (by decide : (1 : ℕ) ≤ 2) (by omega)
  have hH : 0 < 2 ^ (n - 1) :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  have hkpos : 0 < 2 ^ (k - 1) :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  omega

/-- A state w k cannot occur before the first n initial greedy states.
The initial states are 2 ^ j - 1 at indices j ≤ n.
Wall (1949), Sections 4–5, wrap-blocker order. -/
theorem wallGreedy_w_index_ge
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (j : ℕ)
    (hvj : (wallGreedy n j).val =
      2 ^ (n - 1) + 2 ^ (k - 1) - 1) :
    n ≤ j := by
  by_contra hnot
  have hjn : j < n := by omega
  have hinit :
      (wallGreedy n j).val = 2 ^ j - 1 :=
    wallGreedy_initial_values n n le_rfl j (by omega)
  have hpower : 2 ^ j ≤ 2 ^ (n - 1) :=
    pow_le_pow_right₀
      (by decide : (1 : ℕ) ≤ 2) (by omega)
  have hkpower : 2 ^ (k - 1) ≤ 2 ^ (n - 1) :=
    pow_le_pow_right₀
      (by decide : (1 : ℕ) ≤ 2) (by omega)
  have hpj : 0 < 2 ^ j :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  have hpk : 0 < 2 ^ (k - 1) :=
    pow_pos (by decide : 0 < (2 : ℕ)) _
  rw [hinit] at hvj
  omega

private theorem wallGreedy_wrap_even_arithmetic
    (n t : ℕ) (ht : 1 ≤ t) (htn : t < n) :
    0 < 2 ^ (t + 1) - 2 ∧
    2 ^ (t + 1) - 2 < 2 ^ n ∧
    (2 ^ (t + 1) - 2) % 2 = 0 ∧
    (2 ^ (t + 1) - 2) / 2 = 2 ^ t - 1 := by
  have hsmall : 2 ≤ 2 ^ t := by
    simpa only [pow_one] using
      (pow_le_pow_right₀
        (by decide : (1 : ℕ) ≤ 2) ht)
  have hsucc : 2 ^ (t + 1) = 2 * 2 ^ t := by
    rw [pow_succ]
    omega
  have hbound : 2 ^ (t + 1) ≤ 2 ^ n :=
    pow_le_pow_right₀
      (by decide : (1 : ℕ) ≤ 2) (by omega)
  omega

/-- The nonzero even state u t is the immediate successor of
w (t + 1), because the latter predecessor is visited after
the initial predecessor 2 ^ t - 1.
Wall (1949), Section 5, wrap-blocker lemma. -/
theorem wallGreedy_u_successor
    (n : ℕ) (hn : 1 ≤ n) (t : ℕ)
    (ht : 1 ≤ t) (htn : t < n)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvj : (wallGreedy n j).val =
      2 ^ (n - 1) + 2 ^ t - 1)
    (hvi : (wallGreedy n i).val = 2 ^ (t + 1) - 2) :
    i = j + 1 := by
  have harith := wallGreedy_wrap_even_arithmetic n t ht htn
  have hinit :
      (wallGreedy n t).val = 2 ^ t - 1 :=
    wallGreedy_initial_values n n le_rfl t (by omega)
  have htindex : t < 2 ^ n :=
    lt_trans htn (wallGreedy_wrap_nat_lt_pow n)
  have htplus : t + 1 - 1 = t := by omega
  have hvisitValue :
      (wallGreedy n j).val =
        2 ^ (n - 1) + 2 ^ ((t + 1) - 1) - 1 := by
    rw [htplus]
    exact hvj
  have hjge : n ≤ j :=
    wallGreedy_w_index_ge n hn (t + 1) (by omega) (by omega)
      j hvisitValue
  have htj : t ≤ j := by omega
  have hlow :
      (wallGreedy n t).val = (2 ^ (t + 1) - 2) / 2 := by
    rw [harith.2.2.2]
    exact hinit
  have hhigh :
      (wallGreedy n j).val =
        (2 ^ (t + 1) - 2) / 2 + 2 ^ (n - 1) := by
    rw [harith.2.2.2]
    omega
  have heven :=
    wallGreedy_even_visit_index n hn
      (2 ^ (t + 1) - 2) harith.2.1
      (Nat.ne_of_gt harith.1) harith.2.2.1
      t j htindex hj hlow hhigh
  have hindex :=
    wallGreedy_index_eq_of_val_eq n hn i (max t j + 1)
      hi heven.1 (hvi.trans heven.2.symm)
  simpa only [Nat.max_eq_right htj] using hindex

private theorem wallGreedy_wrap_w_index_le
    (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ l : ℕ, k ≤ l → l ≤ n →
      ∀ i j : ℕ, i < 2 ^ n → j < 2 ^ n →
        (wallGreedy n i).val =
          2 ^ (n - 1) + 2 ^ (l - 1) - 1 →
        (wallGreedy n j).val =
          2 ^ (n - 1) + 2 ^ (k - 1) - 1 →
        i ≤ j := by
  intro l
  induction l with
  | zero =>
      intro hkl
      omega
  | succ l ih =>
      intro hkl hln i j hi hj hvi hvj
      by_cases hEq : k = l + 1
      · have hklEq : k - 1 = l := by omega
        have hleq : (l + 1) - 1 = l := by omega
        rw [hleq] at hvi
        rw [hklEq] at hvj
        exact (wallGreedy_index_eq_of_val_eq n hn i j
          hi hj (hvi.trans hvj.symm)).le
      · have hkl' : k ≤ l := by omega
        have hl : 1 ≤ l := by omega
        have hln' : l < n := by omega
        have hbound :
            2 ^ (n - 1) + 2 ^ (l - 1) - 1 < 2 ^ n :=
          wallGreedy_wrap_state_lt n hn l hl (by omega)
        let p : Fin (2 ^ n) :=
          wallGreedyIndexForState n hn
            ⟨2 ^ (n - 1) + 2 ^ (l - 1) - 1, hbound⟩
        have hp :
            (wallGreedy n p.val).val =
              2 ^ (n - 1) + 2 ^ (l - 1) - 1 :=
          wallGreedyIndexForState_spec_val n hn
            ⟨2 ^ (n - 1) + 2 ^ (l - 1) - 1, hbound⟩
        have hleq : (l + 1) - 1 = l := by omega
        rw [hleq] at hvi
        have hbefore :=
          wallGreedy_w_order n hn l hl hln'
            i p.val hi p.isLt hvi hp
        have hchain :=
          ih hkl' (by omega) p.val j p.isLt hj hp hvj
        omega

/-- Every blocker u t is visited after the all-ones root index n
and at or before the state w k. Equality is possible, notably when
n = 2 and k = t = 1.
Wall (1949), Section 5, wrap-blocker lemma (corrected). -/
theorem wallGreedy_wrap_blocker
    (n : ℕ) (hn : 1 ≤ n)
    (k t : ℕ) (hk : 1 ≤ k)
    (hkt : k ≤ t) (htn : t < n)
    (i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (hvi : (wallGreedy n i).val = 2 ^ (t + 1) - 2)
    (hvj : (wallGreedy n j).val =
      2 ^ (n - 1) + 2 ^ (k - 1) - 1) :
    n < i ∧ i ≤ j := by
  have ht : 1 ≤ t := le_trans hk hkt
  have hhighBound :
      2 ^ (n - 1) + 2 ^ t - 1 < 2 ^ n := by
    have h := wallGreedy_wrap_state_lt n hn (t + 1)
      (by omega) (by omega)
    have htplus : (t + 1) - 1 = t := by omega
    simpa only [htplus] using h
  let p : Fin (2 ^ n) :=
    wallGreedyIndexForState n hn
      ⟨2 ^ (n - 1) + 2 ^ t - 1, hhighBound⟩
  have hp :
      (wallGreedy n p.val).val =
        2 ^ (n - 1) + 2 ^ t - 1 :=
    wallGreedyIndexForState_spec_val n hn
      ⟨2 ^ (n - 1) + 2 ^ t - 1, hhighBound⟩
  have hsuccess :
      i = p.val + 1 :=
    wallGreedy_u_successor n hn t ht htn
      i p.val hi p.isLt hp hvi
  have hpge : n ≤ p.val := by
    have htplus : (t + 1) - 1 = t := by omega
    apply wallGreedy_w_index_ge n hn (t + 1)
      (by omega) (by omega) p.val
    simpa only [htplus] using hp
  have hlowBound :
      2 ^ (n - 1) + 2 ^ (t - 1) - 1 < 2 ^ n :=
    wallGreedy_wrap_state_lt n hn t ht htn.le
  let r : Fin (2 ^ n) :=
    wallGreedyIndexForState n hn
      ⟨2 ^ (n - 1) + 2 ^ (t - 1) - 1, hlowBound⟩
  have hr :
      (wallGreedy n r.val).val =
        2 ^ (n - 1) + 2 ^ (t - 1) - 1 :=
    wallGreedyIndexForState_spec_val n hn
      ⟨2 ^ (n - 1) + 2 ^ (t - 1) - 1, hlowBound⟩
  have hbefore :
      p.val < r.val :=
    wallGreedy_w_order n hn t ht htn
      p.val r.val p.isLt r.isLt hp hr
  have hchain :
      r.val ≤ j :=
    wallGreedy_wrap_w_index_le n hn k hk t hkt htn.le
      r.val j r.isLt hj hr hvj
  constructor
  · omega
  · omega

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallGreedy_w_index_ge
#print axioms Agafonov.Wall1949.wallGreedy_u_successor
#print axioms Agafonov.Wall1949.wallGreedy_wrap_blocker

