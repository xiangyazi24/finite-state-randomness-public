import Agafonov.Wall1949.WallGreedyExtremal
import Mathlib.Tactic.Ring

/-!
# Predecessors in Wall's prefer-one greedy cycle

Wall (1949), Section 4, Theorem 9. Every state of the greedy walk at a
positive index is entered from one of its two binary shift predecessors,
`s / 2` or `s / 2 + 2^(n-1)`. This is the first step toward the order of
visits used in the lexicographic extremality of the greedy cycle
(Section 5, line 76).
-/

namespace Agafonov.Wall1949

private theorem wallGreedyOrder_modulus (n : ℕ) (hn : 1 ≤ n) :
    2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
      change 2 * 2 ^ k = 2 ^ (k + 1)
      rw [pow_succ]
      ring

/-- Every positive-indexed state has one of its two binary shift
predecessors immediately before it. This statement does not need the
index to be below the first period. Wall (1949), Section 4, Theorem 9. -/
theorem wallGreedy_predecessor_value (n j : ℕ) (hj : 0 < j) :
    (wallGreedy n (j - 1)).val =
        (wallGreedy n j).val / 2 ∨
      (wallGreedy n (j - 1)).val =
        (wallGreedy n j).val / 2 + 2 ^ (n - 1) := by
  have hsucc : j - 1 + 1 = j := by omega
  have hstep := wallGreedy_step_mod n (j - 1)
  rw [hsucc] at hstep
  by_cases hmem :
      wallOdd (2 ^ (n - 1)) (wallGreedy n (j - 1)) ∈
        wallGreedyVisited n (j - 1)
  · rw [if_pos hmem] at hstep
    have hlow :
        (wallGreedy n j).val / 2 =
          (wallGreedy n (j - 1)).val % (2 ^ (n - 1)) := by
      calc
        (wallGreedy n j).val / 2 =
            ((2 * (wallGreedy n (j - 1)).val) %
              (2 * 2 ^ (n - 1))) / 2 := by rw [hstep]
        _ = (2 * (wallGreedy n (j - 1)).val / 2) %
              (2 ^ (n - 1)) :=
          Nat.mod_mul_right_div_self _ 2 _
        _ = _ := by simp
    by_cases hp : (wallGreedy n (j - 1)).val < 2 ^ (n - 1)
    · left
      rw [Nat.mod_eq_of_lt hp] at hlow
      omega
    · right
      have hp' : 2 ^ (n - 1) ≤ (wallGreedy n (j - 1)).val := by omega
      have hsub :
          (wallGreedy n (j - 1)).val - 2 ^ (n - 1) <
            2 ^ (n - 1) := by
        have hbound := (wallGreedy n (j - 1)).isLt
        omega
      have hrem :
          (wallGreedy n (j - 1)).val % (2 ^ (n - 1)) =
            (wallGreedy n (j - 1)).val - 2 ^ (n - 1) := by
        rw [Nat.mod_eq_sub_mod hp', Nat.mod_eq_of_lt hsub]
      rw [hrem] at hlow
      omega
  · rw [if_neg hmem] at hstep
    have hlow :
        (wallGreedy n j).val / 2 =
          (wallGreedy n (j - 1)).val % (2 ^ (n - 1)) := by
      calc
        (wallGreedy n j).val / 2 =
            ((2 * (wallGreedy n (j - 1)).val + 1) %
              (2 * 2 ^ (n - 1))) / 2 := by rw [hstep]
        _ = ((2 * (wallGreedy n (j - 1)).val + 1) / 2) %
              (2 ^ (n - 1)) :=
          Nat.mod_mul_right_div_self _ 2 _
        _ = _ := by congr 1; omega
    by_cases hp : (wallGreedy n (j - 1)).val < 2 ^ (n - 1)
    · left
      rw [Nat.mod_eq_of_lt hp] at hlow
      omega
    · right
      have hp' : 2 ^ (n - 1) ≤ (wallGreedy n (j - 1)).val := by omega
      have hsub :
          (wallGreedy n (j - 1)).val - 2 ^ (n - 1) <
            2 ^ (n - 1) := by
        have hbound := (wallGreedy n (j - 1)).isLt
        omega
      have hrem :
          (wallGreedy n (j - 1)).val % (2 ^ (n - 1)) =
            (wallGreedy n (j - 1)).val - 2 ^ (n - 1) := by
        rw [Nat.mod_eq_sub_mod hp', Nat.mod_eq_of_lt hsub]
      rw [hrem] at hlow
      omega

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallGreedy_predecessor_value

