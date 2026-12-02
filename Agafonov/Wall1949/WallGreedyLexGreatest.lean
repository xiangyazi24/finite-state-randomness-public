import Agafonov.Wall1949.WallGreedyFirstDifference
import Agafonov.Wall1949.WallGreedyWrapBlocker
import Agafonov.Wall1949.WallCyclicForcedPath
import Mathlib.Tactic.NormNum

/-!
# Lexicographic extremality of Wall's greedy de Bruijn cycle

This module assembles the first-difference, wrap-blocker, and forced-path
lemmas for Wall's assertion that the rotated prefer-one cycle is the
lexicographically greatest rooted binary de Bruijn cycle. Complementation
then gives the lexicographically least rooted cycle. The arguments formalize
Wall, Normal numbers (1949), Part Three, Section 5, p. 31.
-/

namespace Agafonov.Wall1949

private theorem wallGreedyLexGreatest_nat_lt_pow (n : ℕ) :
    n < 2 ^ n := by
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

/-- Agreement of two rooted words before a position j forces equality
of every length-n window whose final coordinate is still before that
position. This is the common-prefix window principle in Wall's
first-difference argument, Part Three, Section 5. -/
theorem wallGreedy_prefix_window_agreement
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (j p : Fin (2 ^ n))
    (hp : p.val + n ≤ j.val)
    (hprefix : ∀ i : Fin (2 ^ n), i < j →
      D i = wallGreedyRotated n hn i) :
    wallCyclicWindow n D p =
      wallCyclicWindow n (wallGreedyRotated n hn) p := by
  funext t
  have hpos : p.val + t.val < j.val := by
    have ht := t.isLt
    omega
  have hlt : p.val + t.val < 2 ^ n :=
    lt_trans hpos j.isLt
  have hfin :
      (⟨(p.val + t.val) % (2 ^ n),
        Nat.mod_lt _ (pow_pos (by decide : 0 < (2 : ℕ)) _)⟩ :
          Fin (2 ^ n)) =
        ⟨p.val + t.val, hlt⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hlt)
  have hDval :
      wallPeriodicCycle n D (p.val + t.val) =
        D ⟨p.val + t.val, hlt⟩ := by
    unfold wallPeriodicCycle
    exact congrArg D hfin
  have hGval :
      wallPeriodicCycle n (wallGreedyRotated n hn)
          (p.val + t.val) =
        wallGreedyRotated n hn ⟨p.val + t.val, hlt⟩ := by
    unfold wallPeriodicCycle
    exact congrArg (wallGreedyRotated n hn) hfin
  change
    wallPeriodicCycle n D (p.val + t.val) =
      wallPeriodicCycle n (wallGreedyRotated n hn)
        (p.val + t.val)
  calc
    wallPeriodicCycle n D (p.val + t.val) =
        D ⟨p.val + t.val, hlt⟩ := hDval
    _ = wallGreedyRotated n hn ⟨p.val + t.val, hlt⟩ :=
      hprefix ⟨p.val + t.val, hlt⟩ hpos
    _ = wallPeriodicCycle n (wallGreedyRotated n hn)
          (p.val + t.val) := hGval.symm

/-- Every special even blocker 2^(t+1)-2 has a window occurrence
strictly before the wrap start j-n+1, provided the greedy state at
time j is 2^(n-1)+2^(k-1)-1 and k ≤ t < n. The occurrence is
obtained from the greedy permutation and moved into the common prefix
using Wall's wrap-blocker order lemma. Wall (1949), Part Three,
Section 5. -/
theorem wallGreedy_first_difference_blocker_existence
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (j : Fin (2 ^ n))
    (hprefix : ∀ i : Fin (2 ^ n), i < j →
      D i = wallGreedyRotated n hn i)
    (k : ℕ) (hk : 1 ≤ k)
    (hstate : (wallGreedy n j.val).val =
      2 ^ (n - 1) + 2 ^ (k - 1) - 1)
    (t : ℕ) (hkt : k ≤ t) (htn : t < n) :
    ∃ r : ℕ, ∃ hr : r < j.val - n + 1,
      wallWordIndex 2 n
        (wallCyclicWindow n D ⟨r, by omega⟩) =
          2 ^ (t + 1) - 2 := by
  let M : ℕ := 2 ^ n
  have hpow : 2 ^ (t + 1) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega)
  have htwo : 2 ≤ 2 ^ (t + 1) :=
    Nat.le_self_pow (by omega) 2
  have hbound : 2 ^ (t + 1) - 2 < M := by
    dsimp [M]
    omega
  let u : Fin M := ⟨2 ^ (t + 1) - 2, hbound⟩
  let i : Fin M := wallGreedyIndexForState n hn u
  have hvi : (wallGreedy n i.val).val = 2 ^ (t + 1) - 2 := by
    simpa [i, u] using wallGreedyIndexForState_spec_val n hn u
  have hwrap :=
    wallGreedy_wrap_blocker n hn k t hk hkt htn
      i.val j.val i.isLt j.isLt hvi hstate
  have hiLower : n < i.val := hwrap.1
  have hiUpper : i.val ≤ j.val := hwrap.2
  let r : ℕ := i.val - n
  have hrlt : r < j.val - n + 1 := by
    dsimp [r]
    omega
  let p : Fin M := ⟨r, by dsimp [r, M]; omega⟩
  have hp : p.val + n ≤ j.val := by
    dsimp [p, r]
    omega
  have hwindow :=
    wallGreedy_prefix_window_agreement n hn D j p hp hprefix
  have hsum : n + p.val = i.val := by
    dsimp [p, r]
    omega
  have hstart : (n + p.val) % M = i.val := by
    rw [hsum]
    exact Nat.mod_eq_of_lt i.isLt
  have hGindex :=
    wallGreedyRotated_window_value n hn p
  rw [hstart] at hGindex
  have hDindex :
      wallWordIndex 2 n (wallCyclicWindow n D p) =
        2 ^ (t + 1) - 2 := by
    calc
      wallWordIndex 2 n (wallCyclicWindow n D p) =
          wallWordIndex 2 n
            (wallCyclicWindow n (wallGreedyRotated n hn) p) :=
        congrArg (wallWordIndex 2 n) hwindow
      _ = (wallGreedy n i.val).val := hGindex
      _ = 2 ^ (t + 1) - 2 := hvi
  exact ⟨r, hrlt, by simpa [p] using hDindex⟩

private theorem wallGreedyLexGreatest_complement_involutive
    (b : Fin 2) :
    1 - (1 - b) = b := by
  apply Fin.ext
  have hb : (1 - b).val = 1 - b.val :=
    Fin.sub_val_of_le (by omega)
  have hbb : (1 - (1 - b)).val = 1 - (1 - b).val :=
    Fin.sub_val_of_le (by omega)
  rw [hbb, hb]
  omega

/-- Wall's rotated prefer-one cycle is lexicographically greatest
among all rooted cyclic binary de Bruijn words. This is the assembly
of the first-difference wrap reduction and the forced-path argument
in Wall, Normal numbers (1949), Part Three, Section 5. -/
theorem wallGreedy_lexGreatest
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D) :
    wallLexLE (2 ^ n) D (wallGreedyRotated n hn) := by
  classical
  let M : ℕ := 2 ^ n
  let G : Fin M → Fin 2 := wallGreedyRotated n hn
  by_cases hDG : D = G
  · exact Or.inl hDG
  · let S : Finset (Fin M) :=
      Finset.univ.filter (fun i => D i ≠ G i)
    have hS : S.Nonempty := by
      by_contra hEmpty
      have hEq : D = G := by
        funext i
        by_contra hne
        exact hEmpty ⟨i, by simp [S, hne]⟩
      exact hDG hEq
    obtain ⟨j, hjS, hmin⟩ :=
      Finset.exists_min_image S (fun i : Fin M => i) hS
    have hfirst : D j ≠ G j :=
      (Finset.mem_filter.mp hjS).2
    have hprefix : ∀ i : Fin M, i < j → D i = G i := by
      intro i hij
      by_contra hne
      have hiS : i ∈ S := by simp [S, hne]
      have hji := hmin i hiS
      omega
    by_cases hlt : D j < G j
    · exact Or.inr ⟨j, hprefix, hlt⟩
    · have hnotVal : ¬ (D j).val < (G j).val := by
        intro h
        exact hlt (Fin.lt_def.mpr h)
      have hneqVal : (D j).val ≠ (G j).val := by
        intro h
        exact hfirst (Fin.ext h)
      have hDval : (D j).val = 1 := by omega
      have hGval : (G j).val = 0 := by omega
      have hDj : D j = 1 := Fin.ext hDval
      have hGj : G j = 0 := Fin.ext hGval
      have hnlt : n < M := by
        dsimp [M]
        exact wallGreedyLexGreatest_nat_lt_pow n
      have hjn : n ≤ j.val := by
        by_contra hnotN
        have hjlt : j.val < n := by omega
        let jN : Fin n := ⟨j.val, hjlt⟩
        have hGfirst := wallGreedyRotated_first_n n hn jN
        have hindex :
            (⟨j.val, Nat.lt_trans hjlt hnlt⟩ : Fin M) = j :=
          Fin.ext rfl
        have hGone : G j = 1 := by
          rw [← hindex]
          exact hGfirst
        rw [hGone] at hGj
        contradiction
      obtain ⟨k, hk, hkn, hstate, hcur⟩ :=
        wallGreedy_first_difference_wrap n hn D hD j hjn hprefix hGj hDj
      let s : ℕ := j.val - n + 1
      have hroom : s + (n - k) < M := by
        dsimp [s, M]
        omega
      have hblock :
          ∀ t : ℕ, k ≤ t → t < n →
            ∃ r : ℕ, ∃ hr : r < s,
              wallWordIndex 2 n
                (wallCyclicWindow n D ⟨r, by omega⟩) =
                  2 ^ (t + 1) - 2 := by
        intro t hkt htn
        obtain ⟨r, hr, hidx⟩ :=
          wallGreedy_first_difference_blocker_existence
            n hn D j hprefix k hk hstate t hkt htn
        exact ⟨r, by simpa [s] using hr, hidx⟩
      have hcur' :
          wallWordIndex 2 n
            (wallCyclicWindow n D ⟨s, by omega⟩) = 2 ^ k - 1 := by
        simpa [s] using hcur
      have hforced :=
        wallCyclic_forced_path_root n hn D hD s k hk hkn
          hroom hcur' hblock
      let z : Fin M := ⟨0, by dsimp [M]; positivity⟩
      have hzwindow :
          wallCyclicWindow n D z =
            wallCyclicWindow n G z := by
        apply wallGreedy_prefix_window_agreement n hn D j z
        · dsimp [z]
          omega
        · exact hprefix
      have hzstart : (n + z.val) % M = n := by
        dsimp [z, M]
        exact Nat.mod_eq_of_lt hnlt
      have hGroot :=
        wallGreedyRotated_window_value n hn z
      rw [hzstart] at hGroot
      have hroot :
          wallWordIndex 2 n (wallCyclicWindow n D z) = M - 1 := by
        calc
          wallWordIndex 2 n (wallCyclicWindow n D z) =
              wallWordIndex 2 n (wallCyclicWindow n G z) :=
            congrArg (wallWordIndex 2 n) hzwindow
          _ = (wallGreedy n n).val := hGroot
          _ = 2 ^ n - 1 :=
            wallGreedy_initial_values n n le_rfl n le_rfl
          _ = M - 1 := by rfl
      let e : Fin M := ⟨s + (n - k), by dsimp [s, M]; omega⟩
      have hforced' :
          wallWordIndex 2 n (wallCyclicWindow n D e) = M - 1 := by
        simpa [e, M, s] using hforced
      have hsame :
          wallWordIndex 2 n (wallCyclicWindow n D e) =
            wallWordIndex 2 n (wallCyclicWindow n D z) :=
        hforced'.trans hroot.symm
      have hstarts :=
        wallCyclicWindow_injective_of_deBruijn n D hD e z hsame
      have hstartVal := congrArg Fin.val hstarts
      change s + (n - k) = 0 at hstartVal
      have hspos : 0 < s := by
        dsimp [s]
        omega
      omega

/-- The complement of Wall's rotated prefer-one cycle is
lexicographically least among all rooted cyclic binary de Bruijn
words. This follows from the greatest-cycle theorem and reversal
of lexicographic order under bitwise complementation, as in Wall
(1949), Part Three, Section 5. -/
theorem wallGreedy_complement_lexLeast
    (n : ℕ) (hn : 1 ≤ n)
    (D : Fin (2 ^ n) → Fin 2)
    (hD : IsCyclicDeBruijn n D) :
    wallLexLE (2 ^ n) (fun i => 1 - wallGreedyRotated n hn i) D := by
  let Dbar : Fin (2 ^ n) → Fin 2 := fun i => 1 - D i
  have hDbar : IsCyclicDeBruijn n Dbar := by
    simpa [Dbar] using wallCyclicDeBruijn_complement n D hD
  have hgreat := wallGreedy_lexGreatest n hn Dbar hDbar
  have hreverse :=
    (wallLexLE_complement (2 ^ n) Dbar (wallGreedyRotated n hn)).mp hgreat
  have hdouble : (fun i => 1 - (1 - D i)) = D := by
    funext i
    exact wallGreedyLexGreatest_complement_involutive (D i)
  change
    wallLexLE (2 ^ n)
      (fun i => 1 - wallGreedyRotated n hn i)
      (fun i => 1 - (1 - D i)) at hreverse
  rw [hdouble] at hreverse
  exact hreverse

#print axioms Agafonov.Wall1949.wallGreedy_prefix_window_agreement
#print axioms Agafonov.Wall1949.wallGreedy_first_difference_blocker_existence
#print axioms Agafonov.Wall1949.wallGreedy_lexGreatest
#print axioms Agafonov.Wall1949.wallGreedy_complement_lexLeast

end Agafonov.Wall1949
