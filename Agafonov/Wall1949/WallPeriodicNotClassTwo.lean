import Agafonov.Wall1949.WallPeriodicDigits
import Agafonov.Wall1949.WallClassTwo

/-!
# Periodic radix words are not Class II

The recurring radix word has successive digits given by consecutive
residues modulo the radix.  In particular, a zero digit is always followed
by a nonzero digit when the radix is at least two.  Thus the word `00`
never occurs, which contradicts the frequency requirement for normality.
This is the periodic-word obstruction in Wall (1949), Section 2,
lines 22–24.
-/

namespace Agafonov.Wall1949

/-- A prefix of length one more begins with the initial letter and then
continues with the shifted stream. -/
private theorem wallPrefixList_succ {α : Type*} (f : ℕ → α) (n : ℕ) :
    Agafonov.prefixList f (n + 1) =
      f 0 :: Agafonov.prefixList (fun j => f (j + 1)) n := by
  simp [Agafonov.prefixList, List.ofFn_succ]

/-- The first two entries of a stream form its length-two prefix. -/
private theorem wallPrefixList_two {α : Type*} (f : ℕ → α) :
    Agafonov.prefixList f 2 = [f 0, f 1] := by
  rw [show 2 = 1 + 1 by rfl, wallPrefixList_succ, wallPrefixList_succ]
  simp

/-- The two-letter window of the periodic digit stream consists of the
residues at the start and at its successor. -/
private theorem wallPeriodic_window_ne_zero_zero
    (r : ℕ) (hr : 2 ≤ r) (i : ℕ) :
    Agafonov.prefixList
        (fun j => wallPeriodicDigits r hr (i + j)) 2 ≠
      [⟨0, by omega⟩, ⟨0, by omega⟩] := by
  intro hword
  have hlist :
      wallPeriodicDigits r hr i ::
        wallPeriodicDigits r hr (i + 1) :: [] =
          [⟨0, by omega⟩, ⟨0, by omega⟩] := by
    simpa only [wallPrefixList_two, Nat.add_zero] using hword
  have hpair :
      wallPeriodicDigits r hr i = (⟨0, by omega⟩ : Fin r) ∧
        wallPeriodicDigits r hr (i + 1) = (⟨0, by omega⟩ : Fin r) := by
    simpa only [List.cons.injEq, true_and, and_true] using hlist
  have hfirst : i % r = 0 := by
    simpa [wallPeriodicDigits] using congrArg Fin.val hpair.1
  have hsecond : (i + 1) % r = 0 := by
    simpa [wallPeriodicDigits] using congrArg Fin.val hpair.2
  have hnext : (i + 1) % r = 1 := by
    simp [Nat.add_mod, hfirst,
      Nat.mod_eq_of_lt (by omega : 1 < r)]
  omega

/-- The word `00` has zero occurrences in every prefix-counting window
of the periodic radix stream.  Wall (1949), Section 2, lines 22–24. -/
theorem wallPeriodic_blockCount_zero_zero
    (r : ℕ) (hr : 2 ≤ r) (n : ℕ) :
    Agafonov.blockCount (wallPeriodicDigits r hr)
      [⟨0, by omega⟩, ⟨0, by omega⟩] n = 0 := by
  classical
  unfold Agafonov.blockCount
  rw [List.countP_eq_zero]
  intro i _hi
  have hne :
      Agafonov.prefixList
          (fun j => wallPeriodicDigits r hr (i + j)) 2 ≠
        [⟨0, by omega⟩, ⟨0, by omega⟩] :=
    wallPeriodic_window_ne_zero_zero r hr i
  simpa using hne

/-- The real with recurring radix digits is not of Class II, since its
canonical digit stream omits the word `00`.  Wall (1949), Section 2,
lines 22–24. -/
theorem wallPeriodic_not_classII (r : ℕ) (hr : 2 ≤ r) :
    ¬ WallClassII r hr (wallPeriodicReal r hr) := by
  intro hclass
  have hnormal :
      Agafonov.IsNormal (wallDigit r hr (wallPeriodicReal r hr)) :=
    (wallClassII_iff_isNormal r hr (wallPeriodicReal r hr)).mp hclass
  rw [wallDigit_wallPeriodicReal] at hnormal
  obtain ⟨N, hN⟩ :=
    hnormal [⟨0, by omega⟩, ⟨0, by omega⟩] 2 (by omega)
  let n := max N 1
  have hNn : N ≤ n := by
    dsimp [n]
    exact Nat.le_max_left _ _
  have hpos : 1 ≤ n := by
    dsimp [n]
    exact Nat.le_max_right _ _
  have hineq := (hN n hNn).2
  rw [wallPeriodic_blockCount_zero_zero r hr n] at hineq
  simp at hineq
  omega

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallPeriodic_blockCount_zero_zero
#print axioms Agafonov.Wall1949.wallPeriodic_not_classII
