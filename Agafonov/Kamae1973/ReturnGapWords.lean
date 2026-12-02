import Agafonov.Kamae1973.BlockFamilyDefs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Return words and finite cylinder masses

A tuple of excess return lengths determines the binary word with ones at
the initial position and at each successive return. These are the finite
return-word coordinates in Kamae (1973), Lemma 4.2, (4.20)–(4.23).
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- A tuple of excesses over positive return lengths. -/
abbrev ReturnGapTuple (m : ℕ) := Fin m → ℕ

/-- The position of the t-th one in a completed return word. -/
def returnGapPrefix {m : ℕ} (d : ReturnGapTuple m)
    (t : Fin (m + 1)) : ℕ :=
  ∑ i : Fin m, if i.val < t.val then d i + 1 else 0

/-- A completed return word contains its last one. -/
def returnGapWordLength {m : ℕ} (d : ReturnGapTuple m) : ℕ :=
  (∑ i : Fin m, (d i + 1)) + 1

/-- The binary cylinder beginning and ending at a return. -/
noncomputable def returnGapWord {m : ℕ} (d : ReturnGapTuple m) :
    Fin (returnGapWordLength d) → Bool := by
  classical
  exact fun i =>
    decide (∃ t : Fin (m + 1), i.val = returnGapPrefix d t)

/-- Coordinatewise positive gap lengths, truncated at L. -/
def returnGapCapTuple {m : ℕ} (L : ℕ)
    (d : ReturnGapTuple m) : Fin m → Fin (L + 1) :=
  fun i =>
    ⟨min (d i + 1) L,
      Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The stationary one-cylinder probability. -/
def returnGapOneMass (μ : BlockFamily Bool) : ℝ :=
  μ.law 1 (fun _ => true)

/-- Probability of a completed return-word cylinder. -/
noncomputable def returnGapMass (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) : ℝ :=
  μ.law (returnGapWordLength d) (returnGapWord d)

/-- Completed return words always have positive length. -/
theorem returnGapWordLength_pos {m : ℕ}
    (d : ReturnGapTuple m) : 0 < returnGapWordLength d := by
  unfold returnGapWordLength
  omega

/-- The last return occupies the final position of the binary word. -/
theorem returnGapPrefix_last {m : ℕ}
    (d : ReturnGapTuple m) :
    returnGapPrefix d (Fin.last m) + 1 = returnGapWordLength d := by
  unfold returnGapPrefix returnGapWordLength
  simp

private theorem returnGapPrefix_le_sum {m : ℕ}
    (d : ReturnGapTuple m) (t : Fin (m + 1)) :
    returnGapPrefix d t ≤ ∑ i : Fin m, (d i + 1) := by
  unfold returnGapPrefix
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

private theorem returnGapWordLength_snoc {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ) :
    returnGapWordLength (Fin.snoc d r) =
      returnGapWordLength d + r + 1 := by
  unfold returnGapWordLength
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]
  omega

private theorem returnGapWordLength_cons {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ) :
    returnGapWordLength (Fin.cons r d) =
      r + 1 + returnGapWordLength d := by
  unfold returnGapWordLength
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]
  omega

private theorem returnGapPrefix_snoc_cast {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ)
    (t : Fin (m + 1)) :
    returnGapPrefix (Fin.snoc d r) t.castSucc =
      returnGapPrefix d t := by
  unfold returnGapPrefix
  rw [Fin.sum_univ_castSucc]
  have ht : ¬ m < t.val := by omega
  simp [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, ht]

private theorem returnGapPrefix_snoc_last {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ) :
    returnGapPrefix (Fin.snoc d r) (Fin.last (m + 1)) =
      returnGapWordLength d + r := by
  unfold returnGapPrefix returnGapWordLength
  rw [Fin.sum_univ_castSucc]
  have ht : ∀ i : Fin m, i.val < m + 1 :=
    fun i => Nat.lt_succ_of_lt i.isLt
  simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, ht]
  omega

private theorem returnGapPrefix_cons_zero {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ) :
    returnGapPrefix (Fin.cons r d) (0 : Fin (m + 2)) = 0 := by
  simp [returnGapPrefix]

private theorem returnGapPrefix_cons_succ {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ) (t : Fin (m + 1)) :
    returnGapPrefix (Fin.cons r d) t.succ =
      r + 1 + returnGapPrefix d t := by
  unfold returnGapPrefix
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, Fin.val_succ]

private theorem returnGapWord_snoc_early {m : ℕ}
    (d : ReturnGapTuple m) (r i : ℕ)
    (hi : i < returnGapWordLength d) :
    returnGapWord (Fin.snoc d r)
        ⟨i, by rw [returnGapWordLength_snoc]; omega⟩ =
      returnGapWord d ⟨i, hi⟩ := by
  classical
  have hiff :
      (∃ t : Fin (m + 2),
        i = returnGapPrefix (Fin.snoc d r) t) ↔
      (∃ t : Fin (m + 1), i = returnGapPrefix d t) := by
    constructor
    · rintro ⟨t, ht⟩
      by_cases hlast : t.val = m + 1
      · have htlast : t = Fin.last (m + 1) := Fin.ext hlast
        rw [htlast, returnGapPrefix_snoc_last] at ht
        omega
      · let v : Fin (m + 1) := ⟨t.val, by omega⟩
        have hv : v.castSucc = t := Fin.ext rfl
        rw [← hv, returnGapPrefix_snoc_cast] at ht
        exact ⟨v, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.castSucc, by rw [returnGapPrefix_snoc_cast]; exact ht⟩
  by_cases hp : ∃ t : Fin (m + 2),
      i = returnGapPrefix (Fin.snoc d r) t
  · have hq := hiff.mp hp
    simp [returnGapWord, hp, hq]
  · have hq : ¬ ∃ t : Fin (m + 1), i = returnGapPrefix d t :=
      fun h => hp (hiff.mpr h)
    simp [returnGapWord, hp, hq]

private theorem returnGapWord_snoc_late {m : ℕ}
    (d : ReturnGapTuple m) (r i : ℕ)
    (hlo : returnGapWordLength d ≤ i)
    (hi : i < returnGapWordLength (Fin.snoc d r)) :
    returnGapWord (Fin.snoc d r) ⟨i, hi⟩ =
      decide (i = returnGapWordLength d + r) := by
  classical
  have hiff :
      (∃ t : Fin (m + 2),
        i = returnGapPrefix (Fin.snoc d r) t) ↔
      i = returnGapWordLength d + r := by
    constructor
    · rintro ⟨t, ht⟩
      by_cases hlast : t.val = m + 1
      · have htlast : t = Fin.last (m + 1) := Fin.ext hlast
        rw [htlast, returnGapPrefix_snoc_last] at ht
        exact ht
      · let v : Fin (m + 1) := ⟨t.val, by omega⟩
        have hv : v.castSucc = t := Fin.ext rfl
        rw [← hv, returnGapPrefix_snoc_cast] at ht
        have hbound := returnGapPrefix_le_sum d v
        unfold returnGapWordLength at hlo
        omega
    · intro h
      exact ⟨Fin.last (m + 1), by rw [returnGapPrefix_snoc_last]; exact h⟩
  by_cases hp : ∃ t : Fin (m + 2),
      i = returnGapPrefix (Fin.snoc d r) t
  · have hq := hiff.mp hp
    simp only [returnGapWord, hq, decide_true, decide_eq_true_eq]
    exact ⟨Fin.last (m + 1), (returnGapPrefix_snoc_last d r).symm⟩
  · have hq : i ≠ returnGapWordLength d + r :=
      fun h => hp (hiff.mpr h)
    simp [returnGapWord, hp, hq]

private theorem returnGapWord_cons_first {m : ℕ}
    (d : ReturnGapTuple m) (r : ℕ) :
    returnGapWord (Fin.cons r d)
      ⟨0, returnGapWordLength_pos (Fin.cons r d)⟩ = true := by
  classical
  have h : ∃ t : Fin (m + 2),
      0 = returnGapPrefix (Fin.cons r d) t :=
    ⟨0, by rw [returnGapPrefix_cons_zero]⟩
  simp [returnGapWord, h]

private theorem returnGapWord_cons_middle {m : ℕ}
    (d : ReturnGapTuple m) (r i : ℕ)
    (hipos : 0 < i) (hi : i < r + 1) :
    returnGapWord (Fin.cons r d)
      ⟨i, by rw [returnGapWordLength_cons]; omega⟩ = false := by
  classical
  have hno : ¬ ∃ t : Fin (m + 2),
      i = returnGapPrefix (Fin.cons r d) t := by
    rintro ⟨t, ht⟩
    by_cases hzero : t.val = 0
    · have htzero : t = 0 := Fin.ext hzero
      rw [htzero, returnGapPrefix_cons_zero] at ht
      omega
    · let v : Fin (m + 1) := ⟨t.val - 1, by omega⟩
      have hv : v.succ = t := Fin.ext (by simp [v]; omega)
      rw [← hv, returnGapPrefix_cons_succ] at ht
      omega
  simp [returnGapWord, hno]

private theorem returnGapWord_cons_suffix {m : ℕ}
    (d : ReturnGapTuple m) (r i : ℕ)
    (hlo : r + 1 ≤ i)
    (hi : i < returnGapWordLength (Fin.cons r d)) :
    returnGapWord (Fin.cons r d) ⟨i, hi⟩ =
      returnGapWord d
        ⟨i - (r + 1), by rw [returnGapWordLength_cons] at hi; omega⟩ := by
  classical
  have hiff :
      (∃ t : Fin (m + 2),
        i = returnGapPrefix (Fin.cons r d) t) ↔
      (∃ t : Fin (m + 1),
        i - (r + 1) = returnGapPrefix d t) := by
    constructor
    · rintro ⟨t, ht⟩
      by_cases hzero : t.val = 0
      · have htzero : t = 0 := Fin.ext hzero
        rw [htzero, returnGapPrefix_cons_zero] at ht
        omega
      · let v : Fin (m + 1) := ⟨t.val - 1, by omega⟩
        have hv : v.succ = t := Fin.ext (by simp [v]; omega)
        rw [← hv, returnGapPrefix_cons_succ] at ht
        exact ⟨v, by omega⟩
    · rintro ⟨t, ht⟩
      refine ⟨t.succ, ?_⟩
      rw [returnGapPrefix_cons_succ]
      omega
  by_cases hp : ∃ t : Fin (m + 2),
      i = returnGapPrefix (Fin.cons r d) t
  · have hq := hiff.mp hp
    simp [returnGapWord, hp, hq]
  · have hq : ¬ ∃ t : Fin (m + 1),
      i - (r + 1) = returnGapPrefix d t :=
      fun h => hp (hiff.mpr h)
    simp [returnGapWord, hp, hq]

/-- Appending a gap adds its zeros and terminal one to the old return word. -/
theorem returnGapWord_snoc {m : ℕ} (d : ReturnGapTuple m)
    (r : ℕ) :
    List.ofFn (returnGapWord (Fin.snoc d r)) =
      List.ofFn (returnGapWord d) ++
        List.replicate r false ++ [true] := by
  classical
  apply List.ext_getElem
  · simp [returnGapWordLength_snoc, List.length_append]
    omega
  · intro i hi hj
    have hnew : i < returnGapWordLength (Fin.snoc d r) := by
      simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn]
    by_cases hold : i < returnGapWordLength d
    · have hw := returnGapWord_snoc_early d r i hold
      have hrhs :
          (List.ofFn (returnGapWord d) ++ List.replicate r false ++ [true])[i] =
            returnGapWord d ⟨i, hold⟩ := by
        simp [hold, List.length_ofFn]
      exact hw.trans hrhs.symm
    · have hlo : returnGapWordLength d ≤ i := by omega
      by_cases hmid : i < returnGapWordLength d + r
      · have hne : i ≠ returnGapWordLength d + r := by omega
        have hw := returnGapWord_snoc_late d r i hlo hnew
        simp [hne] at hw
        have hrhs :
            (List.ofFn (returnGapWord d) ++ List.replicate r false ++ [true])[i] =
              false := by
          simp [List.getElem_append, hold, List.length_ofFn]
          omega
        exact hw.trans hrhs.symm
      · have heq : i = returnGapWordLength d + r := by
          rw [returnGapWordLength_snoc] at hnew
          omega
        have hw : returnGapWord (Fin.snoc d r) ⟨i, hnew⟩ = true := by
          rw [returnGapWord_snoc_late d r i hlo hnew]
          simp [heq]
        have hrhs :
            (List.ofFn (returnGapWord d) ++ List.replicate r false ++ [true])[i] =
              true := by
          simp [heq, List.length_ofFn]
        exact hw.trans hrhs.symm

/-- Prepending a gap adds its first one and zeros before the old return word. -/
theorem returnGapWord_cons {m : ℕ} (d : ReturnGapTuple m)
    (r : ℕ) :
    List.ofFn (returnGapWord (Fin.cons r d)) =
      [true] ++ List.replicate r false ++
        List.ofFn (returnGapWord d) := by
  classical
  apply List.ext_getElem
  · simp [returnGapWordLength_cons, List.length_append]
    omega
  · intro i hi hj
    have hnew : i < returnGapWordLength (Fin.cons r d) := by
      simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn]
    cases i with
    | zero =>
        have hw := returnGapWord_cons_first d r
        have hrhs :
            ([true] ++ List.replicate r false ++ List.ofFn (returnGapWord d))[0] =
              true := by simp
        exact hw.trans hrhs.symm
    | succ i =>
        by_cases hmid : i < r
        · have hipos : 0 < i + 1 := Nat.succ_pos i
          have hbound : i + 1 < r + 1 := by omega
          have hw := returnGapWord_cons_middle d r (i + 1) hipos hbound
          have hrhs :
              ([true] ++ List.replicate r false ++ List.ofFn (returnGapWord d))[i + 1] =
                false := by
            simp [hmid]
          exact hw.trans hrhs.symm
        · have hlo : r + 1 ≤ i + 1 := by omega
          have hjold : i - r < returnGapWordLength d := by
            rw [returnGapWordLength_cons] at hnew
            omega
          have hw := returnGapWord_cons_suffix d r (i + 1) hlo hnew
          have hrhs :
              ([true] ++ List.replicate r false ++ List.ofFn (returnGapWord d))[i + 1] =
                returnGapWord d ⟨i - r, hjold⟩ := by
            simp [List.getElem_append, hmid]
          have hidx : i + 1 - (r + 1) = i - r := by omega
          exact (hw.trans (congrArg (returnGapWord d) (Fin.ext hidx))).trans hrhs.symm

/-- A return-word cylinder has nonnegative mass. -/
theorem returnGapMass_nonneg (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    0 ≤ returnGapMass μ d := by
  exact μ.nonneg (returnGapWordLength d) (returnGapWord d)

/-- The unique empty return tuple has the one-cylinder mass. -/
theorem returnGapMass_empty (μ : BlockFamily Bool) :
    (∑' d : ReturnGapTuple 0, returnGapMass μ d) =
      returnGapOneMass μ := by
  classical
  let d₀ : ReturnGapTuple 0 := fun i => i.elim0
  have key : ∀ (n : ℕ) (w : Fin n → Bool), n = 1 → (∀ i, w i = true) →
      μ.law n w = μ.law 1 (fun _ => true) := by
    rintro n w rfl hw
    congr 1
    funext i
    exact hw i
  have hmass : returnGapMass μ d₀ = returnGapOneMass μ := by
    unfold returnGapMass returnGapOneMass
    have hlen : returnGapWordLength d₀ = 1 := by simp [returnGapWordLength]
    refine key _ _ hlen (fun i => ?_)
    have hi : i.val = 0 := by
      have hh := i.isLt
      omega
    simp [returnGapWord, returnGapPrefix]
  rw [tsum_eq_single d₀ (fun d hd => absurd (funext fun i => i.elim0) hd)]
  exact hmass

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnGapWordLength_pos
#print axioms Agafonov.Kamae1973.returnGapPrefix_last
#print axioms Agafonov.Kamae1973.returnGapWord_snoc
#print axioms Agafonov.Kamae1973.returnGapWord_cons
#print axioms Agafonov.Kamae1973.returnGapMass_nonneg
#print axioms Agafonov.Kamae1973.returnGapMass_empty
