import Agafonov.MatrixNormality.T36SupportTable
import Agafonov.MatrixNormality.SupportReachabilitySharp
import Mathlib.Data.Fintype.Powerset

/-!
# Closed support states and executable Case 0

Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, tests the support automaton by a finite
Boolean table. A general shortest-path bound checks closedness,
while the sharp nonempty-support bound gives the Case 0 Boolean.
-/

namespace Agafonov

/-- Shorten reachability in a finite selector to a path with no
repeated support states. -/
private theorem t36_selector_reaches_short
    {α Q : Type*} [Fintype Q]
    (S : Selector α Q) (p r : Q)
    (hreach : S.Reaches p r) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧
      S.run p w = r := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ w : List α, w.length = k ∧ S.run p w = r
  have hP : ∃ k, P k := by
    obtain ⟨w, hw⟩ := hreach
    exact ⟨w.length, w, rfl, hw⟩
  let n : ℕ := Nat.find hP
  have hmin (k : ℕ) (hk : k < n) : ¬ P k := by
    exact Nat.find_min hP (by simpa [n] using hk)
  obtain ⟨w, hwlen, hwrun⟩ := Nat.find_spec hP
  have hlen : w.length = n := hwlen
  let pathState : Fin (n + 1) → Q :=
    fun t => S.run p (w.take t.val)
  have hInjective : Function.Injective pathState := by
    intro s t hst
    by_contra hne
    have hval : s.val ≠ t.val := by
      intro hval
      apply hne
      exact Fin.ext hval
    have horder : s.val < t.val ∨ t.val < s.val := by omega
    have hstates :
        S.run p (w.take s.val) = S.run p (w.take t.val) := by
      simpa [pathState] using hst
    rcases horder with hstlt | htslt
    · have htbound : t.val ≤ w.length := by
        rw [hlen]
        exact Nat.le_of_lt_succ t.isLt
      have hsbound : s.val ≤ w.length :=
        le_trans (Nat.le_of_lt hstlt) htbound
      let shorter : List α := w.take s.val ++ w.drop t.val
      have hshorterRun : S.run p shorter = r := by
        dsimp [shorter]
        rw [Selector.run_append, hstates]
        rw [← Selector.run_append, List.take_append_drop]
        exact hwrun
      have htake : (w.take s.val).length = s.val := by
        rw [List.length_take, Nat.min_eq_left hsbound]
      have hdrop : (w.drop t.val).length = w.length - t.val := by
        simp
      have hshorterLength : shorter.length < n := by
        dsimp [shorter]
        rw [List.length_append, htake, hdrop]
        omega
      exact (hmin shorter.length hshorterLength)
        ⟨shorter, rfl, hshorterRun⟩
    · have hsbound : s.val ≤ w.length := by
        rw [hlen]
        exact Nat.le_of_lt_succ s.isLt
      have htbound : t.val ≤ w.length :=
        le_trans (Nat.le_of_lt htslt) hsbound
      let shorter : List α := w.take t.val ++ w.drop s.val
      have hshorterRun : S.run p shorter = r := by
        dsimp [shorter]
        rw [Selector.run_append, ← hstates]
        rw [← Selector.run_append, List.take_append_drop]
        exact hwrun
      have htake : (w.take t.val).length = t.val := by
        rw [List.length_take, Nat.min_eq_left htbound]
      have hdrop : (w.drop s.val).length = w.length - s.val := by
        simp
      have hshorterLength : shorter.length < n := by
        dsimp [shorter]
        rw [List.length_append, htake, hdrop]
        omega
      exact (hmin shorter.length hshorterLength)
        ⟨shorter, rfl, hshorterRun⟩
  have hcard : n + 1 ≤ Fintype.card Q := by
    simpa using Fintype.card_le_of_injective pathState hInjective
  have hbound : w.length ≤ Fintype.card Q - 1 := by
    rw [hlen]
    omega
  exact ⟨w, hbound, hwrun⟩

/-- Arbitrary-support paths shorten to at most 2^m - 1 steps. -/
private theorem t36Table_short_bound {q m : ℕ}
    (P : T36PositiveTable q m)
    (E F : Finset (Fin m))
    (h : (supportSelectorOfTable P).Reaches E F) :
    ∃ w : List (Fin q), w.length ≤ 2 ^ m - 1 ∧
      (supportSelectorOfTable P).run E w = F := by
  obtain ⟨w, hw, hrun⟩ :=
    t36_selector_reaches_short (supportSelectorOfTable P) E F h
  have hcard : Fintype.card (Finset (Fin m)) = 2 ^ m := by
    simp
  rw [hcard] at hw
  exact ⟨w, hw, hrun⟩

/-- The closed-state test checks bounded outward and return
reachability, quantifying directly over the finite support type.
Theorem 36, support-state part of Lemma 25. -/
def t36ClosedStateBool {q m : ℕ}
    (P : T36PositiveTable q m) (E : Finset (Fin m)) : Bool :=
  decide (∀ F : Finset (Fin m),
    t36ReachesBetweenBool P E F (2 ^ m - 1) = true →
      t36ReachesBetweenBool P F E (2 ^ m - 1) = true)

/-- The closed-state Boolean is equivalent to the unbounded
return-path property for the table selector. -/
private theorem t36ClosedStateBool_correct_table {q m : ℕ}
    (P : T36PositiveTable q m) (E : Finset (Fin m)) :
    t36ClosedStateBool P E = true ↔
      (supportSelectorOfTable P).ClosedState E := by
  unfold t36ClosedStateBool
  rw [decide_eq_true_eq]
  constructor
  · intro hall F hReach
    obtain ⟨w, hw, hrun⟩ := t36Table_short_bound P E F hReach
    have hBool : t36ReachesBetweenBool P E F (2 ^ m - 1) = true :=
      (t36ReachesBetweenBool_correct P E F _).mpr ⟨w, hw, hrun⟩
    obtain ⟨v, _hv, hreturn⟩ :=
      (t36ReachesBetweenBool_correct P F E _).mp (hall F hBool)
    exact ⟨v, hreturn⟩
  · intro hClosed F hBool
    obtain ⟨w, _hw, hrun⟩ :=
      (t36ReachesBetweenBool_correct P E F _).mp hBool
    obtain ⟨v, hv, hreturn⟩ :=
      t36Table_short_bound P F E (hClosed F ⟨w, hrun⟩)
    exact (t36ReachesBetweenBool_correct P F E _).mpr
      ⟨v, hv, hreturn⟩

/-- The closed-state Boolean agrees with the decoded support
automaton of the algebraic family. -/
theorem t36ClosedStateBool_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) (E : Finset (Fin m)) :
    t36ClosedStateBool (t36PositiveTable C) E = true ↔
      (supportSelector (decodeAlgebraicMatrixFamily C)).ClosedState E := by
  rw [supportSelector_decode_eq_table C]
  exact t36ClosedStateBool_correct_table (t36PositiveTable C) E

/-- The sharp finite Case 0 decision flag. Supports and starting
coordinates are checked by computable finite universal quantification. -/
def t36CaseZeroBoolOfTable {q m : ℕ}
    (P : T36PositiveTable q m) : Bool :=
  decide (∀ i : Fin m, ∀ E : Finset (Fin m),
    t36ReachesWithinBool P i E (2 ^ m - 2) = true →
      t36ClosedStateBool P E = true → E = ∅)

/-- The Boolean has exactly the sharp bounded Case 0 meaning. -/
private theorem t36CaseZeroBoolOfTable_correct_sharp {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) :
    t36CaseZeroBoolOfTable (t36PositiveTable C) = true ↔
      CaseZeroBoundedPathsSharp (decodeAlgebraicMatrixFamily C) := by
  unfold t36CaseZeroBoolOfTable
  rw [decide_eq_true_eq]
  constructor
  · intro hall i E hReach hClosed
    exact hall i E
      ((t36ReachesWithinBool_correct C i E _).mpr hReach)
      ((t36ClosedStateBool_correct C E).mpr hClosed)
  · intro hSharp i E hReach hClosed
    exact hSharp i E
      ((t36ReachesWithinBool_correct C i E _).mp hReach)
      ((t36ClosedStateBool_correct C E).mp hClosed)

/-- The table Boolean agrees with the support-automaton Case 0 predicate. -/
theorem t36CaseZeroBoolOfTable_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) :
    t36CaseZeroBoolOfTable (t36PositiveTable C) = true ↔
      CaseZero (decodeAlgebraicMatrixFamily C) :=
  (t36CaseZeroBoolOfTable_correct_sharp C).trans
    (caseZero_bounded_paths_sharp
      (decodeAlgebraicMatrixFamily C)).symm

/-- The executable table test agrees with the finite Case 0
sentence of Theorem 36 for an algebraically encoded input. -/
theorem t36CaseZeroBoolOfTable_sentence_correct {q m : ℕ}
    (I : T36InputCode q m) :
    t36CaseZeroBoolOfTable (t36PositiveTable I.entries.entries) = true ↔
      T36CaseZeroSentence I :=
  (t36CaseZeroBoolOfTable_correct I.entries.entries).trans
    (t36_caseZero_sentence_iff I).symm

end Agafonov

#print axioms Agafonov.t36ClosedStateBool_correct
#print axioms Agafonov.t36CaseZeroBoolOfTable_correct
#print axioms Agafonov.t36CaseZeroBoolOfTable_sentence_correct
