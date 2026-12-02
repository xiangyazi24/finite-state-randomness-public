import Agafonov.MatrixNormality.SupportAutomaton
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Finite.List

/-!
# Finite reachability tests for the support automaton

The support automaton has one state for each subset of the coordinate
set. A shortest path between two reachable states has no repeated
vertices, so its length is at most the number of subset states minus
one. This replaces the unbounded reachability quantifier in Case 0 by
a finite bounded-word test.

The result is the Case 0 reachability part of Bienvenu, Cifuentes, and
Gimbert, *Characterizing normality via automata and random matrix
products*, Theorem 36, p. 33:24–30. It is a finite-graph statement and
does not require positivity or superfairness assumptions on the matrix
entries. The resulting finite predicate is mathematical; an executable
decision procedure for real matrix entries requires the separate exact
algebraic-input interface discussed after Theorem 36.
-/

namespace Agafonov

noncomputable section

/-- Reachability from a singleton support by a word of length at most
K. This is the bounded version of the support-automaton reachability
relation in Theorem 36, p. 33:24–30. -/
def ReachesWithin {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (E : Finset (Fin m)) (K : ℕ) : Prop :=
  ∃ w : List (Fin q), w.length ≤ K ∧
    (supportSelector M).run {i} w = E

/-- In a finite deterministic transition system, every reachable state
has a witnessing word shorter than the number of states. The proof
chooses a shortest witnessing word and deletes any segment between two
equal states. -/
private theorem selector_reaches_short_word
    {α Q : Type*} [Fintype Q]
    (M : Selector α Q) (p r : Q)
    (hreach : M.Reaches p r) :
    ∃ w : List α, w.length < Fintype.card Q ∧ M.run p w = r := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ w : List α, w.length = k ∧ M.run p w = r
  have hP : ∃ k, P k := by
    rcases hreach with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let n : ℕ := Nat.find hP
  have hmin (k : ℕ) (hk : k < n) : ¬ P k := by
    exact Nat.find_min hP (by simpa [n] using hk)
  obtain ⟨w, hwlen, hwrun⟩ := Nat.find_spec hP
  have hlen : w.length = n := hwlen
  let pathState : Fin (n + 1) → Q :=
    fun t => M.run p (w.take t.val)
  have hpath_injective : Function.Injective pathState := by
    intro s t hst
    by_contra hne
    have hval : s.val ≠ t.val := by
      intro hval
      apply hne
      exact Fin.ext hval
    have horder : s.val < t.val ∨ t.val < s.val := by omega
    have hstates :
        M.run p (w.take s.val) = M.run p (w.take t.val) := by
      simpa [pathState] using hst
    rcases horder with hstlt | htslt
    · have htbound : t.val ≤ w.length := by
        rw [hlen]
        exact Nat.le_of_lt_succ t.isLt
      have hsbound : s.val ≤ w.length :=
        le_trans (Nat.le_of_lt hstlt) htbound
      let shorter : List α := w.take s.val ++ w.drop t.val
      have hshorter_run : M.run p shorter = r := by
        dsimp [shorter]
        rw [Selector.run_append]
        rw [hstates]
        rw [← Selector.run_append, List.take_append_drop]
        exact hwrun
      have htake : (w.take s.val).length = s.val := by
        rw [List.length_take, Nat.min_eq_left hsbound]
      have hdrop : (w.drop t.val).length = w.length - t.val := by
        simp
      have hshorter_len : shorter.length < n := by
        dsimp [shorter]
        rw [List.length_append, htake, hdrop]
        omega
      exact (hmin shorter.length hshorter_len)
        ⟨shorter, rfl, hshorter_run⟩
    · have hsbound : s.val ≤ w.length := by
        rw [hlen]
        exact Nat.le_of_lt_succ s.isLt
      have htbound : t.val ≤ w.length :=
        le_trans (Nat.le_of_lt htslt) hsbound
      let shorter : List α := w.take t.val ++ w.drop s.val
      have hshorter_run : M.run p shorter = r := by
        dsimp [shorter]
        rw [Selector.run_append]
        rw [← hstates]
        rw [← Selector.run_append, List.take_append_drop]
        exact hwrun
      have htake : (w.take t.val).length = t.val := by
        rw [List.length_take, Nat.min_eq_left htbound]
      have hdrop : (w.drop s.val).length = w.length - s.val := by
        simp
      have hshorter_len : shorter.length < n := by
        dsimp [shorter]
        rw [List.length_append, htake, hdrop]
        omega
      exact (hmin shorter.length hshorter_len)
        ⟨shorter, rfl, hshorter_run⟩
  have hcard : n + 1 ≤ Fintype.card Q := by
    simpa using Fintype.card_le_of_injective pathState hpath_injective
  have hbound : w.length < Fintype.card Q := by
    rw [hlen]
    omega
  exact ⟨w, hbound, hwrun⟩

/-- Every reachable support has a witness of length at most
2^m - 1. The support automaton has exactly 2^m states, namely the
subsets of Fin m. This is the finite reachability bound in Theorem 36,
p. 33:24–30. -/
theorem supportReachability_finite_bound {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (E : Finset (Fin m)) :
    (supportSelector M).Reaches {i} E ↔
      ReachesWithin M i E (2 ^ m - 1) := by
  classical
  have hcard : Fintype.card (Finset (Fin m)) = 2 ^ m := by
    simp
  constructor
  · intro hreach
    obtain ⟨w, hwlen, hrun⟩ :=
      selector_reaches_short_word (supportSelector M) {i} E hreach
    refine ⟨w, ?_, hrun⟩
    rw [hcard] at hwlen
    omega
  · rintro ⟨w, _hwlen, hrun⟩
    exact ⟨w, hrun⟩

/-- Case 0: every closed support reachable from every singleton support
is empty. This is the unbounded support-automaton formulation of
Theorem 36, p. 33:24–30. -/
def CaseZero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin m) (E : Finset (Fin m)),
    (supportSelector M).Reaches {i} E →
    (supportSelector M).ClosedState E → E = ∅

/-- The finite bounded-path version of Case 0. The only reachability
words considered have length at most the number of support states minus
one, as in Theorem 36, p. 33:24–30. -/
def CaseZeroFiniteTest {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin m) (E : Finset (Fin m)),
    ReachesWithin M i E (2 ^ m - 1) →
    (supportSelector M).ClosedState E → E = ∅

/-- The unbounded and bounded formulations of Case 0 are equivalent.
The forward direction uses the finite reachability bound; the reverse
direction regards every bounded witness as an ordinary reachability
witness. This is the Case 0 finite test of Theorem 36, p. 33:24–30. -/
theorem caseZero_iff_finite_support_test {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    CaseZero M ↔ CaseZeroFiniteTest M := by
  constructor
  · intro hcase i E hwithin hclosed
    exact hcase i E
      ((supportReachability_finite_bound M i E).mpr hwithin) hclosed
  · intro hcase i E hreach hclosed
    exact hcase i E
      ((supportReachability_finite_bound M i E).mp hreach) hclosed

/-- Words over a finite alphabet whose lengths are bounded by K.
The type is finite because there are only finitely many words of each
length at most K. -/
abbrev BoundedSupportWord (q K : ℕ) :=
  {w : List (Fin q) // w.length ≤ K}

/-- The bounded-word domain is finite. Together with the finite types
Fin m and Finset (Fin m), this makes the Case 0 test a quantification
over finite domains, as in Theorem 36, p. 33:24–30. -/
theorem boundedSupportWord_finite (q K : ℕ) :
    Finite (BoundedSupportWord q K) := by
  exact Set.finite_coe_iff.mpr (List.finite_length_le (Fin q) K)

/-- Case 0 expressed directly as a universal test over the finite type
of words of length at most 2^m - 1, the finite set of starting
coordinates, and the finite set of support states. This is a finite
mathematical characterization, not an executable decision procedure
for arbitrary real matrix entries; see Theorem 36, p. 33:24–34:33. -/
def CaseZeroBoundedPaths {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin m) (E : Finset (Fin m))
    (w : BoundedSupportWord q (2 ^ m - 1)),
    (supportSelector M).run {i} w.1 = E →
    (supportSelector M).ClosedState E → E = ∅

/-- Case 0 is equivalent to the explicit finite bounded-word predicate.
The finite word type is BoundedSupportWord q (2^m - 1); the state and
support quantifiers range over Fin m and Finset (Fin m). This is the
finite characterization in Theorem 36, p. 33:24–34:33. -/
theorem caseZero_finite_decision_equiv {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    CaseZero M ↔ CaseZeroBoundedPaths M := by
  rw [caseZero_iff_finite_support_test]
  constructor
  · intro hcase i E w hrun hclosed
    exact hcase i E ⟨w.1, w.2, hrun⟩ hclosed
  · intro hcase i E hwithin hclosed
    rcases hwithin with ⟨w, hw, hrun⟩
    exact hcase i E ⟨w, hw⟩ hrun hclosed

/-- The finite Case 0 test can be passed to the already established
matrix-annihilation conclusion. Under entrywise nonnegativity, the
finite test therefore supplies a word whose matrix is zero, as in
Proposition 28 and Theorem 36, p. 33:24–30. -/
theorem caseZero_finite_test_killing_word {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hcase : CaseZeroFiniteTest M) :
    ∃ w : List (Fin q), wordMatrixList M w = 0 := by
  exact caseZero_killing_word M hM
    ((caseZero_iff_finite_support_test M).mpr hcase)

end
end Agafonov

#print axioms Agafonov.supportReachability_finite_bound
#print axioms Agafonov.caseZero_iff_finite_support_test
#print axioms Agafonov.boundedSupportWord_finite
#print axioms Agafonov.caseZero_finite_decision_equiv
#print axioms Agafonov.caseZero_finite_test_killing_word

