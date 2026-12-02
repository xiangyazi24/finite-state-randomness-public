import Agafonov.MatrixNormality.SupportReachabilityBound
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# A sharper finite support-reachability bound

The support transition sends the empty support to itself. Consequently,
a shortest path from a singleton to a nonempty support never visits the
empty support, and it can be counted among the nonempty subsets only.
This gives the bound 2^m-2 for nonempty targets when m >= 2.
The result supplies a sharper finite Case 0 test in Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1, p. 33:24-30.
-/

namespace Agafonov

/-- The empty support is absorbing for every letter of the support
automaton. This follows directly from the existential predecessor
condition in its transition definition. -/
theorem supportSelector_step_empty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (a : Fin q) :
    (supportSelector M).step ∅ a = ∅ := by
  classical
  simp [supportSelector]

private theorem supportSelector_run_empty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (w : List (Fin q)) :
    (supportSelector M).run ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp [Selector.run, supportSelector_step_empty, ih]

private def nonemptyFinsetEquivNeEmpty {α : Type*} [DecidableEq α] :
    {s : Finset α // s.Nonempty} ≃ {s : Finset α // s ≠ ∅} where
  toFun s := ⟨s.1, by
    intro h
    rcases s.2 with ⟨a, ha⟩
    rw [h] at ha
    simp at ha⟩
  invFun s := ⟨s.1, Finset.nonempty_iff_ne_empty.mpr s.2⟩
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    cases s
    rfl

private theorem nonemptyFinset_card {m : ℕ} :
    Fintype.card {s : Finset (Fin m) // s.Nonempty} = 2 ^ m - 1 := by
  classical
  calc
    Fintype.card {s : Finset (Fin m) // s.Nonempty} =
        Fintype.card {s : Finset (Fin m) // s ≠ ∅} :=
      Fintype.card_congr nonemptyFinsetEquivNeEmpty
    _ = (Finset.univ.erase (∅ : Finset (Fin m))).card := by
      apply Fintype.card_of_subtype
      intro s
      simp
    _ = 2 ^ m - 1 := by simp

/-- A shortest path to a nonempty support stays among nonempty supports.
The states along the path are distinct, so there are at most 2^m-1
of them. This is the key improvement over counting all subsets. -/
private theorem supportSelector_reaches_short_nonempty {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (E : Finset (Fin m)) (hE : E.Nonempty)
    (hreach : (supportSelector M).Reaches {i} E) :
    ∃ w : List (Fin q), w.length < 2 ^ m - 1 ∧
      (supportSelector M).run {i} w = E := by
  classical
  let S := supportSelector M
  let P : ℕ → Prop := fun k =>
    ∃ w : List (Fin q), w.length = k ∧ S.run {i} w = E
  have hP : ∃ k, P k := by
    rcases hreach with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let n : ℕ := Nat.find hP
  have hmin (k : ℕ) (hk : k < n) : ¬ P k := by
    exact Nat.find_min hP (by simpa [n] using hk)
  obtain ⟨w, hwlen, hwrun⟩ := Nat.find_spec hP
  have hlen : w.length = n := hwlen
  let pathState : Fin (n + 1) →
      {s : Finset (Fin m) // s.Nonempty} :=
    fun t => ⟨S.run {i} (w.take t.val), by
      by_contra hne
      have hempty : S.run {i} (w.take t.val) = ∅ := by
        by_contra hne'
        exact hne (Finset.nonempty_iff_ne_empty.mpr hne')
      have hfinal : S.run (S.run {i} (w.take t.val))
          (w.drop t.val) = E := by
        rw [← Selector.run_append, List.take_append_drop, hwrun]
      have hEne : E ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hE
      have hdrop : S.run ∅ (w.drop t.val) = ∅ := by
        exact supportSelector_run_empty M _
      rw [hempty, hdrop] at hfinal
      exact hEne hfinal.symm⟩
  have hpath_injective : Function.Injective pathState := by
    intro s t hst
    by_contra hne
    have hval : s.val ≠ t.val := by
      intro hval
      apply hne
      exact Fin.ext hval
    have horder : s.val < t.val ∨ t.val < s.val := by omega
    have hstates :
        S.run {i} (w.take s.val) = S.run {i} (w.take t.val) :=
      congrArg Subtype.val hst
    rcases horder with hstlt | htslt
    · have htbound : t.val ≤ w.length := by
        rw [hlen]
        exact Nat.le_of_lt_succ t.isLt
      have hsbound : s.val ≤ w.length :=
        le_trans (Nat.le_of_lt hstlt) htbound
      let shorter : List (Fin q) := w.take s.val ++ w.drop t.val
      have hshorter_run : S.run {i} shorter = E := by
        dsimp [shorter]
        rw [Selector.run_append, hstates]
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
      let shorter : List (Fin q) := w.take t.val ++ w.drop s.val
      have hshorter_run : S.run {i} shorter = E := by
        dsimp [shorter]
        rw [Selector.run_append, ← hstates]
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
  have hcard : n + 1 ≤
      Fintype.card {s : Finset (Fin m) // s.Nonempty} := by
    simpa using Fintype.card_le_of_injective pathState hpath_injective
  have hbound : w.length < 2 ^ m - 1 := by
    rw [nonemptyFinset_card] at hcard
    omega
  exact ⟨w, hbound, hwrun⟩

/-- Every reachable nonempty support has a witness of length at most
2^m-2. The empty support is deliberately excluded: it is
absorbing, but a path from a particular singleton to it need not reach
it in one letter. -/
theorem supportReachability_finite_bound_sharp {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (E : Finset (Fin m))
    (hE : E.Nonempty) :
    (supportSelector M).Reaches {i} E ↔
      ReachesWithin M i E (2 ^ m - 2) := by
  constructor
  · intro hreach
    obtain ⟨w, hwlen, hrun⟩ :=
      supportSelector_reaches_short_nonempty M i E hE hreach
    refine ⟨w, ?_, hrun⟩
    omega
  · rintro ⟨w, _hwlen, hrun⟩
    exact ⟨w, hrun⟩

/-- The sharp finite Case 0 test uses words of length at most 2^m-2.
It is equivalent to the unbounded Case 0 predicate:
the only target omitted from the sharp reachability lemma is empty,
where the desired conclusion is automatic. This is the Case 0
reachability clause of Theorem 36, p. 33:24-30. -/
def CaseZeroBoundedPathsSharp {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin m) (E : Finset (Fin m)),
    ReachesWithin M i E (2 ^ m - 2) →
    (supportSelector M).ClosedState E → E = ∅

/-- The sharp finite Case 0 test is equivalent to the unbounded one.
For a nonempty reachable closed support, the sharpened reachability
bound supplies the short witness; the empty support already satisfies
the Case 0 conclusion. Theorem 36, p. 33:24-30. -/
theorem caseZero_bounded_paths_sharp {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    CaseZero M ↔ CaseZeroBoundedPathsSharp M := by
  constructor
  · intro hcase i E hwithin hclosed
    exact hcase i E ⟨hwithin.choose, hwithin.choose_spec.2⟩ hclosed
  · intro hcase i E hreach hclosed
    by_cases hE : E = ∅
    · exact hE
    · have hnonempty : E.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hE
      have hwithin :=
        (supportReachability_finite_bound_sharp M i E hnonempty).mp hreach
      exact hcase i E hwithin hclosed

end Agafonov

#print axioms Agafonov.supportSelector_step_empty
#print axioms Agafonov.supportReachability_finite_bound_sharp
#print axioms Agafonov.caseZero_bounded_paths_sharp
