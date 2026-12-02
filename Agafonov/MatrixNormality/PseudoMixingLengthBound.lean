import Agafonov.MatrixNormality.PseudoMixingConfiguration
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Ring

/-!
# A finite bound for pseudo-mixing words

Bienvenu, Cifuentes and Gimbert, *Characterizing normality via
automata and random matrix products*, arXiv:2604.12457v1,
Lemma 25 (pp. 19--20) and Theorem 36 (p. 33).

For a fixed support E, the pseudo-mixing configuration records the
current image of E and the current image of every singleton in E.
Its state space is the product of the powerset of Fin m and a function
space from E to that powerset. Its exact cardinality is
2^(m * (E.card + 1)). A shortest path to a terminal configuration
therefore has length at most 2^(m * (E.card + 1)) - 1.

Since E.card <= m, this gives the uniform bound 2^(m * (m + 1)) - 1.
This is 2^(O(m^2)), not the 2^(O(m)) estimate alluded to in the
paper's discussion. This configuration count does not prove that
stronger estimate.

A positive-length path requires a separate statement: a shortest path
may be empty when the initial configuration is already terminal.
Keeping the first letter and shortening only the suffix gives the
positive-length bound 2^(m * (m + 1)).
-/

namespace Agafonov

/-- In a finite deterministic selector, if a state satisfying P is
reachable, it is reachable by a word of length strictly less than the
number of selector states. The proof removes the segment between any
two equal states on a shortest witnessing path. -/
private theorem selector_exists_word_satisfying_short_length
    {α Q : Type*} [Fintype Q]
    (M : Selector α Q) (p : Q) (P : Q → Prop)
    (h : ∃ w : List α, P (M.run p w)) :
    ∃ w : List α, w.length < Fintype.card Q ∧ P (M.run p w) := by
  classical
  let good : ℕ → Prop := fun k =>
    ∃ w : List α, w.length = k ∧ P (M.run p w)
  have hgood : ∃ k, good k := by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.length, w, rfl, hw⟩
  let n : ℕ := Nat.find hgood
  have hmin (k : ℕ) (hk : k < n) : ¬ good k := by
    exact Nat.find_min hgood (by simpa [n] using hk)
  obtain ⟨w, hwlen, hwP⟩ := Nat.find_spec hgood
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
      have hshorter_run : M.run p shorter = M.run p w := by
        dsimp [shorter]
        rw [Selector.run_append]
        rw [hstates]
        rw [← Selector.run_append, List.take_append_drop]
      have htake : (w.take s.val).length = s.val := by
        rw [List.length_take, Nat.min_eq_left hsbound]
      have hdrop : (w.drop t.val).length = w.length - t.val := by
        simp
      have hshorter_len : shorter.length < n := by
        dsimp [shorter]
        rw [List.length_append, htake, hdrop]
        omega
      have hshorter_good : good shorter.length := by
        refine ⟨shorter, rfl, ?_⟩
        rw [hshorter_run]
        exact hwP
      exact (hmin shorter.length hshorter_len) hshorter_good
    · have hsbound : s.val ≤ w.length := by
        rw [hlen]
        exact Nat.le_of_lt_succ s.isLt
      have htbound : t.val ≤ w.length :=
        le_trans (Nat.le_of_lt htslt) hsbound
      let shorter : List α := w.take t.val ++ w.drop s.val
      have hshorter_run : M.run p shorter = M.run p w := by
        dsimp [shorter]
        rw [Selector.run_append]
        rw [← hstates]
        rw [← Selector.run_append, List.take_append_drop]
      have htake : (w.take t.val).length = t.val := by
        rw [List.length_take, Nat.min_eq_left htbound]
      have hdrop : (w.drop s.val).length = w.length - s.val := by
        simp
      have hshorter_len : shorter.length < n := by
        dsimp [shorter]
        rw [List.length_append, htake, hdrop]
        omega
      have hshorter_good : good shorter.length := by
        refine ⟨shorter, rfl, ?_⟩
        rw [hshorter_run]
        exact hwP
      exact (hmin shorter.length hshorter_len) hshorter_good
  have hcard : n + 1 ≤ Fintype.card Q := by
    simpa using Fintype.card_le_of_injective pathState hpath_injective
  have hbound : w.length < Fintype.card Q := by
    rw [hlen]
    omega
  exact ⟨w, hbound, hwP⟩

namespace Selector

/-- In a finite deterministic selector, a reachable state satisfying
P has a witness of length at most card(Q) - 1. -/
theorem exists_word_satisfying_length_le_card_sub_one
    {α Q : Type*} [Fintype Q]
    (M : Selector α Q) (p : Q) (P : Q → Prop)
    (h : ∃ w : List α, P (M.run p w)) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧ P (M.run p w) := by
  obtain ⟨w, hwlen, hwP⟩ :=
    selector_exists_word_satisfying_short_length M p P h
  exact ⟨w, by omega, hwP⟩

/-- If a positive-length word reaches a state satisfying P, a
positive-length witness has length at most card(Q). The first letter
is retained, and the remaining suffix is shortened by the preceding
finite-state bound. -/
theorem exists_positive_word_satisfying_length_le_card
    {α Q : Type*} [Fintype Q]
    (M : Selector α Q) (p : Q) (P : Q → Prop)
    (h : ∃ w : List α, 0 < w.length ∧ P (M.run p w)) :
    ∃ w : List α, 0 < w.length ∧
      w.length ≤ Fintype.card Q ∧ P (M.run p w) := by
  obtain ⟨w, hwpos, hwP⟩ := h
  cases w with
  | nil =>
      simp at hwpos
  | cons a v =>
      have htail : P (M.run (M.step p a) v) := by
        simpa only [Selector.run] using hwP
      obtain ⟨v', hvlen, hvP⟩ :=
        Selector.exists_word_satisfying_length_le_card_sub_one
          M (M.step p a) P ⟨v, htail⟩
      refine ⟨a :: v', by simp, ?_, ?_⟩
      · simp only [List.length_cons]
        have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p⟩
        omega
      · simpa only [Selector.run] using hvP

end Selector

/-- The number of tracked singleton coordinates is exactly E.card. -/
private theorem pseudoMixingConfiguration_singletonIndex_card
    {m : ℕ} (E : Finset (Fin m))
    [Fintype {i : Fin m // i ∈ E}] :
    Fintype.card {i : Fin m // i ∈ E} = E.card :=
  Fintype.card_coe E

/-- Exact cardinality of the finite configuration space: one powerset
coordinate for E and one powerset-valued coordinate for each element
of E. -/
theorem pseudoMixingConfiguration_card_eq
    {m : ℕ} (E : Finset (Fin m)) :
    Fintype.card (PseudoMixingConfiguration E) =
      2 ^ (m * (E.card + 1)) := by
  classical
  letI : Fintype {i : Fin m // i ∈ E} :=
    Fintype.ofFinite {i : Fin m // i ∈ E}
  let e : PseudoMixingConfiguration E ≃
      Finset (Fin m) ×
        ({i : Fin m // i ∈ E} → Finset (Fin m)) :=
    { toFun := fun c => (c.supportImage, c.singletonImages)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := by
        intro c
        cases c
        rfl
      right_inv := by
        intro p
        cases p
        rfl }
  calc
    Fintype.card (PseudoMixingConfiguration E) =
        Fintype.card
          (Finset (Fin m) ×
            ({i : Fin m // i ∈ E} → Finset (Fin m))) :=
      Fintype.card_congr e
    _ = Fintype.card (Finset (Fin m)) *
          Fintype.card ({i : Fin m // i ∈ E} → Finset (Fin m)) :=
      Fintype.card_prod _ _
    _ = 2 ^ m * (2 ^ m) ^ E.card := by
      simp only [Fintype.card_finset, Fintype.card_fun,
        pseudoMixingConfiguration_singletonIndex_card, Fintype.card_fin]
    _ = 2 ^ (m * (E.card + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring

/-- The configuration cardinality is bounded by the exact count
2^(m * (E.card + 1)). -/
theorem pseudoMixingConfiguration_card_le
    {m : ℕ} (E : Finset (Fin m)) :
    Fintype.card (PseudoMixingConfiguration E) ≤
      2 ^ (m * (E.card + 1)) :=
  le_of_eq (pseudoMixingConfiguration_card_eq E)

/-- A list-word pseudo-mixer can be shortened to length at most
2^(m * (m + 1)) - 1. The bound follows from the exact cardinality of
the finite pseudo-mixing configuration space. -/
theorem pseudoMixing_short_word
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (w : List (Fin q))
    (hw : ListPseudoMixes M E w) :
    ∃ w' : List (Fin q),
      ListPseudoMixes M E w' ∧
        w'.length ≤ 2 ^ (m * (m + 1)) - 1 := by
  classical
  have hterminal :
      ∃ z : List (Fin q),
        PseudoMixingTerminal E
          ((pseudoMixingConfigurationSelector M E).run
            (pseudoMixingConfigurationInitial E) z) :=
    ⟨w, (pseudoMixingConfiguration_path_iff_listPseudoMixes M E w).2 hw⟩
  obtain ⟨z, hzlen, hzterminal⟩ :=
    Selector.exists_word_satisfying_length_le_card_sub_one
      (pseudoMixingConfigurationSelector M E)
      (pseudoMixingConfigurationInitial E)
      (PseudoMixingTerminal E)
      hterminal
  have hEcard : E.card ≤ m := by
    calc
      E.card ≤ Finset.univ.card := Finset.card_le_univ E
      _ = m := by simp
  have hexponent :
      m * (E.card + 1) ≤ m * (m + 1) :=
    Nat.mul_le_mul_left m (Nat.add_le_add_right hEcard 1)
  have hpower :
      2 ^ (m * (E.card + 1)) ≤ 2 ^ (m * (m + 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexponent
  have hbound :
      z.length ≤ 2 ^ (m * (m + 1)) - 1 := by
    calc
      z.length ≤
          Fintype.card (PseudoMixingConfiguration E) - 1 := hzlen
      _ = 2 ^ (m * (E.card + 1)) - 1 := by
        rw [pseudoMixingConfiguration_card_eq]
      _ ≤ 2 ^ (m * (m + 1)) - 1 :=
        Nat.sub_le_sub_right hpower 1
  exact ⟨z,
    (pseudoMixingConfiguration_path_iff_listPseudoMixes M E z).mp
      hzterminal,
    hbound⟩

/-- A positive-length pseudo-mixer can be shortened without losing
positive length. The first letter is retained, so the resulting bound
is 2^(m * (m + 1)), rather than 2^(m * (m + 1)) - 1. -/
theorem pseudoMixing_short_positive_word
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (h : ∃ w : List (Fin q),
      0 < w.length ∧ ListPseudoMixes M E w) :
    ∃ w' : List (Fin q),
      0 < w'.length ∧
        ListPseudoMixes M E w' ∧
          w'.length ≤ 2 ^ (m * (m + 1)) := by
  classical
  have hterminal :
      ∃ z : List (Fin q),
        0 < z.length ∧
        PseudoMixingTerminal E
          ((pseudoMixingConfigurationSelector M E).run
            (pseudoMixingConfigurationInitial E) z) := by
    obtain ⟨w, hwpos, hw⟩ := h
    exact ⟨w, hwpos,
      (pseudoMixingConfiguration_path_iff_listPseudoMixes M E w).2 hw⟩
  obtain ⟨z, hzpos, hzlen, hzterminal⟩ :=
    Selector.exists_positive_word_satisfying_length_le_card
      (pseudoMixingConfigurationSelector M E)
      (pseudoMixingConfigurationInitial E)
      (PseudoMixingTerminal E)
      hterminal
  have hEcard : E.card ≤ m := by
    calc
      E.card ≤ Finset.univ.card := Finset.card_le_univ E
      _ = m := by simp
  have hexponent :
      m * (E.card + 1) ≤ m * (m + 1) :=
    Nat.mul_le_mul_left m (Nat.add_le_add_right hEcard 1)
  have hpower :
      2 ^ (m * (E.card + 1)) ≤ 2 ^ (m * (m + 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexponent
  have hbound :
      z.length ≤ 2 ^ (m * (m + 1)) := by
    calc
      z.length ≤ Fintype.card (PseudoMixingConfiguration E) := hzlen
      _ = 2 ^ (m * (E.card + 1)) :=
        pseudoMixingConfiguration_card_eq E
      _ ≤ 2 ^ (m * (m + 1)) := hpower
  exact ⟨z, hzpos,
    (pseudoMixingConfiguration_path_iff_listPseudoMixes M E z).mp
      hzterminal,
    hbound⟩

/-- Under the non-null bottom-component hypotheses of Lemma 25, the
positive pseudo-mixer selected by the existing construction can be
replaced by one with the explicit configuration-count bound. -/
theorem caseTwo_choosePositivePseudoMixer_short_word
    {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ E : Finset (Fin m), E.Nonempty ∧
      (supportSelector M).ClosedState E ∧
      ∃ w : List (Fin q),
        0 < w.length ∧
        ListPseudoMixes M E w ∧
        w.length ≤ 2 ^ (m * (m + 1)) := by
  obtain ⟨E, hE, hClosed, w, hwpos, _hpath, hterminal⟩ :=
    caseTwo_choosePositivePseudoMixer_path hq M hM hstar hnon
  have hw : ListPseudoMixes M E w :=
    (pseudoMixingConfiguration_path_iff_listPseudoMixes M E w).mp
      hterminal
  obtain ⟨w', hwpos', hw', hwlen'⟩ :=
    pseudoMixing_short_positive_word M E ⟨w, hwpos, hw⟩
  exact ⟨E, hE, hClosed, w', hwpos', hw', hwlen'⟩

end Agafonov

#print axioms Agafonov.Selector.exists_word_satisfying_length_le_card_sub_one
#print axioms Agafonov.Selector.exists_positive_word_satisfying_length_le_card
#print axioms Agafonov.pseudoMixingConfiguration_card_eq
#print axioms Agafonov.pseudoMixingConfiguration_card_le
#print axioms Agafonov.pseudoMixing_short_word
#print axioms Agafonov.pseudoMixing_short_positive_word
#print axioms Agafonov.caseTwo_choosePositivePseudoMixer_short_word
