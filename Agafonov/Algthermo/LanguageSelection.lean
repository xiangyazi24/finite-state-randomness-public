import Agafonov.Algthermo.SelectionRanks
import Agafonov.NormalityDimension
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Field

/-!
# Observation betting and finite-window capital

A betting state observes the virtual observation tuple only after placing
its wager. A finite window combines a constant account with accounts
started at each possible offset from each active betting state. The
window potential is rational, fair, positive and dominates the actual
capital increment. Right quotients give the exact selected-capital lift.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators Classical

noncomputable section

/-- Betting on the leader, with the state updated by a complete observation. -/
structure ObservationBets (b k : ℕ) (Q : Type) where
  start : Q
  next : Q → View b k → Q
  multiplier : Q → Fin b → ℚ
  positive : ∀ q a, 0 < multiplier q a
  fair : ∀ q, (∑ a, multiplier q a) = (b : ℚ)

namespace ObservationBets

variable {b k : ℕ} {Q : Type}

/-- The rational capital of a virtual run, starting from a specified state. -/
def virtualCapital (R : ObservationBets b k Q) : Q → List (View b k) → ℚ
  | _, [] => 1
  | q, v :: w => R.multiplier q v.2 * virtualCapital R (R.next q v) w

/-- Virtual capital uses the pre-read state for the appended wager. -/
theorem virtualCapital_snoc (R : ObservationBets b k Q)
    (q : Q) (w : List (View b k)) (v : View b k) :
    R.virtualCapital q (w ++ [v]) =
      R.virtualCapital q w * R.multiplier (w.foldl R.next q) v.2 := by
  induction w generalizing q with
  | nil => simp [virtualCapital]
  | cons a w ih =>
      change R.multiplier q a.2 * R.virtualCapital (R.next q a) (w ++ [v]) =
        (R.multiplier q a.2 * R.virtualCapital (R.next q a) w) *
          R.multiplier (w.foldl R.next (R.next q a)) v.2
      rw [ih, mul_assoc]

/-- Positive multipliers give positive capital on every finite history. -/
theorem virtualCapital_pos (R : ObservationBets b k Q)
    (q : Q) (w : List (View b k)) : 0 < R.virtualCapital q w := by
  induction w generalizing q with
  | nil => exact zero_lt_one
  | cons v w ih => exact mul_pos (R.positive q v.2) (ih (R.next q v))

/-- A finite virtual run remains fair for arbitrary hypothetical tail
observations at the last step. -/
theorem virtualCapital_fair_snoc (R : ObservationBets b k Q)
    (q : Q) (w : List (View b k)) (obs : Fin b → Fin k → Fin b) :
    (∑ a : Fin b, R.virtualCapital q (w ++ [(obs a, a)])) =
      (b : ℚ) * R.virtualCapital q w := by
  calc
    _ = ∑ a : Fin b,
        R.virtualCapital q w * R.multiplier (w.foldl R.next q) a := by
      apply Finset.sum_congr rfl
      intro a _
      exact R.virtualCapital_snoc q w (obs a, a)
    _ = R.virtualCapital q w * (b : ℚ) := by
      rw [← Finset.mul_sum, R.fair]
    _ = _ := mul_comm _ _

/-- The family of accounts started at one offset has a fair extension. -/
private theorem windowFamily_fair (R : ObservationBets b k Q)
    (B : Finset Q) (w : List (View b k)) (obs : Fin b → Fin k → Fin b) :
    (∑ a : Fin b, ∑ q ∈ B, R.virtualCapital q (w ++ [(obs a, a)])) =
      (b : ℚ) * (∑ q ∈ B, R.virtualCapital q w) := by
  classical
  calc
    _ = ∑ q ∈ B, ∑ a : Fin b,
        R.virtualCapital q (w ++ [(obs a, a)]) := Finset.sum_comm
    _ = ∑ q ∈ B, (b : ℚ) * R.virtualCapital q w := by
      apply Finset.sum_congr rfl
      intro q _
      exact R.virtualCapital_fair_snoc q w obs
    _ = _ := (Finset.mul_sum ..).symm

/-- The last tail tuple cannot affect a wager that has already been placed. -/
private theorem windowFamily_last (R : ObservationBets b k Q)
    (B : Finset Q) (w : List (View b k)) (u v : Fin k → Fin b) (a : Fin b) :
    (∑ q ∈ B, R.virtualCapital q (w ++ [(u, a)])) =
      ∑ q ∈ B, R.virtualCapital q (w ++ [(v, a)]) := by
  apply Finset.sum_congr rfl
  intro q _
  rw [virtualCapital_snoc, virtualCapital_snoc]

/-- A constant account plus one family for each of the first m offsets.
The unstarted accounts still have capital one since the tail of the
empty observation list is empty. -/
def windowPotential (R : ObservationBets b k Q) (B : Finset Q) :
    ℕ → List (View b k) → ℚ
  | 0, _ => 1
  | m + 1, w =>
      (∑ q ∈ B, R.virtualCapital q w) + windowPotential R B m w.tail

/-- The initial potential counts all accounts including the constant account. -/
theorem windowPotential_nil (R : ObservationBets b k Q) (B : Finset Q)
    (m : ℕ) : R.windowPotential B m [] = 1 + (m : ℚ) * (B.card : ℚ) := by
  induction m with
  | zero => simp [windowPotential]
  | succ m ih =>
      change (∑ q ∈ B, R.virtualCapital q []) + R.windowPotential B m [] =
        1 + ((m + 1 : ℕ) : ℚ) * (B.card : ℚ)
      have hsum : (∑ q ∈ B, R.virtualCapital q []) = (B.card : ℚ) := by
        simp [virtualCapital]
      rw [hsum, ih, Nat.cast_succ]
      ring

/-- The constant account ensures a uniform positive floor. -/
theorem one_le_windowPotential (R : ObservationBets b k Q)
    (B : Finset Q) (m : ℕ) (w : List (View b k)) :
    1 ≤ R.windowPotential B m w := by
  induction m generalizing w with
  | zero => exact le_rfl
  | succ m ih =>
      change 1 ≤ (∑ q ∈ B, R.virtualCapital q w) + R.windowPotential B m w.tail
      have hs : 0 ≤ ∑ q ∈ B, R.virtualCapital q w :=
        Finset.sum_nonneg (fun q _ => (R.virtualCapital_pos q w).le)
      calc
        1 ≤ R.windowPotential B m w.tail := ih _
        _ = 0 + R.windowPotential B m w.tail := (zero_add _).symm
        _ ≤ _ := add_le_add hs le_rfl

private theorem sum_const_letters (c : ℚ) :
    (∑ _a : Fin b, c) = (b : ℚ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The whole window potential is fair, also when some accounts have
not yet started. -/
theorem windowPotential_fair (R : ObservationBets b k Q)
    (B : Finset Q) (m : ℕ) (w : List (View b k))
    (obs : Fin b → Fin k → Fin b) :
    (∑ a : Fin b, R.windowPotential B m (w ++ [(obs a, a)])) =
      (b : ℚ) * R.windowPotential B m w := by
  induction m generalizing w with
  | zero =>
      change (∑ _a : Fin b, (1 : ℚ)) = (b : ℚ) * 1
      exact sum_const_letters 1
  | succ m ih =>
      cases w with
      | nil =>
          change (∑ a : Fin b,
              ((∑ q ∈ B, R.virtualCapital q ([] ++ [(obs a, a)])) +
                R.windowPotential B m [])) =
            (b : ℚ) * ((∑ q ∈ B, R.virtualCapital q []) +
              R.windowPotential B m [])
          rw [Finset.sum_add_distrib, windowFamily_fair R B [] obs,
            sum_const_letters, mul_add]
      | cons v w =>
          change (∑ a : Fin b,
              ((∑ q ∈ B, R.virtualCapital q ((v :: w) ++ [(obs a, a)])) +
                R.windowPotential B m (w ++ [(obs a, a)]))) =
            (b : ℚ) * ((∑ q ∈ B, R.virtualCapital q (v :: w)) +
              R.windowPotential B m w)
          rw [Finset.sum_add_distrib, windowFamily_fair R B (v :: w) obs,
            ih w, mul_add]

/-- Only the leader letter, not the last tail observation, determines
the extension of the potential at the time of a wager. -/
theorem windowPotential_last (R : ObservationBets b k Q)
    (B : Finset Q) (m : ℕ) (w : List (View b k))
    (u v : Fin k → Fin b) (a : Fin b) :
    R.windowPotential B m (w ++ [(u, a)]) =
      R.windowPotential B m (w ++ [(v, a)]) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
      cases w with
      | nil =>
          change (∑ q ∈ B, R.virtualCapital q ([] ++ [(u, a)])) +
              R.windowPotential B m [] =
            (∑ q ∈ B, R.virtualCapital q ([] ++ [(v, a)])) +
              R.windowPotential B m []
          rw [windowFamily_last R B [] u v a]
      | cons z w =>
          change (∑ q ∈ B, R.virtualCapital q ((z :: w) ++ [(u, a)])) +
              R.windowPotential B m (w ++ [(u, a)]) =
            (∑ q ∈ B, R.virtualCapital q ((z :: w) ++ [(v, a)])) +
              R.windowPotential B m (w ++ [(v, a)])
          rw [windowFamily_last R B (z :: w) u v a, ih]

/-- A virtual run is dominated by the window potential if its nonuniform
wagers are confined to the active set. A run beginning outside the set
has unit factors until its first active state. -/
theorem virtualCapital_le_windowPotential (R : ObservationBets b k Q)
    (B : Finset Q) (hout : ∀ q ∉ B, ∀ a, R.multiplier q a = 1)
    (m : ℕ) (w : List (View b k)) (hw : w.length ≤ m) (q : Q) :
    R.virtualCapital q w ≤ R.windowPotential B m w := by
  classical
  induction m generalizing w q with
  | zero =>
      cases w with
      | nil => exact le_rfl
      | cons v w => simp at hw
  | succ m ih =>
      cases w with
      | nil => exact R.one_le_windowPotential B (m + 1) []
      | cons v w =>
          have hw' : w.length ≤ m := by simpa using hw
          have hs : 0 ≤ ∑ r ∈ B, R.virtualCapital r (v :: w) :=
            Finset.sum_nonneg (fun r _ => (R.virtualCapital_pos r _).le)
          change R.virtualCapital q (v :: w) ≤
            (∑ r ∈ B, R.virtualCapital r (v :: w)) + R.windowPotential B m w
          by_cases hq : q ∈ B
          · calc
              R.virtualCapital q (v :: w) ≤
                  ∑ r ∈ B, R.virtualCapital r (v :: w) :=
                Finset.single_le_sum (fun r _ => (R.virtualCapital_pos r _).le) hq
              _ = (∑ r ∈ B, R.virtualCapital r (v :: w)) + 0 :=
                (add_zero _).symm
              _ ≤ _ := add_le_add le_rfl
                (zero_le_one.trans (R.one_le_windowPotential B m w))
          · change R.multiplier q v.2 * R.virtualCapital (R.next q v) w ≤ _
            rw [hout q hq v.2, one_mul]
            calc
              R.virtualCapital (R.next q v) w ≤ R.windowPotential B m w :=
                ih w hw' (R.next q v)
              _ = 0 + R.windowPotential B m w := (zero_add _).symm
              _ ≤ _ := add_le_add hs le_rfl

/-- The rational pre-read wager obtained from the window potential. -/
def windowWager (R : ObservationBets b k Q) (B : Finset Q)
    (m : ℕ) (w : List (View b k)) (a : Fin b) : ℚ :=
  R.windowPotential B m (w ++ [(fun _ => a, a)]) /
    ((b : ℚ) * R.windowPotential B m w)

/-- Every window wager is strictly positive. -/
theorem windowWager_pos (R : ObservationBets b k Q)
    (hb : 0 < b) (B : Finset Q) (m : ℕ) (w : List (View b k)) (a : Fin b) :
    0 < R.windowWager B m w a := by
  unfold windowWager
  exact div_pos
    (zero_lt_one.trans_le (R.one_le_windowPotential B m _))
    (mul_pos (Nat.cast_pos.mpr hb)
      (zero_lt_one.trans_le (R.one_le_windowPotential B m w)))

/-- The normalized rational window wager sums to one. -/
theorem windowWager_sum (R : ObservationBets b k Q)
    (hb : 0 < b) (B : Finset Q) (m : ℕ) (w : List (View b k)) :
    (∑ a : Fin b, R.windowWager B m w a) = 1 := by
  unfold windowWager
  rw [← Finset.sum_div, windowPotential_fair]
  exact div_self (ne_of_gt (mul_pos (Nat.cast_pos.mpr hb)
    (zero_lt_one.trans_le (R.one_le_windowPotential B m w))))

end ObservationBets

/-- Only right quotients reached by finite histories are needed. -/
abbrev LanguageQuotient {b k : ℕ} (L : Set (List (View b k))) :=
  Set.range (residual L)

/-- A history represents an element of the reachable right-quotient space. -/
def historyQuotient {b k : ℕ} (L : Set (List (View b k)))
    (w : List (View b k)) : LanguageQuotient L :=
  ⟨residual L w, ⟨w, rfl⟩⟩

/-- Advancing a right quotient by an observation stays in the reachable space. -/
def quotientStep {b k : ℕ} (L : Set (List (View b k)))
    (s : LanguageQuotient L) (v : View b k) : LanguageQuotient L :=
  ⟨residual s.val [v], by
    obtain ⟨w, hw⟩ := s.property
    refine ⟨w ++ [v], ?_⟩
    rw [rightQuotient_append, hw]⟩

/-- The quotient transition agrees with extending a history. -/
theorem quotientStep_history {b k : ℕ} (L : Set (List (View b k)))
    (w : List (View b k)) (v : View b k) :
    quotientStep L (historyQuotient L w) v = historyQuotient L (w ++ [v]) := by
  apply Subtype.ext
  exact (rightQuotient_append L w [v]).symm

/-- The reachable language quotient is countable even when the language
has infinitely many rejecting right quotients. -/
theorem languageQuotient_countable {b k : ℕ} (L : Set (List (View b k))) :
    Countable (LanguageQuotient L) :=
  (Set.countable_range (residual L)).to_subtype

/-- Acceptance of a right quotient is tested by the empty continuation. -/
private theorem quotientAccepts_history {b k : ℕ}
    (L : Set (List (View b k))) (w : List (View b k)) :
    [] ∈ (historyQuotient L w).val ↔ w ∈ L :=
  rightQuotient_nil_mem L w

/-- Exactly the accepting right quotients form a finite set. -/
theorem acceptingQuotients_finite {b k : ℕ} (L : Set (List (View b k)))
    (hL : FiniteAccepting L) :
    {s : LanguageQuotient L | [] ∈ s.val}.Finite := by
  classical
  let F : Set (LanguageQuotient L) := {s | [] ∈ s.val}
  have hsub : (Subtype.val '' F) ⊆ residual L '' L := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨w, hw⟩ := s.property
    refine ⟨w, ?_, hw⟩
    apply (rightQuotient_nil_mem L w).1
    rw [hw]
    exact hs
  change (residual L '' L).Finite at hL
  exact (hL.subset hsub).of_finite_image Subtype.val_injective.injOn

/-- The output gambler changes its state only on accepted observations.
The right quotient itself advances on every observation. -/
def selectionBets {b k r : ℕ} (hb : 2 ≤ b)
    (L : Set (List (View b k)))
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ s a, 0 < H.bet s a) :
    ObservationBets b k (LanguageQuotient L × Fin r) where
  start := (historyQuotient L [], H.start)
  next s v :=
    (quotientStep L s.1 v,
      if [] ∈ s.1.val then (H.step s.2 Fin.elim0 v.2).1 else s.2)
  multiplier s a := if [] ∈ s.1.val then (b : ℚ) * H.bet s.2 a else 1
  positive := by
    intro s a
    split_ifs
    · exact mul_pos (Nat.cast_pos.mpr (by omega : 0 < b)) (hpos s.2 a)
    · exact zero_lt_one
  fair := by
    intro s
    by_cases hs : [] ∈ s.1.val
    · simp only [if_pos hs]
      rw [← Finset.mul_sum, H.bet_sum, mul_one]
    · simp only [if_neg hs]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The lifted betting computation has a finite active set, without
any finiteness assumption on the rejecting right quotients. -/
theorem selectionBets_finite_active {b k r : ℕ} (hb : 2 ≤ b)
    (L : Set (List (View b k))) (hL : FiniteAccepting L)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ s a, 0 < H.bet s a) :
    ∃ B : Finset (LanguageQuotient L × Fin r),
      ∀ s ∉ B, ∀ a, (selectionBets hb L H hpos).multiplier s a = 1 := by
  classical
  let F := (acceptingQuotients_finite L hL).toFinset
  refine ⟨F.product Finset.univ, ?_⟩
  intro s hs a
  have hreject : ¬ [] ∈ s.1.val := by
    intro ha
    apply hs
    apply Finset.mem_product.mpr
    exact ⟨(Set.Finite.mem_toFinset _).2 ha, Finset.mem_univ _⟩
  change (if [] ∈ s.1.val then (b : ℚ) * H.bet s.2 a else 1) = 1
  exact if_neg hreject

/-- An adaptive one-head gambler's finite state after appending a letter
uses the unique empty tuple of trailing-head observations. -/
private theorem oneHeadState_snoc {b r : ℕ}
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (w : List (Fin b)) (a : Fin b) :
    H.finiteBetState (w ++ [a]) = (H.step (H.finiteBetState w) Fin.elim0 a).1 := by
  unfold AdaptiveMultiheadGambler.finiteBetState
  rw [AdaptiveMultiheadGambler.wordTrace_snoc]
  change (H.step (H.wordTrace w).state
    (fun i => AdaptiveMultiheadGambler.observe (H.wordTrace w).consumed a
      ((H.wordTrace w).pos i)) a).1 =
    (H.step (H.wordTrace w).state Fin.elim0 a).1
  have he : (fun i : Fin 0 =>
      AdaptiveMultiheadGambler.observe (H.wordTrace w).consumed a
        ((H.wordTrace w).pos i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [he]

/-- The lifted state after a physical history is the current right quotient
and the output gambler's state on precisely the retained word. -/
theorem selectionBets_state {b q k r : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) (x : ℕ → Fin b)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ s a, 0 < H.bet s a) (n : ℕ) :
    (history G x n).foldl (selectionBets hb L H hpos).next
        (selectionBets hb L H hpos).start =
      (historyQuotient L (history G x n),
        H.finiteBetState (selectedWord x (fun t => history G x t ∈ L) n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [history_succ, List.foldl_append, ih]
      apply Prod.ext
      · exact quotientStep_history L (history G x n)
          (fun i => x (G.position x n i), x n)
      · change (if [] ∈ residual L (history G x n) then
            (H.step (H.finiteBetState (selectedWord x
              (fun t => history G x t ∈ L) n)) Fin.elim0 (x n)).1
          else H.finiteBetState (selectedWord x
            (fun t => history G x t ∈ L) n)) =
          H.finiteBetState (selectedWord x (fun t => history G x t ∈ L) (n + 1))
        rw [selectedWord_succ]
        by_cases hp : history G x n ∈ L
        · have ha : [] ∈ residual L (history G x n) :=
            (rightQuotient_nil_mem L _).2 hp
          rw [if_pos ha, if_pos hp, oneHeadState_snoc]
        · have ha : ¬ [] ∈ residual L (history G x n) :=
            fun hh => hp ((rightQuotient_nil_mem L _).1 hh)
          rw [if_neg ha, if_neg hp, List.append_nil]

/-- The exact capital identity at physical time, prior to changing
the clock to output rank. -/
theorem selectionBets_capital_word {b q k r : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) (x : ℕ → Fin b)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ s a, 0 < H.bet s a) (n : ℕ) :
    ((selectionBets hb L H hpos).virtualCapital
        (selectionBets hb L H hpos).start (history G x n) : ℝ) =
      H.finiteNormalizedCapital (selectedWord x (fun t => history G x t ∈ L) n) := by
  induction n with
  | zero =>
      change ((1 : ℚ) : ℝ) = H.finiteNormalizedCapital []
      rw [H.finiteNormalizedCapital_nil]
      exact Rat.cast_one
  | succ n ih =>
      rw [history_succ, ObservationBets.virtualCapital_snoc,
        selectionBets_state, Rat.cast_mul, ih, selectedWord_succ]
      by_cases hp : history G x n ∈ L
      · have ha : [] ∈ residual L (history G x n) :=
          (rightQuotient_nil_mem L _).2 hp
        rw [if_pos hp, H.finiteNormalizedCapital_snoc]
        change _ * ((if [] ∈ residual L (history G x n) then
          (b : ℚ) * H.bet (H.finiteBetState (selectedWord x
            (fun t => history G x t ∈ L) n)) (x n) else 1 : ℚ) : ℝ) = _
        rw [if_pos ha, Rat.cast_mul, Rat.cast_natCast]
        unfold AdaptiveMultiheadGambler.factor
        rw [Fintype.card_fin]
      · have ha : ¬ [] ∈ residual L (history G x n) :=
          fun hh => hp ((rightQuotient_nil_mem L _).1 hh)
        rw [if_neg hp, List.append_nil]
        change _ * ((if [] ∈ residual L (history G x n) then
          (b : ℚ) * H.bet (H.finiteBetState (selectedWord x
            (fun t => history G x t ∈ L) n)) (x n) else 1 : ℚ) : ℝ) = _
        rw [if_neg ha, Rat.cast_one, mul_one]

/-- The lifted capital is precisely the output capital at retained rank. -/
theorem selectionBets_capital {b q k r : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) (x : ℕ → Fin b)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ s a, 0 < H.bet s a) (n : ℕ) :
    ((selectionBets hb L H hpos).virtualCapital
        (selectionBets hb L H hpos).start (history G x n) : ℝ) =
      H.finiteNormalizedCapital
        (prefixList (output x (fun t => history G x t ∈ L))
          (retained (fun t => history G x t ∈ L) n)) := by
  rw [selectionBets_capital_word, selectedWord_eq_output]

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.ObservationBets.virtualCapital_snoc
#print axioms Agafonov.Algthermo.ObservationBets.virtualCapital_pos
#print axioms Agafonov.Algthermo.ObservationBets.virtualCapital_fair_snoc
#print axioms Agafonov.Algthermo.ObservationBets.windowPotential_nil
#print axioms Agafonov.Algthermo.ObservationBets.one_le_windowPotential
#print axioms Agafonov.Algthermo.ObservationBets.windowPotential_fair
#print axioms Agafonov.Algthermo.ObservationBets.windowPotential_last
#print axioms Agafonov.Algthermo.ObservationBets.virtualCapital_le_windowPotential
#print axioms Agafonov.Algthermo.ObservationBets.windowWager_pos
#print axioms Agafonov.Algthermo.ObservationBets.windowWager_sum
#print axioms Agafonov.Algthermo.quotientStep_history
#print axioms Agafonov.Algthermo.languageQuotient_countable
#print axioms Agafonov.Algthermo.acceptingQuotients_finite
#print axioms Agafonov.Algthermo.selectionBets_finite_active
#print axioms Agafonov.Algthermo.selectionBets_state
#print axioms Agafonov.Algthermo.selectionBets_capital_word
#print axioms Agafonov.Algthermo.selectionBets_capital
