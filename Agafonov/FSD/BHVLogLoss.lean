import Agafonov.FSD.StatementsBHV
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Ring

/-!
# Finite log loss and word probabilities

Bourke, Hitchcock and Vinodchandran (2005), Section 2.1. The logarithmic
loss is the surprisal of the probability assigned to a finite word.
A zero assigned probability has infinite loss.
-/

namespace Agafonov.FSD.BHV

open scoped BigOperators ENNReal

noncomputable section

private def surprisal (p : ℝ) : ℝ≥0∞ :=
  if p = 0 then ∞ else ENNReal.ofReal (-Real.logb 2 p)

private theorem surprisal_mul {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    surprisal (p * q) = surprisal p + surprisal q := by
  by_cases hpz : p = 0
  · simp [hpz, surprisal]
  by_cases hqz : q = 0
  · simp [hqz, surprisal]
  have hlogp : 0 ≤ -Real.logb 2 p :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hp hp')
  have hlogq : 0 ≤ -Real.logb 2 q :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hq hq')
  simp only [surprisal, if_neg hpz, if_neg hqz, if_neg (mul_ne_zero hpz hqz),
    Real.logb_mul hpz hqz, neg_add, ENNReal.ofReal_add hlogp hlogq]

/-- A predictor's probabilities belong to the unit interval (Section 2.1). -/
theorem Predictor.prob_mem (P : Predictor) (w : Word) (b : Bool) :
    0 ≤ P.prob w b ∧ P.prob w b ≤ 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr (P.leOne w), sub_le_self _ (P.nonneg w)⟩
  · exact ⟨P.nonneg w, P.leOne w⟩

/-- Conditioning a predictor on a known finite history shifts all future
wagers by that history (Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
def Predictor.after (P : Predictor) (u : Word) : Predictor where
  probTrue w := P.probTrue (u ++ w)
  nonneg w := P.nonneg (u ++ w)
  leOne w := P.leOne (u ++ w)

private theorem Predictor.after_prob (P : Predictor) (u w : Word) (b : Bool) :
    (P.after u).prob w b = P.prob (u ++ w) b := rfl

private theorem Predictor.after_append (P : Predictor) (u v : Word) :
    (P.after u).after v = P.after (u ++ v) := by
  cases P
  simp only [Predictor.after, List.append_assoc]

private theorem Predictor.logLoss_cons (P : Predictor) (b : Bool) (w : Word) :
    P.logLoss (b :: w) = surprisal (P.prob [] b) + (P.after [b]).logLoss w := by
  change (∑ i : Fin (w.length + 1),
      surprisal (P.prob ((b :: w).take i.val) ((b :: w).get i))) =
    surprisal (P.prob [] b) + (P.after [b]).logLoss w
  rw [Fin.sum_univ_succ]
  simp only [surprisal, Fin.val_zero, List.take_zero, List.get_eq_getElem,
    List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ,
    Predictor.after_prob, List.singleton_append, Predictor.logLoss]

/-- Word loss adds across a prefix and its extension, using conditional
wagers on the extension (Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
theorem Predictor.logLoss_append (P : Predictor) (u v : Word) :
    P.logLoss (u ++ v) = P.logLoss u + (P.after u).logLoss v := by
  induction u generalizing P with
  | nil =>
    have he : P.after [] = P := by cases P; rfl
    rw [List.nil_append, he]
    simp [Predictor.logLoss]
  | cons b u ih =>
    simp only [List.cons_append, Predictor.logLoss_cons, ih, add_assoc,
      Predictor.after_append, List.nil_append]

/-- The word probability induced by successive conditional wagers
(Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
def Predictor.wordProbability (P : Predictor) (w : Word) : ℝ :=
  ∏ i : Fin w.length, P.prob (w.take i.val) (w.get i)

private theorem Predictor.wordProbability_cons (P : Predictor) (b : Bool) (w : Word) :
    P.wordProbability (b :: w) = P.prob [] b * (P.after [b]).wordProbability w := by
  change (∏ i : Fin (w.length + 1), P.prob ((b :: w).take i.val) ((b :: w).get i)) =
    P.prob [] b * (P.after [b]).wordProbability w
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, List.take_zero, List.get_eq_getElem, List.getElem_cons_zero,
    Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ, Predictor.after_prob,
    List.singleton_append, Predictor.wordProbability]

/-- A predictor assigns every finite word a probability in the unit interval (Section 2.1). -/
theorem Predictor.wordProbability_mem (P : Predictor) (w : Word) :
    0 ≤ P.wordProbability w ∧ P.wordProbability w ≤ 1 := by
  induction w generalizing P with
  | nil => simp [Predictor.wordProbability]
  | cons b w ih =>
    rw [Predictor.wordProbability_cons]
    have h := P.prob_mem [] b
    have hw := ih (P.after [b])
    refine ⟨mul_nonneg h.1 hw.1, ?_⟩
    calc
      _ ≤ 1 * (P.after [b]).wordProbability w := mul_le_mul_of_nonneg_right h.2 hw.1
      _ ≤ 1 := by simpa only [one_mul] using hw.2

/-- Log loss is minus base-two log probability, with an infinite charge
when the assigned word probability is zero (Section 2.1). -/
theorem Predictor.logLoss_eq_wordProbability (P : Predictor) (w : Word) :
    P.logLoss w = if P.wordProbability w = 0 then ∞
      else ENNReal.ofReal (-Real.logb 2 (P.wordProbability w)) := by
  change P.logLoss w = surprisal (P.wordProbability w)
  induction w generalizing P with
  | nil => simp [Predictor.logLoss, Predictor.wordProbability, surprisal]
  | cons b w ih =>
    rw [Predictor.logLoss_cons, Predictor.wordProbability_cons, ih]
    have hp := P.prob_mem [] b
    have hq := (P.after [b]).wordProbability_mem w
    exact (surprisal_mul hp.1 hp.2 hq.1 hq.2).symm

/-- A finite predictor can be restarted at the state reached by a given
word (Bourke, Hitchcock and Vinodchandran, 2005, Proposition 2.1). -/
def FinitePredictor.after (G : FinitePredictor) (u : Word) : FinitePredictor where
  machine := { G.machine with start := u.foldl G.machine.step G.machine.start }
  nonneg := G.nonneg
  leOne := G.leOne

/-- Restarting the finite control gives the history-conditioned predictor
(Bourke, Hitchcock and Vinodchandran, 2005, Proposition 2.1). -/
theorem FinitePredictor.after_predictor (G : FinitePredictor) (u : Word) :
    (G.after u).predictor = G.predictor.after u := by
  simp only [FinitePredictor.after, FinitePredictor.predictor, Predictor.after,
    Readout.eval, List.foldl_append]

private theorem uniform_wager_bounds {Q : Type} (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (q : Q) (a : Fin 2) :
    0 ≤ G.wager q a ∧ G.wager q a ≤ 1 := by
  have h0 (b : Fin 2) : 0 ≤ G.wager q b :=
    mul_nonneg ((LetterDistribution.uniform 2 (by decide)).nonneg b) (G.factor_nonneg q b)
  have hsum : ∑ b : Fin 2, G.wager q b = 1 := G.fair q
  exact ⟨h0 a, hsum ▸ Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ a)⟩

/-- A uniform binary gambler with rational wagers induces a rational
finite predictor (Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
def FinitePredictor.ofWeightedGambler {Q : Type} [Fintype Q]
    (G : WeightedGambler (LetterDistribution.uniform 2 (by decide)) Q)
    (hG : G.RationalWagers) : FinitePredictor where
  machine :=
    { states := Fintype.card Q
      start := Fintype.equivFin Q G.start
      step := fun q b => Fintype.equivFin Q (G.step ((Fintype.equivFin Q).symm q) (encodeBit b))
      label := fun q => Classical.choose (hG ((Fintype.equivFin Q).symm q) 1) }
  nonneg q := by
    rw [Classical.choose_spec (hG ((Fintype.equivFin Q).symm q) 1)]
    exact (uniform_wager_bounds G _ _).1
  leOne q := by
    rw [Classical.choose_spec (hG ((Fintype.equivFin Q).symm q) 1)]
    exact (uniform_wager_bounds G _ _).2

private def atControl (G : FinitePredictor) (q : Fin G.machine.states) : Predictor where
  probTrue w := (G.machine.label (w.foldl G.machine.step q) : ℝ)
  nonneg w := G.nonneg (w.foldl G.machine.step q)
  leOne w := G.leOne (w.foldl G.machine.step q)

private theorem atControl_cons (G : FinitePredictor) (q : Fin G.machine.states) (a : Bool) :
    (atControl G q).after [a] = atControl G (G.machine.step q a) := rfl

private def binaryMassFrom {Q : Type} (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (q : Q) (w : Word) : ℝ :=
  (LetterDistribution.uniform 2 (by decide)).wordMass (w.map encodeBit) *
    G.capital q (w.map encodeBit)

private theorem binaryMassFrom_cons {Q : Type} (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (q : Q) (b : Bool) (w : Word) :
    binaryMassFrom G q (b :: w) =
      G.wager q (encodeBit b) * binaryMassFrom G (G.step q (encodeBit b)) w := by
  simp only [binaryMassFrom, List.map_cons, LetterDistribution.wordMass_cons,
    WeightedGambler.capital, WeightedGambler.wager]
  ring

/-- A rational predictor gives the same conditional wagers to a
uniform binary gambler (Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
def FinitePredictor.weightedGambler (G : FinitePredictor) :
    WeightedGambler (LetterDistribution.uniform 2 (by decide)) (Fin G.machine.states) where
  start := G.machine.start
  step q b := G.machine.step q (b = 1)
  factor q b := 2 * (if b = 1 then (G.machine.label q : ℝ) else 1 - (G.machine.label q : ℝ))
  factor_nonneg q b := by
    apply mul_nonneg (by norm_num)
    split
    · exact G.nonneg q
    · exact sub_nonneg.mpr (G.leOne q)
  fair q := by
    rw [Fin.sum_univ_two]
    norm_num [LetterDistribution.uniform]
    ring

/-- The uniform gambler induced by a rational predictor has rational
wagers (Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
theorem FinitePredictor.weightedGambler_rational (G : FinitePredictor) :
    G.weightedGambler.RationalWagers := by
  intro q b
  refine ⟨if b = 1 then G.machine.label q else 1 - G.machine.label q, ?_⟩
  simp only [WeightedGambler.wager, FinitePredictor.weightedGambler, LetterDistribution.uniform]
  split <;> push_cast <;> ring

private theorem wager_atControl (G : FinitePredictor) (q : Fin G.machine.states) (b : Bool) :
    G.weightedGambler.wager q (encodeBit b) = (atControl G q).prob [] b := by
  cases b <;>
    norm_num [WeightedGambler.wager, FinitePredictor.weightedGambler,
      LetterDistribution.uniform, encodeBit, atControl, Predictor.prob] <;> ring

private theorem weighted_step_bit (G : FinitePredictor) (q : Fin G.machine.states) (b : Bool) :
    G.weightedGambler.step q (encodeBit b) = G.machine.step q b := by
  cases b <;> rfl

private theorem weighted_probability_from (G : FinitePredictor)
    (q : Fin G.machine.states) (w : Word) :
    binaryMassFrom G.weightedGambler q w = (atControl G q).wordProbability w := by
  induction w generalizing q with
  | nil => simp [binaryMassFrom, LetterDistribution.wordMass, WeightedGambler.capital,
      Predictor.wordProbability]
  | cons b w ih =>
    rw [binaryMassFrom_cons, Predictor.wordProbability_cons, atControl_cons, weighted_step_bit,
      ih, wager_atControl]

/-- The uniform reference word probability times the induced capital is
the word probability assigned by the predictor (Section 2.1). -/
theorem FinitePredictor.weightedGambler_probability (G : FinitePredictor) (w : Word) :
    (LetterDistribution.uniform 2 (by decide)).wordMass (w.map encodeBit) *
      G.weightedGambler.capital G.weightedGambler.start (w.map encodeBit) =
        G.predictor.wordProbability w :=
  weighted_probability_from G G.machine.start w

private theorem fromWeighted_step {Q : Type} [Fintype Q] (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (hG : G.RationalWagers) (q : Q) (b : Bool) :
    (FinitePredictor.ofWeightedGambler G hG).machine.step (Fintype.equivFin Q q) b =
      Fintype.equivFin Q (G.step q (encodeBit b)) := by
  simp only [FinitePredictor.ofWeightedGambler, Equiv.symm_apply_apply]

private theorem fromWeighted_wager {Q : Type} [Fintype Q] (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (hG : G.RationalWagers) (q : Q) (b : Bool) :
    (atControl (FinitePredictor.ofWeightedGambler G hG) (Fintype.equivFin Q q)).prob [] b =
      G.wager q (encodeBit b) := by
  have he : G.wager q 0 + G.wager q 1 = 1 := by
    have hs : ∑ b : Fin 2, G.wager q b = 1 := G.fair q
    rwa [Fin.sum_univ_two] at hs
  cases b
  · change 1 - ((Classical.choose (hG ((Fintype.equivFin Q).symm
        (Fintype.equivFin Q q)) 1) : ℚ) : ℝ) = G.wager q 0
    rw [Equiv.symm_apply_apply, Classical.choose_spec (hG q 1)]
    linarith only [he]
  · change ((Classical.choose (hG ((Fintype.equivFin Q).symm
        (Fintype.equivFin Q q)) 1) : ℚ) : ℝ) = G.wager q 1
    rw [Equiv.symm_apply_apply]
    exact Classical.choose_spec (hG q 1)

private theorem fromWeighted_probability_from {Q : Type} [Fintype Q] (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (hG : G.RationalWagers) (q : Q) (w : Word) :
    (atControl (FinitePredictor.ofWeightedGambler G hG)
      (Fintype.equivFin Q q)).wordProbability w = binaryMassFrom G q w := by
  induction w generalizing q with
  | nil => simp [binaryMassFrom, LetterDistribution.wordMass, WeightedGambler.capital,
      Predictor.wordProbability]
  | cons b w ih =>
    rw [binaryMassFrom_cons, Predictor.wordProbability_cons, atControl_cons, fromWeighted_step,
      fromWeighted_wager, ih]

/-- Recovering a finite predictor from a rational uniform gambler preserves
the entire word likelihood (Bourke, Hitchcock and Vinodchandran, Section 2.1). -/
theorem FinitePredictor.ofWeightedGambler_probability {Q : Type} [Fintype Q] (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q) (hG : G.RationalWagers) (w : Word) :
    (FinitePredictor.ofWeightedGambler G hG).predictor.wordProbability w =
      (LetterDistribution.uniform 2 (by decide)).wordMass (w.map encodeBit) *
        G.capital G.start (w.map encodeBit) :=
  fromWeighted_probability_from G hG G.start w

#print axioms Predictor.prob_mem
#print axioms Predictor.after
#print axioms Predictor.logLoss_append
#print axioms Predictor.wordProbability
#print axioms Predictor.wordProbability_mem
#print axioms Predictor.logLoss_eq_wordProbability
#print axioms FinitePredictor.after
#print axioms FinitePredictor.after_predictor
#print axioms FinitePredictor.ofWeightedGambler
#print axioms FinitePredictor.weightedGambler
#print axioms FinitePredictor.weightedGambler_rational
#print axioms FinitePredictor.weightedGambler_probability
#print axioms FinitePredictor.ofWeightedGambler_probability

end
end Agafonov.FSD.BHV
