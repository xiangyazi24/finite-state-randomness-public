module
public import Agafonov.FSD.BHVLogLoss
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section

/-!
# Finite prefixes and predictor dimension

Bourke, Hitchcock and Vinodchandran (2005), Proposition 2.1.
A deterministic first transition encodes a prescribed first bit without
loss. For the reverse comparison, restart the predictor after that bit.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped ENNReal

noncomputable section

private def leadBit (b : Bool) (G : FinitePredictor) : FinitePredictor where
  machine :=
    { states := G.machine.states + 1
      start := 0
      step := fun q a => Fin.cases G.machine.start.succ (fun p => (G.machine.step p a).succ) q
      label := Fin.cases (if b then 1 else 0) G.machine.label }
  nonneg q := by
    refine Fin.cases ?_ (fun p => ?_) q
    · cases b <;> norm_num
    · exact G.nonneg p
  leOne q := by
    refine Fin.cases ?_ (fun p => ?_) q
    · cases b <;> norm_num
    · exact G.leOne p

private theorem leadBit_run (b : Bool) (G : FinitePredictor)
    (w : Word) (q : Fin G.machine.states) :
    w.foldl (leadBit b G).machine.step q.succ = (w.foldl G.machine.step q).succ := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons, leadBit, Fin.cases_succ]
    exact ih _

private theorem leadBit_after (b : Bool) (G : FinitePredictor) :
    (leadBit b G).predictor.after [b] = G.predictor := by
  have he (w : Word) : ((leadBit b G).predictor.after [b]).probTrue w = G.predictor.probTrue w := by
    unfold Predictor.after FinitePredictor.predictor Readout.eval
    change (((leadBit b G).machine.label
      (w.foldl (leadBit b G).machine.step G.machine.start.succ)) : ℝ) =
      (G.machine.label (w.foldl G.machine.step G.machine.start) : ℝ)
    rw [leadBit_run]
    rfl
  cases h₁ : (leadBit b G).predictor.after [b]
  cases h₂ : G.predictor
  have h := funext he
  rw [h₁, h₂] at h
  cases h
  rfl

private theorem leadBit_zero_loss (b : Bool) (G : FinitePredictor) :
    (leadBit b G).predictor.logLoss [b] = 0 := by
  have hlabel : (leadBit b G).machine.label (leadBit b G).machine.start =
      (if b then 1 else 0) := rfl
  rw [Predictor.logLoss_eq_wordProbability]
  cases b <;> norm_num [Predictor.wordProbability, Fin.prod_univ_one, Predictor.prob,
    FinitePredictor.predictor, Readout.eval, hlabel, Real.logb]

private theorem pref_prepend_one (b : Bool) (S : Sequence) (n : ℕ) :
    pref (prepend [b] S) (n + 1) = b :: pref S n := by
  unfold pref
  rw [List.ofFn_succ]
  congr 1

private theorem shiftScale_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) / ((n : ℝ≥0∞) + 2)) atTop (𝓝 1) := by
  have hdiv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv using 1
    · funext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      field_simp
      ring
    · simp
  have ht := (ENNReal.continuous_ofReal.tendsto 1).comp hr
  rw [ENNReal.ofReal_one] at ht
  convert ht using 1
  funext n
  have hden : 0 < (n : ℝ) + 2 := by positivity
  simp only [Function.comp_apply, ENNReal.ofReal_div_of_pos hden]
  rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num)]
  simp

private theorem loss_scale (L : ℝ≥0∞) (n : ℕ) :
    L / ((n : ℝ≥0∞) + 1) * (((n : ℝ≥0∞) + 1) / ((n : ℝ≥0∞) + 2)) =
      L / ((n : ℝ≥0∞) + 2) := by
  rw [← mul_div_assoc, ENNReal.div_mul_cancel (by simp) (by simp)]

private theorem restart_rates (b : Bool) (S : Sequence) (G : FinitePredictor) :
    (G.after [b]).predictor.lowerLoss S ≤ G.predictor.lowerLoss (prepend [b] S) ∧
    (G.after [b]).predictor.upperLoss S ≤ G.predictor.upperLoss (prepend [b] S) := by
  let P := G.predictor
  let Q := (G.after [b]).predictor
  let u (n : ℕ) := Q.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1)
  let a (n : ℕ) := ((n : ℝ≥0∞) + 1) / ((n : ℝ≥0∞) + 2)
  let v (n : ℕ) := P.logLoss (pref (prepend [b] S) (n + 1)) / ((n : ℝ≥0∞) + 1)
  have h (n : ℕ) : u n * a n ≤ v (n + 1) := by
    dsimp only [u, a, v]
    rw [loss_scale, pref_prepend_one, show b :: pref S (n + 1) =
      [b] ++ pref S (n + 1) from rfl, Predictor.logLoss_append]
    simp only [Q, FinitePredictor.after_predictor, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    exact ENNReal.div_le_div_right (le_add_of_nonneg_left bot_le) _
  have ha : Tendsto a atTop (𝓝 1) := shiftScale_tendsto
  have hi : liminf u atTop ≤ liminf (u * a) atTop := by
    simpa only [ha.liminf_eq, mul_one] using
      (ENNReal.le_liminf_mul (u := u) (v := a) (f := atTop))
  have hs : limsup u atTop ≤ limsup (u * a) atTop := by
    simpa only [ha.liminf_eq, mul_one] using
      (ENNReal.le_limsup_mul (u := u) (v := a) (f := atTop))
  change liminf u atTop ≤ liminf v atTop ∧ limsup u atTop ≤ limsup v atTop
  rw [← liminf_nat_add v 1, ← limsup_nat_add v 1]
  exact ⟨hi.trans (liminf_le_liminf (Eventually.of_forall h)),
    hs.trans (limsup_le_limsup (Eventually.of_forall h))⟩

private theorem prepend_rates (b : Bool) (S : Sequence) (G : FinitePredictor) :
    (leadBit b G).predictor.lowerLoss (prepend [b] S) ≤ G.predictor.lowerLoss S ∧
    (leadBit b G).predictor.upperLoss (prepend [b] S) ≤ G.predictor.upperLoss S := by
  let u (n : ℕ) := G.predictor.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1)
  let v (n : ℕ) :=
    (leadBit b G).predictor.logLoss (pref (prepend [b] S) (n + 1)) / ((n : ℝ≥0∞) + 1)
  have h (n : ℕ) : v (n + 1) ≤ u n := by
    dsimp only [u, v]
    rw [pref_prepend_one, show b :: pref S (n + 1) =
      [b] ++ pref S (n + 1) from rfl, Predictor.logLoss_append, leadBit_zero_loss, leadBit_after, zero_add]
    apply ENNReal.div_le_div_left
    simp only [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right bot_le
  change liminf v atTop ≤ liminf u atTop ∧ limsup v atTop ≤ limsup u atTop
  rw [← liminf_nat_add v 1, ← limsup_nat_add v 1]
  exact ⟨liminf_le_liminf (Eventually.of_forall h), limsup_le_limsup (Eventually.of_forall h)⟩

private theorem singleton_loss (S : Sequence) (f : Sequence → ℝ≥0∞) :
    (⨆ T : ({S} : Set Sequence), f T.val) = f S :=
  le_antisymm (iSup_le fun T => (congrArg f (show T.val = S from T.property)).le)
    (le_iSup (fun T : ({S} : Set Sequence) => f T.val) ⟨S, rfl⟩)

private theorem prepend_one_dims (b : Bool) (S : Sequence) :
    dimension {prepend [b] S} = dimension {S} ∧
      strongDimension {prepend [b] S} = strongDimension {S} := by
  unfold dimension strongDimension Predictor.lowerLossOn Predictor.upperLossOn
  simp only [singleton_loss]
  constructor
  · apply congrArg ENNReal.toReal
    exact le_antisymm
      (le_iInf fun G => (iInf_le _ (leadBit b G)).trans (prepend_rates b S G).1)
      (le_iInf fun G => (iInf_le _ (G.after [b])).trans (restart_rates b S G).1)
  · apply congrArg ENNReal.toReal
    exact le_antisymm
      (le_iInf fun G => (iInf_le _ (leadBit b G)).trans (prepend_rates b S G).2)
      (le_iInf fun G => (iInf_le _ (G.after [b])).trans (restart_rates b S G).2)

private theorem prepend_cons (b : Bool) (u : Word) (S : Sequence) :
    prepend (b :: u) S = prepend [b] (prepend u S) := by
  funext n
  cases n with
  | zero => simp [prepend]
  | succ n =>
    have hn : ¬n + 1 < 1 := by omega
    have he : n + 1 < u.length + 1 ↔ n < u.length := Nat.add_lt_add_iff_right
    simp [prepend, hn, he, Nat.add_sub_add_right]

private theorem prepend_dims (u : Word) (S : Sequence) :
    dimension {prepend u S} = dimension {S} ∧
      strongDimension {prepend u S} = strongDimension {S} := by
  induction u with
  | nil =>
    have he : prepend [] S = S := by funext n; simp [prepend]
    rw [he]
    exact ⟨rfl, rfl⟩
  | cons b u ih =>
    rw [prepend_cons]
    have h := prepend_one_dims b (prepend u S)
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

/-- Inserting or removing finite prefixes preserves both singleton
dimensions (Bourke, Hitchcock and Vinodchandran, 2005, Proposition 2.1). -/
theorem prefixInvariance_holds : prefixInvarianceStatement := by
  intro S u v
  exact ⟨(prepend_dims u S).1.trans (prepend_dims v S).1.symm,
    (prepend_dims u S).2.trans (prepend_dims v S).2.symm⟩


end
end Agafonov.FSD.BHV
