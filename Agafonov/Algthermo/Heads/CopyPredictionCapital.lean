module
public import Agafonov.Algthermo.SelectorRankCopies
@[expose] public section

/-!
# Capital of the biased rank-copy predictor

For the output dimension estimate in Theorem E of *Selection-based
multi-head Kamae–Weiss* (§3.7), the prediction stake must approach one.
The trailer and its cache have the same update rule for every stake.
The capital is the product of a fixed factor for each successful
prediction and a fixed factor for each mistake.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators

private abbrev PredictionState := Option (Fin 2) ⊕ Fin 2

private def predictionStep (s : PredictionState) (obs a : Fin 2) : PredictionState × Bool :=
  match s with
  | Sum.inl none => (Sum.inr obs,true)
  | Sum.inl (some c) => (Sum.inr c,false)
  | Sum.inr c => if a=c then (Sum.inl none,true) else (Sum.inl (some c),false)

private def predictionWager (p : ℚ) (s : PredictionState) (a : Fin 2) : ℚ :=
  match s with
  | Sum.inl _ => 1/2
  | Sum.inr c => if a=c then p else 1-p

private def copyPredictor (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    AdaptiveMultiheadGambler (Fin 2) PredictionState 1 where
  alphabet_card := by simp
  start := Sum.inl none
  step s obs a := let r := predictionStep s (obs 0) a; (r.1, fun _ => r.2)
  bet := predictionWager p
  bet_nonneg s a := by
    rcases s with c | c
    · norm_num [predictionWager]
    · by_cases h : a=c
      · simpa only [predictionWager, ite_eq_left h] using hp
      · simpa only [predictionWager, ite_eq_right h] using sub_nonneg.mpr hp'
  bet_sum s := by
    rcases s with c | c
    · norm_num [predictionWager, Fin.sum_univ_two]
    · fin_cases c <;> norm_num [predictionWager, Fin.sum_univ_two]

private theorem predictor_run_succ (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : ℕ → Fin 2) (n j : ℕ) (s : PredictionState)
    (h : (copyPredictor p hp hp').run x n = (s,fun _ => j)) :
    (copyPredictor p hp hp').run x (n+1) =
      ((predictionStep s (x j) (x n)).1, fun _ => j+(predictionStep s (x j) (x n)).2.toNat) := by
  calc
    _ = ((predictionStep ((copyPredictor p hp hp').run x n).1
          (x (((copyPredictor p hp hp').run x n).2 0)) (x n)).1,
        fun i => ((copyPredictor p hp hp').run x n).2 i +
          (predictionStep ((copyPredictor p hp hp').run x n).1
            (x (((copyPredictor p hp hp').run x n).2 0)) (x n)).2.toNat) := rfl
    _ = _ := by rw [h]

private theorem predictor_cap_succ (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : ℕ → Fin 2) (n j : ℕ) (s : PredictionState)
    (h : (copyPredictor p hp hp').run x n = (s,fun _ => j)) :
    (copyPredictor p hp hp').finiteNormalizedCapital (prefixList x (n+1)) =
      (copyPredictor p hp hp').finiteNormalizedCapital (prefixList x n) *
        ((copyPredictor p hp hp').factor s (x n)) := by
  rw [AdaptiveMultiheadGambler.prefixList_snoc',
    AdaptiveMultiheadGambler.finiteNormalizedCapital_snoc,
    AdaptiveMultiheadGambler.finiteBetState_prefix, AdaptiveMultiheadGambler.betState, h]

private theorem predictor_factor_even (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a : Fin 2) (c : Option (Fin 2)) :
    (copyPredictor p hp hp').factor (Sum.inl c) a = 1 := by
  norm_num [AdaptiveMultiheadGambler.factor, copyPredictor, predictionWager]

private theorem predictor_factor_odd (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (a c : Fin 2) :
    (copyPredictor p hp hp').factor (Sum.inr c) a =
      if a=c then 2*(p : ℝ) else 2*(1-(p : ℝ)) := by
  by_cases h : a=c <;>
    simp [AdaptiveMultiheadGambler.factor, copyPredictor, predictionWager, h]

private theorem predictor_odd (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : ℕ → Fin 2) (i : ℕ) :
    let G := copyPredictor p hp hp'
    let m := rankCopyMisses x 0 i
    G.run x (2*i+1) = (Sum.inr (x (2*(i-m))), fun _ => 2*(i-m)+1) ∧
    G.finiteNormalizedCapital (prefixList x (2*i+1)) =
      (2*(p : ℝ))^(i-m)*(2*(1-(p : ℝ)))^m := by
  induction i with
  | zero =>
    have hrun := predictor_run_succ p hp hp' x 0 0 (Sum.inl none) rfl
    have hcap := predictor_cap_succ p hp hp' x 0 0 (Sum.inl none) rfl
    rw [predictor_factor_even, mul_one] at hcap
    exact ⟨by simpa [predictionStep, rankCopyMisses] using hrun,
      by simpa [rankCopyMisses, prefixList]
        using hcap.trans ((copyPredictor p hp hp').finiteNormalizedCapital_nil)⟩
  | succ i ih =>
    let G := copyPredictor p hp hp'
    let m := rankCopyMisses x 0 i
    let t := 2*i+1
    let j := 2*(i-m)+1
    let c := x (2*(i-m))
    rcases ih with ⟨hrun,hcap⟩
    change G.run x t = (Sum.inr c,fun _ => j) at hrun
    change G.finiteNormalizedCapital (prefixList x t) =
      (2*(p : ℝ))^(i-m)*(2*(1-(p : ℝ)))^m at hcap
    have h₁ := predictor_run_succ p hp hp' x t j (Sum.inr c) hrun
    have hcap₁ := predictor_cap_succ p hp hp' x t j (Sum.inr c) hrun
    rw [predictor_factor_odd, hcap] at hcap₁
    have ht : 2*(i+1)+1 = (t+1)+1 := by dsimp [t]; omega
    change G.run x (2*(i+1)+1) =
      (Sum.inr (x (2*(i+1-rankCopyMisses x 0 (i+1)))),
        fun _ => 2*(i+1-rankCopyMisses x 0 (i+1))+1) ∧
      G.finiteNormalizedCapital (prefixList x (2*(i+1)+1)) =
        (2*(p : ℝ))^(i+1-rankCopyMisses x 0 (i+1)) *
          (2*(1-(p : ℝ)))^rankCopyMisses x 0 (i+1)
    rw [ht]
    have hm : m ≤ i := rankCopyMisses_le x 0 i
    by_cases h : x t = c
    · have h₂ : G.run x (t+1) = (Sum.inl none, fun _ => j+1) := by
        simpa [predictionStep, h] using h₁
      have hnext := predictor_run_succ p hp hp' x (t+1) (j+1) (Sum.inl none) h₂
      have hcap₂ := predictor_cap_succ p hp hp' x (t+1) (j+1) (Sum.inl none) h₂
      rw [predictor_factor_even, mul_one, hcap₁, ite_eq_left h] at hcap₂
      have hmiss : rankCopyMisses x 0 (i+1) = m := by
        rw [rankCopyMisses]
        simp only [Nat.zero_add]
        change (if x t = c then m else m+1) = m
        exact ite_eq_left h
      have he : i+1-m = (i-m)+1 := by omega
      have hj : 2*(i+1-m) = j+1 := by dsimp only [j]; omega
      rw [hmiss]
      constructor
      · simpa only [predictionStep, Bool.toNat_true, hj] using hnext
      · rw [he, pow_succ]
        exact hcap₂.trans (by ring)
    · have h₂ : G.run x (t+1) = (Sum.inl (some c), fun _ => j) := by
        simpa [predictionStep, h] using h₁
      have hnext := predictor_run_succ p hp hp' x (t+1) j (Sum.inl (some c)) h₂
      have hcap₂ := predictor_cap_succ p hp hp' x (t+1) j (Sum.inl (some c)) h₂
      rw [predictor_factor_even, mul_one, hcap₁, ite_eq_right h] at hcap₂
      have hmiss : rankCopyMisses x 0 (i+1) = m+1 := by
        rw [rankCopyMisses]
        simp only [Nat.zero_add]
        change (if x t = c then m else m+1) = m+1
        exact ite_eq_right h
      have he : i+1-(m+1) = i-m := by omega
      rw [hmiss, he]
      exact ⟨by simpa [predictionStep, j, c] using hnext, by rw [pow_succ]; exact hcap₂.trans (by ring)⟩

/-- A two-head machine with prediction probability `p` realizes the
success and mistake factors at all odd cutoffs of the output. -/
theorem rankCopy_prediction_capital (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ q : ℕ, ∃ G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 1,
      ∀ x : ℕ → Fin 2, ∀ i : ℕ,
        G.finiteNormalizedCapital (prefixList x (2*i+1)) =
          (2*(p : ℝ))^(i-rankCopyMisses x 0 i)*(2*(1-(p : ℝ)))^rankCopyMisses x 0 i := by
  let e := Fintype.equivFin PredictionState
  let G := reindexAdaptive (copyPredictor p hp hp') e
  refine ⟨_, G, fun x i => ?_⟩
  have he : G.finiteNormalizedCapital (prefixList x (2*i+1)) =
      (copyPredictor p hp hp').finiteNormalizedCapital (prefixList x (2*i+1)) := by
    unfold G AdaptiveMultiheadGambler.finiteNormalizedCapital AdaptiveMultiheadGambler.finiteFactors
    rw [reindexAdaptive_trace]
  exact he.trans (predictor_odd p hp hp' x i).2

end Agafonov.Algthermo.Heads
