module
public import Agafonov.Algthermo.AdaptiveAlphabetBalance
public import Agafonov.Algthermo.AdaptiveCapitalRate
public import Agafonov.Algthermo.BlindFeedback
public import Agafonov.Algthermo.AffineGambling
@[expose] public section

/-!
# The guarded toggle wager

The guarded wager from the restricted blind separator (§§2.1, 2.5) is
implemented with a finite phase and a cached trailer symbol. A positive
correlation on cofinal prefixes gives an exponential winner.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped BigOperators

private abbrev ToggleControl := Bool × Bool × Bool × Option (Fin 2)

private def toggleWager (θ : ℚ) (prediction : Option (Fin 2)) (b : Fin 2) : ℚ :=
  match prediction with
  | none => 1 / 2
  | some a => if b = a then (1 + θ) / 2 else (1 - θ) / 2

private theorem toggleWager_pos (θ : ℚ) (hθ : 0 ≤ θ) (hupper : θ < 1)
    (prediction : Option (Fin 2)) (b : Fin 2) : 0 < toggleWager θ prediction b := by
  cases prediction with
  | none => norm_num [toggleWager]
  | some a =>
    by_cases h : b = a
    · simp only [toggleWager, ite_eq_left h]
      linarith
    · simp only [toggleWager, ite_eq_right h]
      linarith

private theorem toggleWager_sum (θ : ℚ) (prediction : Option (Fin 2)) :
    ∑ b : Fin 2, toggleWager θ prediction b = 1 := by
  rw [Fin.sum_univ_two]
  cases prediction with
  | none => norm_num [toggleWager]
  | some a =>
    fin_cases a <;> norm_num [toggleWager] <;> ring

private def toggleMachine (θ : ℚ) (hθ : 0 ≤ θ) (hupper : θ < 1) :
    AdaptiveMultiheadGambler (Fin 2) ToggleControl 1 where
  alphabet_card := by simp
  start := (false, false, false, none)
  step s obs b :=
    let isZero := decide (b = 0)
    let isOne := decide (b = 1)
    ((isOne && !s.1, isZero, isZero && s.2.1,
      if isOne && s.2.2.1 then some (obs 0) else none),
      fun _ => !isOne && !s.1)
  bet s := toggleWager θ s.2.2.2
  bet_nonneg s b := (toggleWager_pos θ hθ hupper s.2.2.2 b).le
  bet_sum s := toggleWager_sum θ s.2.2.2

private instance toggleGuardDecidable (x : ℕ → Fin 2) (n : ℕ) :
    Decidable (toggleGuard x n) := by
  unfold toggleGuard
  infer_instance

private def toggleState (x : ℕ → Fin 2) (n : ℕ) : ToggleControl :=
  ((toggleRun x n).1,
    decide (1 ≤ n ∧ x (n - 1) = 0),
    decide (2 ≤ n ∧ x (n - 2) = 0 ∧ x (n - 1) = 0),
    if toggleGuard x n then some (x (toggleRun x n).2) else none)

private theorem toggleMachine_run (θ : ℚ) (hθ : 0 ≤ θ) (hupper : θ < 1)
    (x : ℕ → Fin 2) (n : ℕ) :
    (toggleMachine θ hθ hupper).run x n =
      (toggleState x n, fun _ => (toggleRun x n).2) := by
  induction n with
  | zero => simp [toggleMachine, AdaptiveMultiheadGambler.run, toggleState, toggleRun, toggleGuard]
  | succ n ih =>
    have hpair : (2 ≤ n + 1 ∧ x (n + 1 - 2) = 0 ∧ x (n + 1 - 1) = 0) ↔
        (x n = 0 ∧ (1 ≤ n ∧ x (n - 1) = 0)) := by
      rw [show n + 1 - 2 = n - 1 by omega, Nat.add_sub_cancel]
      omega
    have hguard : toggleGuard x (n + 1) ↔
        x n = 1 ∧ (2 ≤ n ∧ x (n - 2) = 0 ∧ x (n - 1) = 0) := by
      unfold toggleGuard
      rw [show n + 1 - 3 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega,
        Nat.add_sub_cancel]
      omega
    rw [AdaptiveMultiheadGambler.run, ih]
    simp only [toggleState, hpair, hguard]
    by_cases h : x n = 1 <;> simp [toggleMachine, toggleRun, h]

/-- A legal rational wager implements the guard `001` on every tape, using
only the trailer letter cached on the final hold of the guard. Item 9, §2.5. -/
theorem exists_toggle_gambler (θ : ℚ) (hθ : 0 ≤ θ) (hupper : θ < 1) :
    ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 1),
      ImplementsToggle G θ ∧ ∀ s a, 0 < G.factor s a := by
  let M := toggleMachine θ hθ hupper
  let e := Fintype.equivFin ToggleControl
  let G := reindexAdaptive M e
  refine ⟨_, G, ?_, ?_⟩
  · intro x n
    have hr := toggleMachine_run θ hθ hupper x n
    have hs : G.betState x n = e (toggleState x n) := by
      rw [← G.finiteBetState_prefix, AdaptiveMultiheadGambler.finiteBetState]
      change ((reindexAdaptive M e).wordTrace (prefixList x n)).state = _
      rw [reindexAdaptive_trace]
      change e ((M.wordTrace (prefixList x n)).state) = _
      rw [(M.wordTrace_prefix x n).1]
      exact congrArg (fun p : ToggleControl × (Fin 1 → ℕ) => e p.1) hr
    refine ⟨?_, ?_⟩
    · change (G.run x n).2 0 = _
      rw [← (G.wordTrace_prefix x n).2]
      change ((reindexAdaptive M e).wordTrace (prefixList x n)).pos 0 = _
      rw [reindexAdaptive_trace]
      change (M.wordTrace (prefixList x n)).pos 0 = _
      rw [(M.wordTrace_prefix x n).2]
      exact congrArg (fun p : ToggleControl × (Fin 1 → ℕ) => p.2 0) hr
    · intro b
      rw [hs]
      change M.bet (e.symm (e (toggleState x n))) b = _
      rw [e.symm_apply_apply]
      by_cases hg : toggleGuard x n <;> simp [M, toggleMachine, toggleState, hg, toggleWager]
  · intro s a
    exact mul_pos (by norm_num [Fintype.card_fin]) (by
      exact_mod_cast toggleWager_pos θ hθ hupper (e.symm s).2.2.2 a)

private theorem toggle_factor (a b : Fin 2) (θ : ℚ) :
    (2 : ℝ) * (↑(if a = b then (1 + θ) / 2 else (1 - θ) / 2 : ℚ)) =
      1 + (θ : ℝ) * (bitSign a * bitSign b) := by
  fin_cases a <;> fin_cases b <;> norm_num [bitSign] <;> ring

private theorem log_signed_wager (θ : ℝ) (hθ : 0 ≤ θ) (hupper : θ ≤ 1 / 3)
    (a b : Fin 2) :
    θ * (bitSign a * bitSign b) - (3 / 2) * θ^2 ≤
      Real.log (1 + θ * (bitSign a * bitSign b)) := by
  have hplus : 0 < 1 + θ := by linarith
  have hminus : 0 < 1 - θ := by linarith
  have hplusBound : θ - (3 / 2) * θ^2 ≤ 1 - (1 + θ)⁻¹ := by
    have hsq : 0 ≤ θ^2 := sq_nonneg _
    have hprod : 0 ≤ θ^2 * θ := mul_nonneg hsq hθ
    rw [inv_eq_one_div, le_sub_comm, div_le_iff₀ hplus]
    nlinarith
  have hminusBound : -θ - (3 / 2) * θ^2 ≤ 1 - (1 - θ)⁻¹ := by
    have hprod : 0 ≤ θ^2 * (1 - 3 * θ) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [inv_eq_one_div, le_sub_comm, div_le_iff₀ hminus]
    nlinarith
  have hp := hplusBound.trans (Real.one_sub_inv_le_log_of_pos hplus)
  have hm := hminusBound.trans (Real.one_sub_inv_le_log_of_pos hminus)
  fin_cases a <;> fin_cases b <;> norm_num [bitSign, ← sub_eq_add_neg] at * <;> linarith

/-- The prefix log return is bounded below by the signed guard reward minus
an explicit quadratic cost. Item 9, §2.5. -/
theorem toggle_log_capital_lower {q : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 1)
    (θ : ℚ) (hθ : 0 ≤ θ) (hupper : θ ≤ 1 / 3) (hG : ImplementsToggle G θ)
    (hpos : ∀ s a, 0 < G.factor s a) (x : ℕ → Fin 2) (n : ℕ) :
    (θ : ℝ) * toggleCorrelation x n - (3 / 2) * (θ : ℝ)^2 * n ≤
      Real.log (G.finiteNormalizedCapital (prefixList x n)) := by
  have hθR : 0 ≤ (θ : ℝ) := by exact_mod_cast hθ
  have hupperR : (θ : ℝ) ≤ 1 / 3 := by
    have h : (θ : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hupper
    simpa using h
  let cost : ℝ := (3 / 2) * (θ : ℝ)^2
  have hcost : (∑ _t ∈ Finset.range n, cost) = cost * n := by
    simp [nsmul_eq_mul, mul_comm]
  change (θ : ℝ) * toggleCorrelation x n - cost * n ≤ _
  rw [adaptiveLogCapital G x hpos, ← hcost]
  unfold toggleCorrelation
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  have hbet := (hG x t).2 (x t)
  unfold AdaptiveMultiheadGambler.factor
  simp only [Fintype.card_fin, Nat.cast_ofNat, hbet]
  by_cases h : toggleGuard x t
  · rw [ite_eq_left h, ite_eq_left h, toggle_factor]
    exact log_signed_wager _ hθR hupperR _ _
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num
    positivity

/-- A cofinal guard correlation of size `δ` suffices for exponential gain
and strict adaptive dimension loss with the wager `θ = δ/2`. Item 9, §2.5. -/
theorem toggle_gain_of_correlation (δ : ℚ) (hδ : 0 < δ) (hupper : δ ≤ 2 / 3)
    (x : ℕ → Fin 2) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hcorr : ∀ᶠ s in atTop, (δ : ℝ) ≤ toggleCorrelation x (N s) / N s) :
    ∃ (q : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 1),
      ImplementsToggle G (δ / 2) ∧
      ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)) ∧
      adim 2 {x} < 1 := by
  let θ := δ / 2
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith
  have hθmax : θ ≤ 1 / 3 := by dsimp [θ]; linarith
  obtain ⟨q, G, hG, hpos⟩ := exists_toggle_gambler θ hθ (by linarith)
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hθR : (θ : ℝ) = (δ : ℝ) / 2 := by simp [θ]
  have hgain : ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)) := by
    apply exponentialGain_of_log_subsequence _ ((δ : ℝ)^2 / 8) (by positivity)
    intro k
    have hlate : ∀ᶠ s in atTop, max k 1 ≤ N s := hN (eventually_ge_atTop (max k 1))
    obtain ⟨s, hks, hcs⟩ := (hlate.and hcorr).exists
    have hk : k ≤ N s := (le_max_left _ _).trans hks
    have hn : 0 < (N s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right k 1).trans hks))
    refine ⟨N s, hk, adaptiveTapeCapital_pos G x (fun t => hpos _ _) _, ?_⟩
    apply le_trans _ (toggle_log_capital_lower G θ hθ hθmax hG hpos x (N s))
    have hscaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp hcs)
      (show 0 ≤ (δ : ℝ) / 2 by positivity)
    rw [hθR]
    nlinarith only [hscaled]
  exact ⟨q, G, hG, hgain, adim_lt_one_of_adaptiveExponentialGain (by decide) (by decide) G x hgain⟩

end Agafonov.Algthermo.Heads
