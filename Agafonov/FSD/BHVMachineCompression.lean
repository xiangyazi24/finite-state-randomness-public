import Agafonov.FSD.BHVCompressorEntropy
import Agafonov.FSD.BHVLogLossTransport
import Agafonov.FSD.CompressorGambler
import Agafonov.FSD.GamblerCompressor

/-!
# Uniform finite-word comparisons between compression and log loss

Bourke, Hitchcock and Vinodchandran (2005), Theorem 5.5. The block
machines of Dai, Lathrop, Lutz and Mayordomo (2004, Section 7) give
a single compressor or predictor at each accuracy, for all input words.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped ENNReal

noncomputable section

private theorem exists_small_blockPenalty (C : Compressor) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ C.blockPenalty k / (k : ℝ) < ε := by
  let c : ℝ := (⌈Real.logb 2 (C.states : ℝ)⌉₊ : ℝ) +
    Real.logb 2 (C.maxOutputLength : ℝ) + 1
  have h := (logarithmic_penalty_tendsto c 0).eventually (eventually_lt_nhds hε)
  obtain ⟨k, he⟩ := eventually_atTop.mp h
  refine ⟨max k 1, by omega, ?_⟩
  simpa only [Compressor.blockPenalty, c, add_zero, add_assoc, add_left_comm, add_comm] using
    he (max k 1) (le_max_left _ _)

private theorem logb_capital (p : ℝ) (n : ℕ) (hp : 0 < p) :
    Real.logb 2 ((2 : ℝ) ^ (n : ℝ) * p) = (n : ℝ) + Real.logb 2 p := by
  rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' hp.ne',
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Each information-lossless compressor yields one rational finite
predictor with a uniform finite-word loss estimate (BHV Theorem 5.5). -/
theorem exists_predictor_of_compressor (C : Compressor) (hC : C.IL) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : FinitePredictor) (K : ℝ), 0 ≤ K ∧ ∀ w : Word,
      P.predictor.logLoss w ≤ ENNReal.ofReal
        ((C.encode w).length + ε * w.length + K) := by
  obtain ⟨k, hk, hpen⟩ := exists_small_blockPenalty C hε
  obtain ⟨G, hG⟩ := compressorGamblerConstruction_holds C k hk
  have hs : G.capital [] = 1 := by
    rw [G.capital_single hG.1, hG.2.1, Gambler.multiplier, mul_one]
  obtain ⟨P, hP⟩ := exists_predictor_of_unit_account G hG.1 hs
  let d : ℝ := (k : ℝ) * C.maxOutputLength + C.blockPenalty k
  refine ⟨P, max d 0, le_max_right _ _, fun w => ?_⟩
  let p := P.predictor.wordProbability w
  let x : ℝ := w.length - (C.encode w).length - (w.length : ℝ) / k * C.blockPenalty k - d
  have hcap : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (w.length : ℝ) * p := by
    rw [← hP]
    exact compressorGamblerBound_holds C k hk G hG hC w
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hp : 0 < p := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos htwo x).trans_le hcap) (Real.rpow_nonneg htwo.le _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos htwo x) hcap
  rw [Real.logb_rpow htwo (by norm_num), logb_capital p w.length hp] at hlog
  rw [P.predictor.logLoss_eq_wordProbability, if_neg hp.ne']
  apply ENNReal.ofReal_le_ofReal
  have hmul : (w.length : ℝ) / k * C.blockPenalty k ≤ ε * w.length := by
    calc
      _ = (w.length : ℝ) * (C.blockPenalty k / k) := by ring
      _ ≤ (w.length : ℝ) * ε := mul_le_mul_of_nonneg_left hpen.le (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have hmax := le_max_left d (0 : ℝ)
  dsimp only [x] at hlog
  linarith only [hmul, hmax, hlog]

/-- Each rational finite predictor yields one information-lossless
compressor with a uniform finite-word length estimate (BHV Theorem 5.5). -/
theorem exists_compressor_of_predictor (P : FinitePredictor) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Compressor, C.IL ∧ ∀ w : Word,
      ((C.encode w).length : ℝ≥0∞) ≤ P.predictor.logLoss w +
        ENNReal.ofReal (ε * w.length) := by
  obtain ⟨G, hG, hs, hcap⟩ := exists_unit_account_of_predictor P
  obtain ⟨H, hH, hpos, hseed, happrox⟩ :=
    positiveApproximation_preserving_initial_capital G hG (ε / 2) (by positivity)
  rw [hs] at hseed
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hkR : 0 < (k : ℝ) := (div_pos (by norm_num) hε).trans hk
  have hkN : 0 < k := Nat.cast_pos.mp hkR
  have hrate : 2 / (k : ℝ) ≤ ε / 2 := by
    have h := (div_lt_iff₀ hε).mp hk
    apply (div_le_iff₀ hkR).mpr
    nlinarith only [h]
  obtain ⟨C, hC, hIL⟩ := gamblerCompressorConstruction_holds H k hkN hH hpos hseed
  refine ⟨C, hIL, fun w => ?_⟩
  rw [P.predictor.logLoss_eq_wordProbability]
  by_cases hz : P.predictor.wordProbability w = 0
  · simp only [hz, if_true, top_add, le_top]
  rw [if_neg hz]
  let p := P.predictor.wordProbability w
  have hp : 0 < p := lt_of_le_of_ne (P.predictor.wordProbability_mem w).1 (Ne.symm hz)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hGpos : 0 < (G.capital w : ℝ) := by
    rw [hcap]
    exact mul_pos (Real.rpow_pos_of_pos htwo _) hp
  have hmul := mul_pos (Real.rpow_pos_of_pos htwo (-(ε / 2) * w.length)) hGpos
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmul (happrox w)
  rw [Real.logb_mul (Real.rpow_pos_of_pos htwo _).ne' hGpos.ne',
    Real.logb_rpow htwo (by norm_num), hcap, logb_capital p w.length hp] at hlog
  have hlen := gamblerCompressorBound_holds H k hkN C hH hpos hseed hC w
  have hεw : 0 ≤ ε * (w.length : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  have hlw : 0 ≤ -Real.logb 2 p := by
    exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hp.le
      (P.predictor.wordProbability_mem w).2)
  rw [← ENNReal.ofReal_add hlw hεw, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hr := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg w.length)
  linarith only [hlog, hlen, hr]

#print axioms exists_predictor_of_compressor
#print axioms exists_compressor_of_predictor

end
end Agafonov.FSD.BHV
