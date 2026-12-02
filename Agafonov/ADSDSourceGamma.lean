import Agafonov.DivergenceCharacterization
import Agafonov.OrdinaryDimensionBound
import Agafonov.BlockGamblerRealization
import Agafonov.LowerDivergenceScoreCover
import Agafonov.ResetMixtureRealization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source-exponent divergence winners

The original exponent parameter may be any real number below one.
The gambler is chosen once, before the unbounded sequence of winning lengths.
-/

namespace Agafonov

open Filter Topology
open scoped ENNReal

noncomputable section

/-- Choose a positive rate strictly above the requested exponent and
strictly below positive divergence, as required in ADSD Theorem III.1(1)
and Lemma V.1. -/
private theorem exists_source_gamma_rate (d γ : ℝ)
    (hd : 0 < d) (hγ : γ < 1) :
    ∃ r : ℝ, 0 < r ∧ γ * d < r ∧ r < d := by
  have hγd : γ * d < d := by
    have h : 0 < (1 - γ) * d :=
      mul_pos (sub_pos.mpr hγ) hd
    nlinarith
  have hmax : max (γ * d) 0 < d := by
    rcases le_total (γ * d) 0 with h | h
    · rw [max_eq_right h]
      exact hd
    · rw [max_eq_left h]
      exact hγd
  obtain ⟨r, hrl, hru⟩ := exists_between hmax
  exact ⟨r, (le_max_right (γ * d) 0).trans_lt hrl,
    (le_max_left (γ * d) 0).trans_lt hrl, hru⟩

/-- A fixed positive gambler with frequently large aligned logarithmic
capital beats any smaller base-two exponent at arbitrarily late lengths.
This is the final logarithm-to-capital step of ADSD Theorem III.1(1)
and Lemma V.1. -/
private theorem aligned_log_rate_implies_source_exponent
    {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (hG : G.Positive)
    (S : ℕ → Fin b) {k : ℕ} (hk : 0 < k)
    {r t : ℝ} (htr : t < r)
    (hf : ∃ᶠ n in atTop, r <
      Real.log (G.capital G.start (prefixList S ((n+1)*k))) /
        ((((n+1)*k : ℕ) : ℝ) * Real.log 2)) :
    ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
      (2 : ℝ) ^ (t * (L : ℝ)) <
        G.capital G.start (prefixList S L) := by
  intro N
  obtain ⟨n, hn, hrate⟩ := frequently_atTop.mp hf N
  refine ⟨(n+1)*k, ?_, ?_⟩
  · exact hn.trans ((Nat.le_succ n).trans
      (Nat.le_mul_of_pos_right (n+1) hk))
  · have hLpos : (0 : ℝ) < (((n+1)*k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos n) hk
    have hlog2 : (0 : ℝ) < Real.log 2 :=
      Real.log_pos (by norm_num)
    have hden : (0 : ℝ) <
        (((n+1)*k : ℕ) : ℝ) * Real.log 2 :=
      mul_pos hLpos hlog2
    have hlog :
        r * ((((n+1)*k : ℕ) : ℝ) * Real.log 2) <
          Real.log (G.capital G.start (prefixList S ((n+1)*k))) :=
      (lt_div_iff₀ hden).mp hrate
    have htarget :
        t * ((((n+1)*k : ℕ) : ℝ) * Real.log 2) <
          Real.log (G.capital G.start (prefixList S ((n+1)*k))) :=
      (mul_lt_mul_of_pos_right htr hden).trans hlog
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_log
      (G.capital_pos hG G.start (prefixList S ((n+1)*k)))]
    apply Real.exp_lt_exp.mpr
    calc
      Real.log 2 * (t * ((((n+1)*k : ℕ) : ℝ))) =
          t * ((((n+1)*k : ℕ) : ℝ) * Real.log 2) := by ring
      _ < Real.log (G.capital G.start
          (prefixList S ((n+1)*k))) := htarget

/-- ADSD Theorem III.1(1): one rational-wager finite-state gambler
beats every prescribed source exponent γ below one infinitely often,
even when γ is nonpositive. -/
theorem ADSDSourceGamma_upperWinner {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (hS : ¬ IsWeightedNormal α S) (γ : ℝ) (hγ : γ < 1) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.RationalWagers ∧
      ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
        (2 : ℝ) ^ (γ * (upperDivergence S α).toReal * (L : ℝ)) <
          G.capital G.start (prefixList S L) := by
  have hD : 0 < upperDivergence S α :=
    upperDivergence_pos_of_not_normal α hα S hS
  have hbound := upperDivergence_le_maxLetterInformation hb α hα S
  have hfin : upperDivergence S α ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hd : 0 < (upperDivergence S α).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hD, lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨r, hrpos, hγr, hrd⟩ :=
    exists_source_gamma_rate (upperDivergence S α).toReal γ hd hγ
  have hrD : ENNReal.ofReal r < upperDivergence S α :=
    (ENNReal.ofReal_lt_iff_lt_toReal hrpos.le hfin).mpr hrd
  obtain ⟨Q, inst, G, hG, hrat, k, hk, hf⟩ :=
    exists_finiteState_block_log_rate_of_lt_upperDivergence
      α hα S r hrpos.le hrD
  exact ⟨Q, inst, G, hrat,
    aligned_log_rate_implies_source_exponent G hG S hk hγr hf⟩

/-- ADSD Lemma V.1: positive lower divergence yields one rational-wager
finite-state gambler beating every source exponent γ below one
infinitely often, including negative and zero γ. -/
theorem ADSDSourceGamma_lowerWinner {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b)
    (hα : α.FullSupport) (S : ℕ → Fin b)
    (hD : 0 < lowerDivergence S α) (γ : ℝ) (hγ : γ < 1) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.RationalWagers ∧
      ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
        (2 : ℝ) ^ (γ * (lowerDivergence S α).toReal * (L : ℝ)) <
          G.capital G.start (prefixList S L) := by
  have hupper := upperDivergence_le_maxLetterInformation hb α hα S
  have hupperFin : upperDivergence S α ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hfin : lowerDivergence S α ≠ ∞ :=
    ne_top_of_le_ne_top hupperFin
      (lowerDivergence_le_upperDivergence S α)
  have hd : 0 < (lowerDivergence S α).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hD, lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨r, hrpos, hγr, hrd⟩ :=
    exists_source_gamma_rate (lowerDivergence S α).toReal γ hd hγ
  have hrD : ENNReal.ofReal r < lowerDivergence S α :=
    (ENNReal.ofReal_lt_iff_lt_toReal hrpos.le hfin).mpr hrd
  obtain ⟨Q, inst, G, hG, hrat, k, hk, hf⟩ :=
    exists_finiteState_block_log_rate_of_lt_lowerDivergence
      α hα S r hrpos.le hrD
  exact ⟨Q, inst, G, hrat,
    aligned_log_rate_implies_source_exponent G hG S hk hγr hf.frequently⟩

end
end Agafonov

#print axioms Agafonov.ADSDSourceGamma_upperWinner
#print axioms Agafonov.ADSDSourceGamma_lowerWinner
