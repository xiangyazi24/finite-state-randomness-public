import Agafonov.ADSDSameIndexGaleEstimates

/-!
# Same-index block-law gale criterion

This module proves a source-facing form of Equation (34) of
Huang, Lutz, Mayordomo, and Stull, *Asymptotic Divergences and Strong
Dichotomy* (IEEE Transactions on Information Theory, 2021).
It uses erratum P05: the KL, entropy, and rational-law approximation
estimates are all taken at one common set of aligned prefix indices.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

private theorem ADSD_frequently_exponential_gale {b : ℕ} {Q : Type*}
    {α : LetterDistribution b} (G : WeightedGambler α Q)
    (s : ℝ) (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r)
    (hf : ∃ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (r * (((n + 1) * k : ℕ) : ℝ)) <
        G.galeValue s G.start (prefixList x ((n + 1) * k))) :
    G.GaleSucceeds s x := by
  intro M N
  let A : ℝ := max M 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hden : 0 < r * Real.log 2 :=
    mul_pos hr (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N₀, hThreshold⟩ := exists_nat_gt (Real.log A / (r * Real.log 2))
  obtain ⟨n, hn, hg⟩ := Filter.frequently_atTop.mp hf (max N N₀)
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
  have hnk : n ≤ (n + 1) * k := by
    calc
      n ≤ n + 1 := Nat.le_succ n
      _ = (n + 1) * 1 := by simp
      _ ≤ (n + 1) * k := Nat.mul_le_mul_left (n + 1) hk1
  have hN : N ≤ (n + 1) * k :=
    (le_max_left N N₀).trans (hn.trans hnk)
  have hN₀ : N₀ ≤ (n + 1) * k :=
    (le_max_right N N₀).trans (hn.trans hnk)
  have hN₀R : (N₀ : ℝ) ≤ (((n + 1) * k : ℕ) : ℝ) := by
    exact_mod_cast hN₀
  have hlogA : Real.log A <
      r * (((n + 1) * k : ℕ) : ℝ) * Real.log 2 := by
    have hbase := (div_lt_iff₀ hden).mp hThreshold
    calc
      Real.log A < (N₀ : ℝ) * (r * Real.log 2) := hbase
      _ ≤ (((n + 1) * k : ℕ) : ℝ) * (r * Real.log 2) :=
        mul_le_mul_of_nonneg_right hN₀R hden.le
      _ = r * (((n + 1) * k : ℕ) : ℝ) * Real.log 2 := by ring
  have hpow : A < (2 : ℝ) ^
      (r * (((n + 1) * k : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_log hA]
    apply Real.exp_lt_exp.mpr
    calc
      Real.log A < r * (((n + 1) * k : ℕ) : ℝ) * Real.log 2 := hlogA
      _ = Real.log 2 * (r * (((n + 1) * k : ℕ) : ℝ)) := by ring
  have hMA : M < A := by dsimp [A]; linarith [le_max_left M 0]
  exact ⟨(n + 1) * k, hN, hMA.trans (hpow.trans hg)⟩

/-- At common aligned prefixes, a single recurring positive rational block
law gives an explicit exponential lower bound for its alpha-s-gale.
The exponent threshold is H⁺ₖ / (H⁺ₖ + dₖ); the rate is one quarter
of the resulting strict margin, leaving room to absorb the fixed prefactor.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (34), in the
common-index form of erratum P05. -/
theorem ADSD_sameIndex_blockLaw_gale_exponential {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (hδ : 0 < lowerBlockDivergence x α k)
    (s : ℝ) (hs : s ≤ 1)
    (hsExp : ADSD_sameIndexGaleExponent x α k < s) :
    ∃ β : LetterDistribution (Fintype.card (Fin k → Fin b)),
      ∃ hβ : β.FullSupport,
        (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
        (blockLawGambler α hα hk β hβ).RationalWagers ∧
        0 < ADSD_sameIndexGaleRate x α k s ∧
        ∃ᶠ n : ℕ in Filter.atTop,
          (2 : ℝ) ^ (ADSD_sameIndexGaleRate x α k s *
            (((n + 1) * k : ℕ) : ℝ)) <
          (blockLawGambler α hα hk β hβ).galeValue s
            (blockPrefixStart hk) (prefixList x ((n + 1) * k)) := by
  have hmarginData :=
    ADSDSameIndexGaleEstimates.ADSD_sameIndex_margin_pos
      hb α hα x k hk hδ s hsExp
  have hspos : 0 < s := hmarginData.1
  have hmargin := hmarginData.2
  have hrate : 0 < ADSD_sameIndexGaleRate x α k s := by
    unfold ADSD_sameIndexGaleRate
    exact div_pos hmargin (by norm_num)
  let d : ℝ := (lowerBlockDivergence x α k).toReal / (k : ℝ)
  let H : ℝ := upperBlockEntropy x k
  let margin : ℝ := s * d - (1 - s) * H
  let ε : ℝ := margin / 4
  let gap₀ : ℝ := margin / 4 * (k : ℝ)
  have hmargin' : 0 < margin := by
    simpa [margin, d, H] using hmargin
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos hmargin' (by norm_num)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hgap₀ : 0 < gap₀ := by
    dsimp [gap₀]
    exact mul_pos (div_pos hmargin' (by norm_num)) hkR
  obtain ⟨β, hβ, hrat, hfreq⟩ :=
    ADSD_sameIndex_rational_block_law hb α hα x k hk ε hε
  let G := blockLawGambler α hα hk β hβ
  let pref := blockLawGamblerPrefactor α β
  let A : ℝ := max (-Real.log pref) 0 + 1
  have hpref : 0 < pref := blockLawGamblerPrefactor_pos α hk β hβ
  have hAgt : -Real.log pref < A := by
    dsimp [A]
    linarith [le_max_left (-Real.log pref) 0]
  have hden : 0 < Real.log 2 * gap₀ :=
    mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hgap₀
  obtain ⟨N₀, hThreshold⟩ := exists_nat_gt (A / (Real.log 2 * gap₀))
  let D : ℕ → ℝ := fun n => (blockKL x α k n).toReal
  let E : ℕ → ℝ := fun n => (empiricalBlockLaw x k n).entropyBits
  let B : ℕ → ℝ := fun n => ((empiricalBlockLaw x k n).klBits β).toReal
  let C : ℕ → ℝ := fun n => s * D n - (1 - s) * E n - B n
  have hfreqLarge : ∃ᶠ n : ℕ in Filter.atTop,
      N₀ ≤ n ∧
        |D n / (k : ℝ) - d| < ε ∧
        E n / (k : ℝ) < H + ε ∧
        B n / (k : ℝ) < ε := by
    have h := hfreq.and_eventually (eventually_ge_atTop N₀)
    exact h.mono (fun n hn => ⟨hn.2, hn.1.1, hn.1.2.1, hn.1.2.2⟩)
  have hcoef (n : ℕ)
      (hKL : |D n / (k : ℝ) - d| < ε)
      (hEnt : E n / (k : ℝ) < H + ε)
      (hBeta : B n / (k : ℝ) < ε) :
      margin / 2 < C n / (k : ℝ) := by
    have hDlow : d - ε < D n / (k : ℝ) := by
      have hh := (abs_lt.mp hKL).1
      linarith
    have hDscaled : s * (d - ε) < s * (D n / (k : ℝ)) :=
      mul_lt_mul_of_pos_left hDlow hspos
    have hEscaled :
        -(1 - s) * (H + ε) ≤ -(1 - s) * (E n / (k : ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left hEnt.le (sub_nonneg.mpr hs)
      nlinarith
    have hBscaled : -ε < -(B n / (k : ℝ)) := by linarith
    have hrate :
        margin - 2 * ε <
          s * (D n / (k : ℝ)) -
            (1 - s) * (E n / (k : ℝ)) - B n / (k : ℝ) := by
      calc
        _ = s * (d - ε) - (1 - s) * (H + ε) - ε := by
          dsimp [margin]
          ring
        _ < _ := by nlinarith [hDscaled, hEscaled, hBscaled]
    calc
      margin / 2 = margin - 2 * ε := by dsimp [ε]; ring
      _ < s * (D n / (k : ℝ)) -
          (1 - s) * (E n / (k : ℝ)) - B n / (k : ℝ) := hrate
      _ = C n / (k : ℝ) := by
        dsimp [C]
        field_simp [ne_of_gt hkR]
  have hCgap (n : ℕ)
      (hKL : |D n / (k : ℝ) - d| < ε)
      (hEnt : E n / (k : ℝ) < H + ε)
      (hBeta : B n / (k : ℝ) < ε) :
      ADSD_sameIndexGaleRate x α k s * (k : ℝ) + gap₀ < C n := by
    have hraw := (lt_div_iff₀ hkR).mp (hcoef n hKL hEnt hBeta)
    have heq :
        ADSD_sameIndexGaleRate x α k s * (k : ℝ) + gap₀ =
          (margin / 2) * (k : ℝ) := by
      dsimp [ADSD_sameIndexGaleRate, gap₀, margin, d, H]
      ring
    rw [heq]
    exact hraw
  have hgood : ∃ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (ADSD_sameIndexGaleRate x α k s *
        (((n + 1) * k : ℕ) : ℝ)) <
      G.galeValue s G.start (prefixList x ((n + 1) * k)) := by
    apply hfreqLarge.mono
    intro n hn
    rcases hn with ⟨hn₀, hKL, hEnt, hBeta⟩
    have hN₀R : (N₀ : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (Nat.le_succ_of_le hn₀)
    have hA_lt : A < (n + 1 : ℝ) * Real.log 2 * gap₀ := by
      have hbase := (div_lt_iff₀ hden).mp hThreshold
      calc
        A < (N₀ : ℝ) * (Real.log 2 * gap₀) := hbase
        _ ≤ (n + 1 : ℝ) * (Real.log 2 * gap₀) :=
          mul_le_mul_of_nonneg_right hN₀R hden.le
        _ = (n + 1 : ℝ) * Real.log 2 * gap₀ := by ring
    have hprefGap :
        0 < Real.log pref + (n + 1 : ℝ) * Real.log 2 * gap₀ := by
      linarith
    have hGaleLog :
        Real.log (G.galeValue s G.start (prefixList x ((n + 1) * k))) ≥
          Real.log pref + ((n + 1 : ℝ) * Real.log 2) * C n := by
      have hGstart : G.start = blockPrefixStart hk := rfl
      rw [hGstart]
      simpa [G, pref, C, D, E, B] using
        (ADSDSameIndexGaleEstimates.ADSD_blockLaw_log_gale_lower
          α hα hk β hβ x s n)
    have hLcast :
        (((n + 1) * k : ℕ) : ℝ) = (n + 1 : ℝ) * (k : ℝ) := by
      push_cast
      ring
    have hNlog : 0 < (n + 1 : ℝ) * Real.log 2 :=
      mul_pos (by positivity) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hscaled :
        ADSD_sameIndexGaleRate x α k s *
            (((n + 1) * k : ℕ) : ℝ) * Real.log 2 +
          ((n + 1 : ℝ) * Real.log 2) * gap₀ <
        ((n + 1 : ℝ) * Real.log 2) * C n := by
      calc
        _ = ((n + 1 : ℝ) * Real.log 2) *
            (ADSD_sameIndexGaleRate x α k s * (k : ℝ) + gap₀) := by
              rw [hLcast]
              ring
        _ < ((n + 1 : ℝ) * Real.log 2) * C n :=
          mul_lt_mul_of_pos_left (hCgap n hKL hEnt hBeta) hNlog
    have hlogbound :
        ADSD_sameIndexGaleRate x α k s *
            (((n + 1) * k : ℕ) : ℝ) * Real.log 2 <
          Real.log (G.galeValue s G.start (prefixList x ((n + 1) * k))) := by
      have hlt :
          ADSD_sameIndexGaleRate x α k s *
              (((n + 1) * k : ℕ) : ℝ) * Real.log 2 <
            Real.log pref + ((n + 1 : ℝ) * Real.log 2) * C n := by
        linarith
      exact lt_of_lt_of_le hlt hGaleLog
    have hGalePos : 0 < G.galeValue s G.start (prefixList x ((n + 1) * k)) :=
      mul_pos
        (Real.rpow_pos_of_pos
          (α.wordMass_pos hα (prefixList x ((n + 1) * k))) _)
        (G.capital_pos (blockLawGambler_positive α hα hk β hβ) _ _)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_log hGalePos]
    apply Real.exp_lt_exp.mpr
    calc
      Real.log 2 *
          (ADSD_sameIndexGaleRate x α k s *
            (((n + 1) * k : ℕ) : ℝ)) =
        ADSD_sameIndexGaleRate x α k s *
          (((n + 1) * k : ℕ) : ℝ) * Real.log 2 := by ring
      _ < Real.log (G.galeValue s G.start (prefixList x ((n + 1) * k))) :=
        hlogbound
  refine ⟨β, hβ, hrat,
    blockLawGambler_rational α hα hk β hβ hrat, hrate, hgood⟩

/-- The same common-index rational block gambler succeeds at every exponent
strictly above the fixed-block threshold. This is success in the compiled
source sense, equivalently infinite limsup of the ENNReal gale values.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (34), in the
common-index form of erratum P05. -/
theorem ADSD_sameIndex_blockLaw_gale_succeeds {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (hδ : 0 < lowerBlockDivergence x α k)
    (s : ℝ) (hs : s ≤ 1)
    (hsExp : ADSD_sameIndexGaleExponent x α k < s) :
    ∃ β : LetterDistribution (Fintype.card (Fin k → Fin b)),
      ∃ hβ : β.FullSupport,
        (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
        (blockLawGambler α hα hk β hβ).RationalWagers ∧
        (blockLawGambler α hα hk β hβ).GaleSucceeds s x ∧
        limsup (fun n : ℕ =>
          ENNReal.ofReal ((blockLawGambler α hα hk β hβ).galeValue s
            (blockPrefixStart hk) (prefixList x n))) Filter.atTop = ∞ := by
  obtain ⟨β, hβ, hrat, hG, hrate, hfreq⟩ :=
    ADSD_sameIndex_blockLaw_gale_exponential hb α hα x k hk hδ s hs hsExp
  let G := blockLawGambler α hα hk β hβ
  have hsuccess : G.GaleSucceeds s x :=
    ADSD_frequently_exponential_gale G s x k hk
      (ADSD_sameIndexGaleRate x α k s) hrate hfreq
  refine ⟨β, hβ, hrat, hG, ?_, ?_⟩
  · simpa [G] using hsuccess
  · exact (G.galeSucceeds_iff_limsup s x).mp hsuccess

end

end Agafonov

#print axioms Agafonov.ADSD_sameIndex_blockLaw_gale_exponential
#print axioms Agafonov.ADSD_sameIndex_blockLaw_gale_succeeds

