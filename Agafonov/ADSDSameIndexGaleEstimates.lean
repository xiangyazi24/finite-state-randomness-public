import Agafonov.ADSDSameIndexBlockLaw
import Agafonov.BlockCapitalScore
import Agafonov.BlockLawGamblerPrefactor
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Same-index block-gale estimates

This module supplies the fixed-block entropy, likelihood, and gale estimates
used in the common-index repair of Equation (34) of Huang, Lutz, Mayordomo,
and Stull, *Asymptotic Divergences and Strong Dichotomy* (2021).
The estimates use the positive rational block law from the corrected
same-index construction and the positive partial-block prefactor.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- The exponent threshold obtained from the lower fixed-block divergence
and the upper fixed-block entropy. -/
def ADSD_sameIndexGaleExponent {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b) (k : ℕ) : ℝ :=
  upperBlockEntropy x k /
    (upperBlockEntropy x k + (lowerBlockDivergence x α k).toReal / (k : ℝ))

/-- The positive rate left after paying the entropy contribution to the
alpha-s-gale exponent, with room for the fixed partial-block prefactor. -/
def ADSD_sameIndexGaleRate {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b) (k : ℕ) (s : ℝ) : ℝ :=
  (s * ((lowerBlockDivergence x α k).toReal / (k : ℝ)) -
    (1 - s) * upperBlockEntropy x k) / 4

namespace ADSDSameIndexGaleEstimates

private theorem ADSD_lowerBlockDivergence_ne_top {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (k : ℕ) :
    lowerBlockDivergence x α k ≠ ∞ := by
  let c : ℝ := α.maxLetterInformation (by omega)
  have hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a) := by
    intro a
    simpa [c] using α.maxLetterInformation_bound hα (by omega) a
  have hupper : upperBlockDivergence x α k ≤
      ENNReal.ofReal (c * (k : ℝ)) := by
    unfold upperBlockDivergence
    exact limsup_le_of_le (h := Filter.Eventually.of_forall
      (fun n => blockKL_le_of_log_bound α hα x c hc k n))
  have hlow : lowerBlockDivergence x α k ≤ upperBlockDivergence x α k :=
    liminf_le_limsup
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlow.trans hupper)

private theorem ADSD_upperBlockEntropy_nonneg {b : ℕ}
    (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k) :
    0 ≤ upperBlockEntropy x k := by
  let u : ℕ → ℝ := fun n => (empiricalBlockLaw x k n).entropyBits
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    refine Filter.isBoundedUnder_of
      ⟨(Fintype.card (Fin k → Fin b) : ℝ) / Real.log 2, fun n => ?_⟩
    exact ADSD_entropyBits_le_card (empiricalBlockLaw x k n)
  have hlim_nonneg : 0 ≤ limsup u Filter.atTop :=
    Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall (fun n =>
        LetterDistribution.entropyBits_nonneg (empiricalBlockLaw x k n))) hbdd
  unfold upperBlockEntropy
  exact div_nonneg hlim_nonneg (by exact_mod_cast hk.le)

private theorem ADSD_sameIndex_lowerRate_pos {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (hδ : 0 < lowerBlockDivergence x α k) :
    0 < (lowerBlockDivergence x α k).toReal / (k : ℝ) := by
  have hfinite := ADSD_lowerBlockDivergence_ne_top hb α hα x k
  have hreal : 0 < (lowerBlockDivergence x α k).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hδ, lt_top_iff_ne_top.mpr hfinite⟩
  exact div_pos hreal (by exact_mod_cast hk)

private theorem ADSD_sameIndexGaleExponent_nonneg {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (hδ : 0 < lowerBlockDivergence x α k) :
    0 ≤ ADSD_sameIndexGaleExponent x α k := by
  have hH := ADSD_upperBlockEntropy_nonneg x k hk
  have hD := ADSD_sameIndex_lowerRate_pos hb α hα x k hk hδ
  unfold ADSD_sameIndexGaleExponent
  exact div_nonneg hH (le_of_lt (add_pos_of_nonneg_of_pos hH hD))

/-- A strict exponent margin gives both a positive exponent and a positive
per-symbol rate after the entropy contribution. This is the threshold
calculation for Equation (34) of ADSD. -/
theorem ADSD_sameIndex_margin_pos {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (k : ℕ) (hk : 0 < k)
    (hδ : 0 < lowerBlockDivergence x α k)
    (s : ℝ)
    (hs : ADSD_sameIndexGaleExponent x α k < s) :
    0 < s ∧
      0 < s * ((lowerBlockDivergence x α k).toReal / (k : ℝ)) -
        (1 - s) * upperBlockEntropy x k := by
  have hH := ADSD_upperBlockEntropy_nonneg x k hk
  have hD := ADSD_sameIndex_lowerRate_pos hb α hα x k hk hδ
  have hden : 0 < upperBlockEntropy x k +
      (lowerBlockDivergence x α k).toReal / (k : ℝ) :=
    add_pos_of_nonneg_of_pos hH hD
  have hfrac :
      upperBlockEntropy x k <
        s * (upperBlockEntropy x k +
          (lowerBlockDivergence x α k).toReal / (k : ℝ)) := by
    apply (div_lt_iff₀ hden).mp
    simpa [ADSD_sameIndexGaleExponent] using hs
  have hspos : 0 < s :=
    lt_of_le_of_lt
      (ADSD_sameIndexGaleExponent_nonneg hb α hα x k hk hδ) hs
  exact ⟨hspos, by nlinarith⟩

private theorem ADSD_aligned_wordMass_product {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) (k n : ℕ) :
    α.wordMass (prefixList x (n * k)) =
      ∏ i ∈ Finset.range n,
        α.wordMass (prefixList (fun j => x (i * k + j)) k) := by
  induction n with
  | zero =>
      simp [prefixList]
  | succ n ih =>
      rw [Nat.succ_mul, prefix_add, LetterDistribution.wordMass_append,
        ih, Finset.prod_range_succ]

private theorem ADSD_empiricalBlock_entropy_sum {b k : ℕ}
    (x : ℕ → Fin b) (n : ℕ) :
    (empiricalBlockLaw x k n).entropyBits =
      -(∑ w : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)) *
          Real.log ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) /
            (n + 1))) / Real.log 2 := by
  unfold LetterDistribution.entropyBits
  apply congrArg (fun z : ℝ => -z / Real.log 2)
  rw [← (blockWordEquiv b k).symm.sum_comp
    (fun i : Fin (Fintype.card (Fin k → Fin b)) =>
      (empiricalBlockLaw x k n).prob i *
        Real.log ((empiricalBlockLaw x k n).prob i))]
  apply Finset.sum_congr rfl
  intro w _hw
  simp [empiricalBlockLaw]

private theorem ADSD_empiricalBlock_crossEntropy {b k : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (n : ℕ) :
    (empiricalBlockLaw x k n).entropyBits +
      (blockKL x α k n).toReal =
      -(∑ w : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)) *
          Real.log (α.wordMass (List.ofFn w))) / Real.log 2 := by
  have hkl := blockKL_finite_value x α k n
    (blockKL_ne_top_of_fullSupport x α hα k n)
  rw [ADSD_empiricalBlock_entropy_sum (x := x) n, hkl]
  let p : (Fin k → Fin b) → ℝ := fun w =>
    (stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)
  let q : (Fin k → Fin b) → ℝ := fun w =>
    α.wordMass (List.ofFn w)
  change -(∑ w, p w * Real.log (p w)) / Real.log 2 +
      (∑ w, p w * Real.log (p w / q w)) / Real.log 2 =
    -(∑ w, p w * Real.log (q w)) / Real.log 2
  have hterm (w : Fin k → Fin b) :
      p w * Real.log (p w / q w) - p w * Real.log (p w) =
        -(p w * Real.log (q w)) := by
    by_cases hp : p w = 0
    · simp [hp]
    · have hp0 : 0 ≤ p w := by
        dsimp [p]
        positivity
      have hppos : 0 < p w := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hqpos : 0 < q w := by
        dsimp [q]
        exact α.wordMass_pos hα _
      rw [Real.log_div (ne_of_gt hppos) (ne_of_gt hqpos)]
      ring
  have hsum :
      (∑ w, p w * Real.log (p w / q w)) -
        (∑ w, p w * Real.log (p w)) =
        -(∑ w, p w * Real.log (q w)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _hw
    exact hterm w
  calc
    _ = ((∑ w, p w * Real.log (p w / q w)) -
        (∑ w, p w * Real.log (p w))) / Real.log 2 := by ring
    _ = _ := by rw [hsum]

private theorem ADSD_aligned_source_log_mass {b k : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) (n : ℕ) :
    Real.log (α.wordMass (prefixList x ((n + 1) * k))) =
      -((n + 1 : ℝ) * Real.log 2 *
        ((empiricalBlockLaw x k n).entropyBits + (blockKL x α k n).toReal)) := by
  have hpos (i : ℕ) :
      0 < α.wordMass (prefixList (fun j => x (i * k + j)) k) :=
    α.wordMass_pos hα _
  have hsample := sampledWindowSum_eq_counts x k 0 k (n + 1)
    (fun w => Real.log (α.wordMass w))
  simp only [Nat.zero_add] at hsample
  have hN : (n + 1 : ℝ) ≠ 0 := by positivity
  have hcountScale :
      (∑ w : Fin k → Fin b,
        (stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) *
          Real.log (α.wordMass (List.ofFn w))) =
      (n + 1 : ℝ) * ∑ w : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)) *
          Real.log (α.wordMass (List.ofFn w)) := by
    calc
      _ = ∑ w : Fin k → Fin b,
          ((n + 1 : ℝ) *
            (((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) /
              (n + 1)) * Real.log (α.wordMass (List.ofFn w)))) := by
        apply Finset.sum_congr rfl
        intro w _hw
        field_simp [hN]
      _ = _ := by rw [Finset.mul_sum]
  have hcross := ADSD_empiricalBlock_crossEntropy (k := k) α hα x n
  have hcross' :
      (∑ w : Fin k → Fin b,
        ((stepBlockCount x (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1)) *
          Real.log (α.wordMass (List.ofFn w))) =
      -Real.log 2 *
        ((empiricalBlockLaw x k n).entropyBits + (blockKL x α k n).toReal) := by
    have hl : Real.log 2 ≠ 0 :=
      ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    rw [hcross]
    field_simp
  rw [ADSD_aligned_wordMass_product α x k (n + 1),
    Real.log_prod (fun i _hi => ne_of_gt (hpos i)), hsample, hcountScale, hcross']
  ring

/-- A lower bound for the logarithm of the source alpha-s-gale at an aligned
prefix. It combines the block likelihood estimate with the entropy identity.
This is the analytic estimate used in the repaired Equation (34) argument. -/
theorem ADSD_blockLaw_log_gale_lower {b k : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (hk : 0 < k)
    (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (s : ℝ) (n : ℕ) :
    Real.log ((blockLawGambler α hα hk β hβ).galeValue s
      (blockPrefixStart hk) (prefixList x ((n + 1) * k))) ≥
      Real.log (blockLawGamblerPrefactor α β) +
        ((n + 1 : ℝ) * Real.log 2) *
          (s * (blockKL x α k n).toReal -
            (1 - s) * (empiricalBlockLaw x k n).entropyBits -
            ((empiricalBlockLaw x k n).klBits β).toReal) := by
  let w := prefixList x ((n + 1) * k)
  have hdiv : ((n + 1) * k) / k = n + 1 :=
    Nat.mul_div_cancel (n + 1) hk
  have hcap := blockLawGambler_log_capital_lower_bound α hα hk β hβ x ((n + 1) * k)
  rw [hdiv, alignedBlock_log_sum_eq_score x α β n] at hcap
  rw [(empiricalBlockLaw x k n).logScore_eq_KL_sub β (α.blockLaw k)
    hβ (α.blockLaw_fullSupport hα k)] at hcap
  have hGpos := blockLawGambler_positive α hα hk β hβ
  have hlog :
      Real.log ((blockLawGambler α hα hk β hβ).galeValue s
        (blockPrefixStart hk) w) =
        (1 - s) * Real.log (α.wordMass w) +
          Real.log ((blockLawGambler α hα hk β hβ).capital
            (blockPrefixStart hk) w) := by
    rw [WeightedGambler.galeValue,
      Real.log_mul (ne_of_gt
        (Real.rpow_pos_of_pos (α.wordMass_pos hα w) _))
        (ne_of_gt ((blockLawGambler α hα hk β hβ).capital_pos hGpos _ _)),
      Real.log_rpow (α.wordMass_pos hα w)]
  calc
    Real.log ((blockLawGambler α hα hk β hβ).galeValue s
        (blockPrefixStart hk) w) =
        (1 - s) * Real.log (α.wordMass w) +
          Real.log ((blockLawGambler α hα hk β hβ).capital
            (blockPrefixStart hk) w) := hlog
    _ ≥ (1 - s) * Real.log (α.wordMass w) +
        (Real.log (blockLawGamblerPrefactor α β) +
          ((n + 1 : ℝ) * Real.log 2) *
            ((blockKL x α k n).toReal -
              ((empiricalBlockLaw x k n).klBits β).toReal)) :=
      add_le_add le_rfl hcap
    _ = Real.log (blockLawGamblerPrefactor α β) +
        ((n + 1 : ℝ) * Real.log 2) *
          (s * (blockKL x α k n).toReal -
            (1 - s) * (empiricalBlockLaw x k n).entropyBits -
            ((empiricalBlockLaw x k n).klBits β).toReal) := by
      rw [ADSD_aligned_source_log_mass α hα x n]
      ring

end ADSDSameIndexGaleEstimates

end

end Agafonov

#print axioms Agafonov.ADSDSameIndexGaleEstimates.ADSD_sameIndex_margin_pos
#print axioms Agafonov.ADSDSameIndexGaleEstimates.ADSD_blockLaw_log_gale_lower

