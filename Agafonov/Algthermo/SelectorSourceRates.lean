import Agafonov.Algthermo.SelectorCyclePreservation
import Agafonov.Algthermo.SelectionOutputRate

/-!
# Capital rate criterion for adaptive dimension

To establish full adaptive dimension it suffices to control every
strictly positive rational betting table. A successful gale below
unit parameter can be smoothed at the same head count and then has
strictly positive logarithmic capital rate along a cofinal sequence.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- Eventual upper bounds at every positive logarithmic rate for
positive betting tables imply full dimension, including against
tables with zero wagers. -/
theorem dimensionNormal_of_logRate_bound {b h : ℕ}
    (hb : 2 ≤ b) (hh : 0 < h) (x : ℕ → Fin b)
    (hbound : ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h-1)),
      (∀ u a, 0 < G.bet u a) →
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        Real.log (G.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) < c) :
    DimensionNormal h x := by
  change adim h {x} = 1
  apply le_antisymm (adim_le_one hb hh {x})
  apply le_of_not_gt
  intro hlt
  have hne : (adaptiveSuccessParameters h ({x} : Set (ℕ → Fin b))).Nonempty :=
    ⟨2, adaptiveParameters_above_one hb hh {x} (by norm_num : (1 : ℝ) < 2)⟩
  change sInf (adaptiveSuccessParameters h ({x} : Set (ℕ → Fin b))) < 1 at hlt
  obtain ⟨s,hs,hslt⟩ := exists_lt_of_csInf_lt hne hlt
  rcases hs with ⟨_,_,q,_,G,C,hC,hwin⟩
  obtain ⟨t,hst,ht⟩ := exists_between hslt
  obtain ⟨F,hpos,hgain⟩ :=
    exists_positiveSelectionCapital hb G x C s t hC hst (hwin x (by simp))
  have hbR : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hbR
  let c : ℝ := (1-t)*Real.log (b : ℝ)
  have hc : 0 < c := mul_pos (sub_pos.mpr ht) (Real.log_pos hbR)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hbound q F hpos c hc)
  obtain ⟨n,hn,hraw⟩ := hgain (max N 1)
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le ((le_max_right N 1).trans hn))
  have hlog := Real.log_le_log
    (Real.rpow_pos_of_pos hbpos ((1-t)*(n : ℝ))) hraw
  rw [Real.log_rpow hbpos] at hlog
  have hlow : c ≤ Real.log (F.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) := by
    apply (le_div_iff₀ hnR).2
    calc
      c * (n : ℝ) = ((1-t)*(n : ℝ))*Real.log (b : ℝ) := by
        dsimp [c]
        ring
      _ ≤ _ := hlog
  exact (not_lt_of_ge hlow) (hN n ((le_max_left N 1).trans hn))

/-- One common tape satisfying the positive-table rate estimates
at every finite positive head count is all-head normal. -/
theorem allHeadNormal_of_logRate_bound {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b)
    (hbound : ∀ h : ℕ, 0 < h →
      ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h-1)),
        (∀ u a, 0 < G.bet u a) →
        ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
          Real.log (G.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) < c) :
    AllHeadNormal x := by
  intro h hh
  exact dimensionNormal_of_logRate_bound hb hh x (hbound h hh)

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.dimensionNormal_of_logRate_bound
#print axioms Agafonov.Algthermo.allHeadNormal_of_logRate_bound
