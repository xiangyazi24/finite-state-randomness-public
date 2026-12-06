module
public import Agafonov.StrongGaleSuffixBounds
public import Agafonov.DimensionBaseline
public import Agafonov.LowerDivergenceScoreCover
public import Agafonov.ResetMixtureRealization
@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- A single positive rational finite-state gambler strongly succeeds whenever
its eventual logarithmic rate exceeds the source-mass penalty. -/
theorem exists_finiteState_gale_strongSuccess_of_lt_lowerDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (c s r : ℝ) (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (hs : s ≤ 1) (hr : 0 < r) (h : ENNReal.ofReal r < lowerDivergence x α)
    (hmargin : (1-s)*c < r) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ G.GaleSucceedsStrongly s x := by
  obtain ⟨Q, inst, G, hG, hrat, k, hk, hf⟩ :=
    exists_finiteState_block_log_rate_of_lt_lowerDivergence α hα x r hr.le h
  exact ⟨Q, inst, G, hG, hrat,
    G.galeSucceedsStrongly_of_aligned_log_rate hα hG x hc hs hmargin hk hf⟩

theorem finiteStateStrongDimension_le_of_lt_lowerDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (c s r : ℝ) (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr : 0 < r)
    (h : ENNReal.ofReal r < lowerDivergence x α) (hmargin : (1-s)*c < r) :
    finiteStateStrongDimension α x ≤ s := by
  obtain ⟨Q, inst, G, _, hrat, hsucc⟩ :=
    exists_finiteState_gale_strongSuccess_of_lt_lowerDivergence α hα x c s r hc hs1 hr h hmargin
  exact finiteStateStrongDimension_le_of_mem ⟨hs0, Q, inst, G, hrat, hsucc⟩

/-- Full support bounds lower divergence by the largest allowed source information. -/
theorem lowerDivergence_le_of_log_bound {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a)) :
    lowerDivergence x α ≤ ENNReal.ofReal c :=
  (lowerDivergence_le_upperDivergence x α).trans
    (upperDivergence_le_of_log_bound α hα x c hc0 hc)

/-- The lower-divergence strong-dimension bound, including zero divergence.
The information bound proves finiteness before applying the real projection. -/
theorem finiteStateStrongDimension_le_one_sub_lowerDivergence_of_log_bound {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (c : ℝ) (hc : 0 < c)
    (hcb : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a)) :
    finiteStateStrongDimension α x ≤ 1 - (lowerDivergence x α).toReal / c := by
  by_cases hDz : lowerDivergence x α = 0
  · simpa [hDz] using finiteStateStrongDimension_le_one hb α hα x
  have hD : 0 < lowerDivergence x α := pos_iff_ne_zero.mpr hDz
  let D := (lowerDivergence x α).toReal
  have hbound := lowerDivergence_le_of_log_bound α hα x c hc.le hcb
  have hfin : lowerDivergence x α ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hDpos : 0 < D := ENNReal.toReal_pos_iff.mpr ⟨hD, lt_top_iff_ne_top.mpr hfin⟩
  have hDc : D ≤ c := by
    have ht := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hbound
    simpa [ENNReal.toReal_ofReal hc.le] using ht
  have ha0 : 0 ≤ 1-D/c := sub_nonneg.mpr ((div_le_one hc).mpr hDc)
  have ha1 : 1-D/c < 1 := by linarith [div_pos hDpos hc]
  change finiteStateStrongDimension α x ≤ 1-D/c
  by_contra h
  have hdim : 1-D/c < finiteStateStrongDimension α x := lt_of_not_ge h
  obtain ⟨s, hslo, hshi⟩ := exists_between (lt_min hdim ha1)
  have hs0 : 0 ≤ s := ha0.trans hslo.le
  have hs1 : s < 1 := hshi.trans_le (min_le_right _ _)
  have hpenalty : (1-s)*c < D := by
    have hh := (lt_div_iff₀ hc).mp (show D/c > 1-s by linarith)
    nlinarith
  obtain ⟨r, hrl, hru⟩ := exists_between hpenalty
  have hr : 0 < r := (mul_pos (sub_pos.mpr hs1) hc).trans hrl
  have hsuccess := finiteStateStrongDimension_le_of_lt_lowerDivergence α hα x c s r
    hcb hs0 hs1.le hr ((ENNReal.ofReal_lt_iff_lt_toReal hr.le hfin).mpr hru) hrl
  exact (not_lt_of_ge hsuccess) (hshi.trans_le (min_le_left _ _))

/-- Minimum-probability specialization of the unconditional strong-dimension bound. -/
theorem finiteStateStrongDimension_le_one_sub_lowerDivergence {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    finiteStateStrongDimension α x ≤
      1 - (lowerDivergence x α).toReal / α.maxLetterInformation (by omega) :=
  finiteStateStrongDimension_le_one_sub_lowerDivergence_of_log_bound hb α hα x _
    (α.maxLetterInformation_pos hα hb) (α.maxLetterInformation_bound hα (by omega))

end
end Agafonov
