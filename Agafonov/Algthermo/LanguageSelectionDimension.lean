import Agafonov.Algthermo.SelectionOutputRate

namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- Proper language selection preserves ordinary normality at full
adaptive dimension and satisfies the sharp density-dependent bound. -/
theorem languageSelection : LanguageSelectionStatement := by
  intro b h hb hh q G L hL x
  let P : ℕ → Prop := fun n => history G x n ∈ L
  change PositiveDensity P →
    (DimensionNormal h x → IsNormal (output x P)) ∧
    1 - (1 - adim h {x}) / liminf (frequency P) atTop ≤ dimH 1 {output x P}
  intro hP
  let y := output x P
  let δ := liminf (frequency P) atTop
  let d := adim h {x}
  have hδ : 0 < δ := (positiveDensity_liminf_bounds P hP).1
  have hd : d ≤ 1 := adim_le_one hb hh {x}
  have hd0 : 0 ≤ 1 - d := sub_nonneg.mpr hd
  have hyDim : adim 1 {y} = dimH 1 {y} := (oneHeadDimension hb {y}).1
  have hbound : 1 - (1 - d) / δ ≤ dimH 1 {y} := by
    by_cases hnonpos : 1 - (1 - d) / δ ≤ 0
    · exact hnonpos.trans (dimH_nonneg {y})
    · apply le_of_not_gt
      intro hbad
      have hright : 1 - (1 - d) / δ ≤ 1 :=
        sub_le_self _ (div_nonneg hd0 hδ.le)
      obtain ⟨t, htdim, htbound⟩ := exists_between hbad
      have ht0 : 0 ≤ t := (dimH_nonneg {y}).trans htdim.le
      have htone : t < 1 := htbound.trans_le hright
      have hlt : adim 1 {y} < t := by
        rw [hyDim]
        exact htdim
      have hne : (adaptiveSuccessParameters 1 ({y} : Set (ℕ → Fin b))).Nonempty :=
        ⟨2, adaptiveParameters_above_one hb (by decide) {y} (by norm_num)⟩
      change sInf (adaptiveSuccessParameters 1 ({y} : Set (ℕ → Fin b))) < t at hlt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hlt
      rcases hs with ⟨_, _, r, _, H, c, hc, hsuccess⟩
      obtain ⟨F, hpos, hgain⟩ :=
        exists_positiveSelectionCapital hb H y c s t hc hst (hsuccess y (by simp))
      have hgap : (1 - d) / δ < 1 - t := by
        calc
          _ = 1 - (1 - (1 - d) / δ) := by ring
          _ < _ := sub_lt_sub_left htbound 1
      have hratio : (1 - d) / (1 - t) < δ := by
        apply (div_lt_iff₀ (sub_pos.mpr htone)).mpr
        calc
          1 - d < (1 - t) * δ := (div_lt_iff₀ hδ).mp hgap
          _ = δ * (1 - t) := mul_comm _ _
      obtain ⟨ε, hεlo, hεhi⟩ := exists_between hratio
      have hε : 0 < ε := (div_nonneg hd0 (sub_nonneg.mpr htone.le)).trans_lt hεlo
      have hmargin : 1 - d < ε * (1 - t) :=
        (div_lt_iff₀ (sub_pos.mpr htone)).mp hεlo
      have hupper : d ≤ 1 - (1 - t) * ε :=
        selectionOutputRate_adim_le hb hh G L hL x hP F hpos
          t ε ht0 htone hε hεhi hgain
      have hstrict : 1 - (1 - t) * ε < d := by
        calc
          _ = 1 - ε * (1 - t) := by ring
          _ < 1 - (1 - d) := sub_lt_sub_left hmargin 1
          _ = d := by ring
      exact (not_lt_of_ge hupper) hstrict
  change (DimensionNormal h x → IsNormal y) ∧
    1 - (1 - d) / δ ≤ dimH 1 {y}
  refine ⟨?_, hbound⟩
  intro hx
  have hdOne : d = 1 := hx
  have hyLower : 1 ≤ dimH 1 {y} := by
    simpa only [hdOne, sub_self, zero_div, sub_zero] using hbound
  have hyOne : dimH 1 {y} = 1 :=
    le_antisymm (dimH_le_one hb (by decide) {y}) hyLower
  rw [dimH_one_eq_finiteStateDimension hb y] at hyOne
  exact (finiteStateDimension_uniform_eq_one_iff_normal hb y).mp hyOne

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.languageSelection
