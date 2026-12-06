module
public import Agafonov.Algthermo.Affine.NormalSelection
public import Agafonov.Algthermo.Affine.RankObstruction
public import Agafonov.Algthermo.Affine.RankPatchSufficiency
@[expose] public section

/-!
# Infinite-order affine point selection

The ordinary-output entropy criterion and the rank-cover characterization
give Theorem III and Corollary V(b) of note 35.
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Affine

/-- Universal joint affine normality of the output is characterized by
finite rank covers and zero affine-past entropy. -/
theorem InfiniteOrderSelection_holds : InfiniteOrderSelectionStatement := by
  intro e he hg
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hn
      obtain ⟨x, hx, hbad⟩ := exists_jointAll_not_jointNormal_of_not_comparable he hn
      exact hbad 2 (by decide) (h 2 (by decide) x hx 2 (by decide))
    · apply (NormalOutput_holds e he hg).mp
      intro b hb x hx
      exact (oneSlope hb _).mp (h b hb x hx 1 (by decide))
  · rintro ⟨hc, hz⟩
    let z := Kamae1973.rangeIndicator e
    have hfin : pastEntropy (finTwoEquiv.symm ∘ z) = 0 :=
      (boolPastEntropy_finTwo z).trans hz
    have hao : AffineOrthogonal z :=
      (boolAffineOrthogonal_finTwo z).mp ((AffineEntropy_holds 2 _).mpr hfin)
    exact preservesOrder_none_none_of_comparableRanks_of_AO he hg hc hao

/-- For jointly affine-normal inputs, any output order at least two
already tests preservation at every finite affine order. -/
theorem InfiniteOrderSqueeze_holds : InfiniteOrderSqueezeStatement := by
  intro e he hg h hh
  constructor
  · intro H
    have hc : ComparableRanks e := by
      by_contra hn
      obtain ⟨x, hx, hbad⟩ := exists_jointAll_not_jointNormal_of_not_comparable he hn
      exact hbad h hh (H 2 (by decide) x hx)
    have hz : pastEntropy (Kamae1973.rangeIndicator e) = 0 := by
      apply (NormalOutput_holds e he hg).mp
      intro b hb x hx
      exact (oneSlope hb _).mp (affineOrder (show 1 ≤ h by omega) (H b hb x hx))
    exact (InfiniteOrderSelection_holds e he hg).mpr ⟨hc, hz⟩
  · intro H b hb x hx
    exact H b hb x hx h (by omega)

end Agafonov.Algthermo
