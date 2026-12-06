module
public import Agafonov.Algthermo.Heads.SelectorPhaseGrid
@[expose] public section

/-!
# Exceptional edges of the selected-rank phases

The finite selector-cycle grid (§3.9.3) loses only the
catch-up and terminal portions of each dyadic pair phase.
Counting the distinct grid starts bounds the loss by the
sum of the two rank widths.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

noncomputable section

/-- The grid blocks outside the regular interior of a phase
have a polynomial count, including arbitrarily short phase
intervals and terminal prefixes. -/
theorem selectorPhaseIrregular_card (j a m : ℕ)
    (hphase : ∀ b < m, copyPhase (flagBlockStart (a+b)) = j) :
    (((Finset.range m).filter (fun b => ¬ selectorPhaseRegular j (a+b))).card) ≤
      2*selectorPhaseLag j+1+selectorPhaseBudget j := by
  let R (b : ℕ) := flagBlockStart (a+b)
  let lo := 2^j-1
  let hi := 2^(j+1)-1
  let g := selectorPhaseLag j
  let p := selectorPhaseBudget j
  let U := (Finset.range m).filter (fun b => R b ≤ lo+2*g)
  let V := (Finset.range m).filter (fun b => hi ≤ R b+p)
  have hR : Function.Injective R :=
    (flagBlockStart_strictMono.comp (fun i j h => Nat.add_lt_add_left h a)).injective
  have hphaseBounds (b : ℕ) (hb : b < m) : lo ≤ R b ∧ R b < hi := by
    have H := copyPhase_bounds (R b)
    rw [hphase b hb] at H
    have hp := Nat.two_pow_pos (j+1)
    dsimp only [lo,hi]
    omega
  have hU : U.card ≤ 2*g+1 := by
    have hsub : U.image R ⊆ Finset.Icc lo (lo+2*g) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hm,hmap⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(hphaseBounds i (Finset.mem_range.mp hm)).1,hmap⟩
    have H := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hR,Nat.card_Icc] at H
    omega
  have hV : V.card ≤ p := by
    have hsub : V.image R ⊆ Finset.Ico (hi-p) hi := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hm,hmap⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega,(hphaseBounds i (Finset.mem_range.mp hm)).2⟩
    have H := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hR,Nat.card_Ico] at H
    omega
  have hcover : ((Finset.range m).filter (fun b => ¬ selectorPhaseRegular j (a+b))) ⊆ U∪V := by
    intro b hb
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hb
    change ¬ (lo+2*g < R b ∧ R b+p < hi) at hn
    push Not at hn
    by_cases h : R b ≤ lo+2*g
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hn (lt_of_not_ge h)⟩)
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hU hV))

end
end Agafonov.Algthermo.Heads
