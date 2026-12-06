module
public import Agafonov.Algthermo.Heads.WeightedBlockPair
public import Agafonov.Algthermo.Heads.RejoiningLocalAtoms
@[expose] public section

/-!
# Additive atoms of the uniform input law in a closed class

The selector-cycle duration estimate and the blind feedback
occupation estimate use the same finite-word argument. Equal
length words with different integer weights and the same exit
state give a fair sign that changes the additive statistic.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped ENNReal Classical

noncomputable section

/-- Read a binary letter in a fixed closed class. -/
def finiteClassStep {Q : Type} (step : Q → Fin 2 → Q)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C) (b : Fin 2) : C :=
  ⟨step s.val b,hC.2.1 s.val s.property b⟩

/-- The finite class lift has the original ending state. -/
theorem finiteClass_foldl_val {Q : Type} (step : Q → Fin 2 → Q)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C) (w : List (Fin 2)) :
    (w.foldl (finiteClassStep step hC) s).val = w.foldl step s.val := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (finiteClassStep step hC s b)

/-- Read a complete block of data in the class. -/
def finiteClassBlockStep {Q : Type} (step : Q → Fin 2 → Q)
    {C : Finset Q} (hC : ClosedLetterClass step C) (L : ℕ)
    (s : C) (w : Fin L → Fin 2) : C :=
  (List.ofFn w).foldl (finiteClassStep step hC) s

/-- The integer sum accumulated over one complete block. -/
def finiteClassBlockWeight {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (L : ℕ)
    (s : C) (w : Fin L → Fin 2) : ℤ :=
  rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
    (fun _ => 0) s (List.ofFn w)

private theorem finiteClassPath_cast {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    {C : Finset Q} (hC : ClosedLetterClass step C) (s : C) (w : List (Fin 2)) :
    (rejoiningPathWeight (finiteClassStep step hC) (fun q => wt q.val)
      (fun _ => 0) s w : ℝ) = walkWeight step (fun q b => wt q b) s.val w := by
  induction w generalizing s with
  | nil => simp [rejoiningPathWeight,walkWeight]
  | cons b w ih =>
    simp only [rejoiningPathWeight,Int.cast_add,ih,finiteClassStep,walkWeight]

/-- Failure of a drift potential implies a uniform atom estimate
on complete uniform blocks, with any fixed terminal contribution. -/
theorem finiteClassBlock_atom {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    (C : Finset Q) (hC : ClosedLetterClass step C)
    (hbad : ¬ ∃ d : ℝ, ∃ V : Q → ℝ, ∀ q ∈ C, ∀ a, (wt q a : ℝ) = d+V (step q a)-V q) :
    ∃ L : ℕ, 0 < L ∧ ∃ D : ℝ, 0 < D ∧ ∀ s : C, ∀ (terminal : C → ℤ) (n : ℕ) (y : ℤ),
      finiteUniformLaw (Fin n → Fin L → Fin 2)
        {w | rejoiningPathWeight (finiteClassBlockStep step hC L) (finiteClassBlockWeight step wt hC L)
          terminal s (List.ofFn w) = y} ≤ ENNReal.ofReal (D/Real.sqrt ((n : ℝ)+1)) := by
  obtain ⟨L,hL,d,hd,hpair⟩ := weightedBlockPair_of_no_potential step (fun q b => wt q b) C hC hbad
  have H (s : C) := hpair s.val s.property
  choose u v hu hv hjoin hwt using H
  let U (s : C) (i : Fin L) := (u s).get (Fin.cast (hu s).symm i)
  let V (s : C) (i : Fin L) := (v s).get (Fin.cast (hv s).symm i)
  have hU (s : C) : List.ofFn (U s) = u s := by
    apply List.ext_getElem (by simp [hu s])
    intro i hi hj
    simp only [List.getElem_ofFn,U,List.get_eq_getElem,Fin.val_cast]
  have hV (s : C) : List.ofFn (V s) = v s := by
    apply List.ext_getElem (by simp [hv s])
    intro i hi hj
    simp only [List.getElem_ofFn,V,List.get_eq_getElem,Fin.val_cast]
  let step' := finiteClassBlockStep step hC L
  let wt' := finiteClassBlockWeight step wt hC L
  have hcast (s : C) : ((wt' s (V s)-wt' s (U s) : ℤ) : ℝ) = d := by
    unfold wt' finiteClassBlockWeight
    rw [Int.cast_sub,hU,hV,finiteClassPath_cast,finiteClassPath_cast]
    exact hwt s
  have hne (s : C) : U s ≠ V s := by
    intro h
    have H := hcast s
    rw [h,sub_self,Int.cast_zero] at H
    exact hd H.symm
  have hsame (s : C) : step' s (U s) = step' s (V s) := by
    apply Subtype.ext
    unfold step' finiteClassBlockStep
    rw [hU,hV,finiteClass_foldl_val,finiteClass_foldl_val,hjoin]
  obtain ⟨s₀,hs₀⟩ := hC.1
  let δ := wt' ⟨s₀,hs₀⟩ (V ⟨s₀,hs₀⟩)-wt' ⟨s₀,hs₀⟩ (U ⟨s₀,hs₀⟩)
  have hδ : δ ≠ 0 := by
    intro he
    exact hd ((hcast ⟨s₀,hs₀⟩).symm.trans (by exact_mod_cast he))
  have hinc (s : C) : wt' s (V s)-wt' s (U s) = δ := by
    exact_mod_cast (hcast s).trans (hcast ⟨s₀,hs₀⟩).symm
  let c := Fintype.card (Fin L → Fin 2)
  have hc : 0 < c := Fintype.card_pos
  refine ⟨L,hL,2*(c : ℝ)+Real.sqrt (4*(c : ℝ)),by positivity,?_⟩
  intro s t n y
  have h := rejoiningLocalAtom_le step' wt' t U V hne hsame δ hδ hinc s n y
  apply h.trans
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.exp_nonneg _),add_comm]
  exact ENNReal.ofReal_le_ofReal (rejoiningAtom_bound_sqrt c n hc)

end
end Agafonov.Algthermo.Heads
