module
public import Agafonov.Algthermo.Heads.SelectorCorridor
@[expose] public section

/-!
# Reconstructing the exterior of a hidden source interval

The noncontact estimate of *Selection-based multi-head Kamae–Weiss*
(§3.14.14) skips one physical source interval and guesses the
selector's full exit. Before the target block, earlier copies draw
only from outside the hidden selected-rank interval.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- Two finite words have the same length and agree on every
coordinate outside the specified half-open interval. -/
def maskedWordAgreement {A : Type*} (lo hi : ℕ) (u v : List A) : Prop :=
  u.length = v.length ∧ ∀ j, j < lo ∨ hi ≤ j → u[j]? = v[j]?

/-- Appending the same word preserves a masked agreement. -/
theorem maskedWordAgreement_append {A : Type*} (lo hi : ℕ) {u v : List A}
    (h : maskedWordAgreement lo hi u v) (w : List A) :
    maskedWordAgreement lo hi (u++w) (v++w) := by
  refine ⟨by simp only [List.length_append,h.1],?_⟩
  intro j hj
  by_cases ht : j < u.length
  · have ht' : j < v.length := by rwa [← h.1]
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht']
    exact h.2 j hj
  · have ht' : v.length ≤ j := h.1 ▸ le_of_not_gt ht
    rw [List.getElem?_append_right (le_of_not_gt ht),List.getElem?_append_right ht',h.1]

/-- The full exit and exterior words agree after the source hole.
The hidden selected ranks and hidden physical cells may differ. -/
structure CorridorMaskedAgreement {Q : Type} (a b r s : ℕ) (x y : CorridorTrace Q) : Prop where
  /-- The guessed control equals the actual exit control. -/
  state : x.state = y.state
  /-- The guessed relative trailer position equals the actual one. -/
  tail : x.tail = y.tail
  /-- The written physical words differ only in the hidden source interval. -/
  leader : maskedWordAgreement a b x.leader y.leader
  /-- The selected words differ only in the corresponding retained interval. -/
  selected : maskedWordAgreement r s x.selected y.selected

/-- A replay step that draws an exterior selected root emits the
same letter from either continuation of a masked source interval. -/
theorem corridorLetter_masked_eq {Q : Type} (R : SelectionRule 2 1 Q)
    (source : ℕ → Option ℕ) (fresh : Fin 2) (a b r s : ℕ) (x y : CorridorTrace Q)
    (h : CorridorMaskedAgreement a b r s x y)
    (hsource : R.accepts x.state = true → ∀ j, source x.selected.length = some j → j < r ∨ s ≤ j) :
    corridorLetter R source fresh x = corridorLetter R source fresh y := by
  unfold corridorLetter
  rw [h.state,h.selected.1]
  by_cases hc : R.accepts y.state = true
  · rw [ite_eq_left hc,ite_eq_left hc]
    cases he : source y.selected.length with
    | none => rfl
    | some j =>
        have haccept : R.accepts x.state = true := h.state.symm ▸ hc
        have hj := hsource haccept j (h.selected.1.symm ▸ he)
        change x.selected[j]?.getD fresh = y.selected[j]?.getD fresh
        rw [h.selected.2 j hj]
  · rw [ite_eq_right hc,ite_eq_right hc]

/-- Replaying a common fresh letter from matched full exits
preserves all exterior physical and retained coordinates. -/
theorem corridorStep_masked_agrees {Q : Type} (R : SelectionRule 2 1 Q)
    (side : ℕ → Fin 2) (source : ℕ → Option ℕ) (fresh : Fin 2)
    (a b r s : ℕ) (x y : CorridorTrace Q) (h : CorridorMaskedAgreement a b r s x y)
    (hsource : R.accepts x.state = true → ∀ j, source x.selected.length = some j → j < r ∨ s ≤ j) :
    CorridorMaskedAgreement a b r s (corridorStep R side source fresh x)
      (corridorStep R side source fresh y) := by
  let c := corridorLetter R source fresh y
  have hc : corridorLetter R source fresh x = c := corridorLetter_masked_eq R source fresh a b r s x y h hsource
  let d := R.step y.state (fun _ => side y.tail,c)
  have hd : R.step x.state (fun _ => side x.tail,corridorLetter R source fresh x) = d := by
    rw [h.state,h.tail,hc]
  refine ⟨?_,?_,?_,?_⟩
  · change (R.step x.state (fun _ => side x.tail,corridorLetter R source fresh x)).1 = d.1
    rw [hd]
  · change x.tail+((R.step x.state (fun _ => side x.tail,corridorLetter R source fresh x)).2 0).toNat =
      y.tail+(d.2 0).toNat
    rw [hd,h.tail]
  · change maskedWordAgreement a b (x.leader++[corridorLetter R source fresh x]) (y.leader++[c])
    rw [hc]
    exact maskedWordAgreement_append a b h.leader [c]
  · change maskedWordAgreement r s
      (if R.accepts x.state then x.selected++[corridorLetter R source fresh x] else x.selected)
      (if R.accepts y.state then y.selected++[c] else y.selected)
    rw [h.state,hc]
    by_cases ha : R.accepts y.state = true
    · rw [ite_eq_left ha,ite_eq_left ha]
      exact maskedWordAgreement_append r s h.selected [c]
    · rw [ite_eq_right ha,ite_eq_right ha]
      exact h.selected

/-- Any common continuation using only exterior copy references
reconstructs the old physical view and the whole selector exit. -/
theorem corridorReplay_masked_agrees {Q : Type} (R : SelectionRule 2 1 Q)
    (side : ℕ → Fin 2) (source : ℕ → Option ℕ) (a b r s : ℕ)
    (x y : CorridorTrace Q) (h : CorridorMaskedAgreement a b r s x y)
    (hsource : ∀ i j, source i = some j → j < r ∨ s ≤ j) (w : List (Fin 2)) :
    CorridorMaskedAgreement a b r s
      (w.foldl (fun t c => corridorStep R side source c t) x)
      (w.foldl (fun t c => corridorStep R side source c t) y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons c w ih =>
      exact ih _ _ (corridorStep_masked_agrees R side source c a b r s x y h
        (fun _ => hsource x.selected.length))

end Agafonov.Algthermo.Heads
