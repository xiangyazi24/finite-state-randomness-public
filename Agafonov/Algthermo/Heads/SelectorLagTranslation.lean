module
public import Agafonov.Algthermo.SelectorLagBands
@[expose] public section

/-!
# Contacts after a fixed physical clock translation

The absolute initial offset of the two prescribed adaptive
worlds can be linear in the stage length. In the contact bound
of *Selection-based multi-head Kamae–Weiss* (§3.14), the
number of delay bands uses only the range of the fluctuations.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- A fixed lower endpoint can be translated out of the
delay range for every monotone watched lag simultaneously. -/
theorem selectorLag_translatedContacts_le {h : ℕ} (eligible : ℕ → Prop)
    (lag : ℕ → ℕ) (g : Fin h → ℕ → ℕ) (N w base R : ℕ) (hw : 0 < w) (hg : ∀ i, Monotone (g i))
    (hlag : ∀ t < N, eligible t → base ≤ lag t ∧ lag t ≤ base+R)
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ a L z : ℕ, a+L ≤ N →
      (((Finset.Ico a (a+L)).filter (fun t => eligible t ∧ z ≤ lag t ∧ lag t < z+4*w)).card : ℝ) ≤ p*L+e) :
    (((Finset.range N).filter
      (fun t => eligible t ∧ ∃ i : Fin h, lag t ≤ g i t+w ∧ g i t ≤ lag t+w)).card : ℝ) ≤
      (h : ℝ)*(p*N+((R/(2*w)+1 : ℕ) : ℝ)*e) := by
  let L (t : ℕ) := lag t-base
  let G (i : Fin h) (t : ℕ) := g i t-base
  have hG (i : Fin h) : Monotone (G i) := fun _ _ hab => Nat.sub_le_sub_right (hg i hab) _
  have hL (t : ℕ) (ht : t < N) (he : eligible t) : L t ≤ R := by have := hlag t ht he; unfold L; omega
  have hl (a d z : ℕ) (h : a+d ≤ N) :
      (((Finset.Ico a (a+d)).filter (fun t => eligible t ∧ z ≤ L t ∧ L t < z+4*w)).card : ℝ) ≤ p*d+e := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hlocal a d (z+base) h)
    intro t ht
    obtain ⟨hi,he,hlo,hhi⟩ := Finset.mem_filter.mp ht
    have ht' := (Finset.mem_Ico.mp hi).2.trans_le h
    have H := (hlag t ht' he).1
    refine Finset.mem_filter.mpr ⟨hi,he,?_,?_⟩ <;> unfold L at hlo hhi <;> omega
  have hsub : ((Finset.range N).filter
      (fun t => eligible t ∧ ∃ i : Fin h, lag t ≤ g i t+w ∧ g i t ≤ lag t+w)) ⊆
      ((Finset.range N).filter (fun t => eligible t ∧ ∃ i : Fin h, L t ≤ G i t+w ∧ G i t ≤ L t+w)) := by
    intro t ht
    obtain ⟨hi,he,i,hlo,hhi⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hi,he,i,by unfold L G; omega,by unfold L G; omega⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (selectorLag_anyContacts_le eligible L G N w R hw hG hL p e hp he hl)

end Agafonov.Algthermo.Heads
