module
public import Agafonov.Algthermo.Heads.SelectorCopiedWindow
public import Agafonov.Algthermo.Heads.SelectorTimeAtoms
@[expose] public section

/-!
# Point masses under selector rank copying

For the unbalanced selector source, the stopped-prefix transport
and the independent-input atom estimate give a conditional atom
bound for the physical duration of a copied window.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The source reaches the intermediate retained rank after
extending the fixed earlier word, and its next window of the
specified rank length has physical duration m. -/
def selectorCopiedDuration {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a p m : ℕ) (v : List (Fin 2)) : Set (SelectorCopyRoots → Fin 2) :=
  {z | ∃ u, selectorRankStop S s (2*(a+p)) u ∧ (∃ w, u = v++w) ∧
    freshQueryWord (selectorCopyRoot S s g) z u.length = u ∧
    selectorCausalAtRank S (S.run s u)
      (fun i => z (.inl (rankCopyRoot g (2*(a+p)+i))))
      (fun i => z (.inr (u.length-2*(a+p)+i))) (2*p) m}

/-- Given a prefix stopping inside the unbalanced class, the
normalized copied-duration point bound is uniform in the prefix
and in the prescribed physical time. -/
theorem selectorCopiedDuration_atom {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : Fin q), s ∈ C → ∀ (g : ℕ → ℕ) (a p m : ℕ)
      (v : List (Fin 2)), (S.select s v).length = 2*a →
      (∀ i < p, rankCopyRoot g (2*(a+p+i)+1) = .inl (a+i)) →
      fairRootLaw SelectorCopyRoots (selectorCopiedDuration S s g a p m v) ≤
        fairRootLaw SelectorCopyRoots {z | freshQueryWord (selectorCopyRoot S s g) z v.length = v} *
          (q : ℝ≥0∞)*ENNReal.ofReal (B/Real.sqrt (((2*p : ℕ) : ℝ)+1)) := by
  obtain ⟨B,hB,hA⟩ := selectorRankTime_atom S C hC z hz hk hbad
  refine ⟨B,hB,?_⟩
  intro s hs g a p m v hv hcopy
  let b := ENNReal.ofReal (B/Real.sqrt (((2*p : ℕ) : ℝ)+1))
  have hmass := selectorCopiedWindow_event_le S C hC s hs g a p m v hv hcopy
  apply hmass.trans
  have hsum : ((2 : ℝ≥0∞)⁻¹)^p *
      (∑ e : C, ∑ u : Fin p → Fin 2, rootTestFraction (selectorCopiedWindowTest S p m e.val u)) ≤
        (q : ℝ≥0∞)*b := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _e : C, b := Finset.sum_le_sum (fun e _ => by
        rw [selectorCopiedWindow_uniform_average]
        exact hA e.val e.property (2*p) m)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
        have hc : C.card ≤ q := by simpa using Finset.card_le_univ C
        have hc' : (C.card : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hc
        exact mul_le_mul_left hc' b
  simpa only [mul_assoc] using mul_le_mul_right hsum
    (fairRootLaw SelectorCopyRoots {z | freshQueryWord (selectorCopyRoot S s g) z v.length = v})

end
end Agafonov.Algthermo.Heads
