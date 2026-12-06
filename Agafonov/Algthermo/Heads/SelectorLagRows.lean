module
public import Agafonov.Algthermo.Heads.SelectorLagConditioning
public import Agafonov.Algthermo.Heads.ConditionalHitTail
@[expose] public section

/-!
# Upper tails for separated rows of selector lag bands

The conditional estimates in *Selection-based multi-head
Kamae–Weiss* (§3.9.3) can be used repeatedly along a row.
The next row entrance follows the earlier exits. Its stopped
word therefore fixes all earlier indicator values.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The band row counts only the prescribed active entries.
Each active source entrance is beyond all previous active exits. -/
def selectorLagRow {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a : ℕ → ℕ) (active : ℕ → Prop) (lag b w i : ℕ) :
    Set (SelectorCopyRoots → Fin 2) :=
  if active i then selectorPairLagBand S s g (a i) lag b w else ∅

private theorem selectorLagRow_conditional {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a : ℕ → ℕ) (active : ℕ → Prop) (lag b w : ℕ) (hLag : 0 < lag)
    (κ : ℝ≥0∞)
    (horder : ∀ i j, i < j → active i → active j → a i+2*lag < a j)
    (hbound : ∀ i, active i → ∀ v, selectorRankStop S s (2*a i) v →
      fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} ∩
        selectorPairLagBand S s g (a i) lag b w) ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v}*κ) :
    let E := selectorLagRow S s g a active lag b w
    let μ := fairRootLaw SelectorCopyRoots
    (∀ i, MeasurableSet (E i)) ∧
      (∀ j (v : Fin j → Bool), μ (hitPattern E v ∩ E j) ≤ μ (hitPattern E v)*κ) := by
  intro E μ
  have hE (i : ℕ) : MeasurableSet (E i) := by
    by_cases h : active i
    · simpa only [E,selectorLagRow,ite_eq_left h] using measurableSet_selectorPairLagBand S s g (a i) lag b w
    · simp only [E,selectorLagRow,ite_eq_right h,MeasurableSet.empty]
  refine ⟨hE,?_⟩
  intro j v
  by_cases hj : active j
  · rw [show E j = selectorPairLagBand S s g (a j) lag b w by simp only [E,selectorLagRow,ite_eq_left hj]]
    apply selectorPairLagBand_inter_le S s g (a j) lag b w hLag (hitPattern E v)
    · exact measurableSet_hitPattern E hE v
    · intro old ho x y hx hy
      have hX : selectorCopyAtRank S s g x (2*a j) old.length := by
        unfold selectorCopyAtRank
        rwa [hx]
      have hY : selectorCopyAtRank S s g y (2*a j) old.length := by
        unfold selectorCopyAtRank
        rwa [hy]
      apply forall_congr'
      intro i
      by_cases hi : active i.val
      · have hseq := horder i.val j i.isLt hi hj
        rw [show E i.val = selectorPairLagBand S s g (a i.val) lag b w by simp only [E,selectorLagRow,ite_eq_left hi]]
        exact iff_congr
          (selectorPairLagBand_congr_stop S s g (a i.val) lag b w (2*a j) old.length
            (by omega) x y hX hY (hx.trans hy.symm)) Iff.rfl
      · simp [E,selectorLagRow,hi]
    · exact hbound j hj
  · simp only [E,selectorLagRow,ite_eq_right hj,Set.inter_empty,measure_empty,zero_le]

/-- A row whose active windows are ordered and disjoint has the
conditional finite-indicator upper tail. -/
theorem selectorLagRow_tail {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a : ℕ → ℕ) (active : ℕ → Prop) (lag b w : ℕ) (hLag : 0 < lag)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (horder : ∀ i j, i < j → active i → active j → a i+2*lag < a j)
    (hbound : ∀ i, active i → ∀ v, selectorRankStop S s (2*a i) v →
      fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} ∩
        selectorPairLagBand S s g (a i) lag b w) ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v}*ENNReal.ofReal κ)
    (n : ℕ) (t : ℝ) :
    fairRootLaw SelectorCopyRoots
      {x | 2*κ*n+t ≤ (bandHitCount
        (fun i : Fin n => decide (x ∈ selectorLagRow S s g a active lag b w i.val)) : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨hE,hrow⟩ := selectorLagRow_conditional S s g a active lag b w hLag _ horder hbound
  exact conditionalHitCount_tail_real (fairRootLaw SelectorCopyRoots) _ hE κ hκ hrow n t

end
end Agafonov.Algthermo.Heads
