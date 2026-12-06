module
public import Agafonov.Algthermo.Heads.SelectorLagRows
public import Agafonov.Algthermo.Heads.StrideRowOccupancy
@[expose] public section

/-!
# Summing separated rows on the selector lag grid

The lag occupation proof of *Selection-based multi-head
Kamae–Weiss* (§3.9.3) partitions each block interval by a stride
large enough to order its stopped windows. Conditional row
concentration and a finite union give the interval and band bounds.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The probability bound for a selector lag band on one grid
interval, with its first item in each stride row charged separately. -/
theorem selectorLagGrid_tail {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (A : ℕ → ℕ) (active : ℕ → Prop) (lag d b w : ℕ)
    (hLag : 0 < lag) (hd : 0 < d) (κ t : ℝ) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (horder : ∀ i j, i+d ≤ j → active i → active j → A i+2*lag < A j)
    (hbound : ∀ i, active i → ∀ v, selectorRankStop S s (2*A i) v →
      fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} ∩
        selectorPairLagBand S s g (A i) lag b w) ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v}*
          ENNReal.ofReal κ)
    (a L : ℕ) :
    let hit (x : SelectorCopyRoots → Fin 2) (i : ℕ) := x ∈ selectorLagRow S s g A active lag b w i
    fairRootLaw SelectorCopyRoots {x |
      2*κ*(L : ℝ)+(d : ℝ)*(t+1) <
        (((Finset.Ico a (a+L)).filter (hit x)).card : ℝ)} ≤
      (d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  intro hit
  let n (r : Fin d) := (L-1-r.val)/d
  let idx (r : Fin d) (j : ℕ) := a+r.val+(j+1)*d
  let Bad (r : Fin d) : Set (SelectorCopyRoots → Fin 2) :=
    {x | 2*κ*(n r : ℝ)+t <
      (((Finset.range (n r)).filter (fun j => hit x (idx r j))).card : ℝ)}
  have hrow (r : Fin d) : fairRootLaw SelectorCopyRoots (Bad r) ≤ ENNReal.ofReal ((2 : ℝ)^(-t)) := by
    have hstride (i j : ℕ) (hij : i < j) : idx r i+d ≤ idx r j := by
      have H := Nat.mul_le_mul_right d (show i+2 ≤ j+1 by omega)
      change a+r.val+(i+1)*d+d ≤ a+r.val+(j+1)*d
      calc
        _ = a+r.val+(i+2)*d := by ring
        _ ≤ _ := Nat.add_le_add_left H _
    have H := selectorLagRow_tail S s g (A ∘ idx r) (active ∘ idx r) lag b w hLag κ hκ
      (fun i j hij hi hj => horder _ _ (hstride i j hij) hi hj) (fun i => hbound (idx r i))
      (n r) t
    apply (measure_mono ?_).trans H
    intro x hx
    change 2*κ*(n r : ℝ)+t ≤ (bandHitCount (fun i : Fin (n r) =>
      decide (x ∈ selectorLagRow S s g (A ∘ idx r) (active ∘ idx r) lag b w i.val)) : ℝ)
    rw [bandHitCount_decide_eq_range (fun i => x ∈ selectorLagRow S s g (A ∘ idx r) (active ∘ idx r) lag b w i) (n r)]
    exact (show 2*κ*(n r : ℝ)+t <
      (((Finset.range (n r)).filter (fun j => hit x (idx r j))).card : ℝ) from hx).le
  have hcover : {x | 2*κ*(L : ℝ)+(d : ℝ)*(t+1) <
      (((Finset.Ico a (a+L)).filter (hit x)).card : ℝ)} ⊆ ⋃ r, Bad r := by
    intro x hx
    by_contra h
    have H := strideRowOccupancy_le (hit x) a L d hd (2*κ) t (by positivity) ht
      (fun r hr _ => le_of_not_gt (fun he => h (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,he⟩)))
    exact (not_lt_of_ge H) hx
  calc
    _ ≤ ∑ r, fairRootLaw SelectorCopyRoots (Bad r) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _r : Fin d, ENNReal.ofReal ((2 : ℝ)^(-t)) := Finset.sum_le_sum (fun r _ => hrow r)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- A finite union over deterministic intervals and bands
gives a bound valid before the interval or band is selected. -/
theorem selectorLagGrid_uniform_tail {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (A : ℕ → ℕ) (active : ℕ → Prop) (lag d B Z w : ℕ)
    (hLag : 0 < lag) (hd : 0 < d) (κ t : ℝ) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (horder : ∀ i j, i+d ≤ j → active i → active j → A i+2*lag < A j)
    (hbound : ∀ b ≤ Z, ∀ i, active i → ∀ v, selectorRankStop S s (2*A i) v →
      fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} ∩
        selectorPairLagBand S s g (A i) lag b w) ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v}*
          ENNReal.ofReal κ) :
    let hit (x : SelectorCopyRoots → Fin 2) (b i : ℕ) := x ∈ selectorLagRow S s g A active lag b w i
    fairRootLaw SelectorCopyRoots {x | ∃ a L b, a+L ≤ B ∧ b ≤ Z ∧
      2*κ*(L : ℝ)+(d : ℝ)*(t+1) < (((Finset.Ico a (a+L)).filter (hit x b)).card : ℝ)} ≤
        ((B+1 : ℕ) : ℝ≥0∞)^2*((Z+1 : ℕ) : ℝ≥0∞)*(d : ℝ≥0∞)*
          ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  intro hit
  let U := Fin (B+1) × Fin (B+1) × Fin (Z+1)
  let Bad (u : U) : Set (SelectorCopyRoots → Fin 2) := {x |
    2*κ*(u.2.1.val : ℝ)+(d : ℝ)*(t+1) <
      (((Finset.Ico u.1.val (u.1.val+u.2.1.val)).filter (hit x u.2.2.val)).card : ℝ)}
  have hcover : {x | ∃ a L b, a+L ≤ B ∧ b ≤ Z ∧
      2*κ*(L : ℝ)+(d : ℝ)*(t+1) < (((Finset.Ico a (a+L)).filter (hit x b)).card : ℝ)} ⊆
      ⋃ u, Bad u := by
    rintro x ⟨a,L,b,hBL,hZ,h⟩
    exact Set.mem_iUnion.mpr ⟨(⟨a,by omega⟩,⟨L,by omega⟩,⟨b,by omega⟩),h⟩
  have hrow (u : U) : fairRootLaw SelectorCopyRoots (Bad u) ≤
      (d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) :=
    selectorLagGrid_tail S s g A active lag d u.2.2.val w hLag hd κ t hκ ht horder
      (hbound u.2.2.val (Nat.le_of_lt_succ u.2.2.isLt)) u.1.val u.2.1.val
  have hcard : Fintype.card U = (B+1)^2*(Z+1) := by simp [U,pow_two,mul_assoc]
  calc
    _ ≤ ∑ u, fairRootLaw SelectorCopyRoots (Bad u) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _u : U, (d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) :=
      Finset.sum_le_sum (fun u _ => hrow u)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,Nat.cast_mul,Nat.cast_pow]
      ac_rfl

/-- Summable grid tails yield all sufficiently late interval and
band inequalities on a common full-measure event. -/
theorem selectorLagGrid_ae_uniform {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (active : ℕ → ℕ → Prop) (lag d B Z w : ℕ → ℕ)
    (hLag : ∀ j, 0 < lag j) (hd : ∀ j, 0 < d j)
    (κ t : ℕ → ℝ) (hκ : ∀ j, 0 ≤ κ j) (ht : ∀ j, 0 ≤ t j)
    (horder : ∀ j i k, i+d j ≤ k → active j i → active j k → A j i+2*lag j < A j k)
    (hbound : ∀ j b, b ≤ Z j → ∀ i, active j i → ∀ v, selectorRankStop S s (2*A j i) v →
      fairRootLaw SelectorCopyRoots ({x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} ∩
        selectorPairLagBand S s g (A j i) (lag j) b (w j)) ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v}*
          ENNReal.ofReal (κ j))
    (hsum : (∑' j, ((B j+1 : ℕ) : ℝ≥0∞)^2*((Z j+1 : ℕ) : ℝ≥0∞)*(d j : ℝ≥0∞)*
      ENNReal.ofReal ((2 : ℝ)^(-t j))) ≠ ∞) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∀ᶠ j : ℕ in atTop,
      ∀ a L b, a+L ≤ B j → b ≤ Z j →
        (((Finset.Ico a (a+L)).filter (fun i => x ∈ selectorLagRow S s g (A j) (active j)
          (lag j) b (w j) i)).card : ℝ) ≤ 2*κ j*(L : ℝ)+(d j : ℝ)*(t j+1) := by
  let Bad (j : ℕ) : Set (SelectorCopyRoots → Fin 2) := {x | ∃ a L b, a+L ≤ B j ∧ b ≤ Z j ∧
    2*κ j*(L : ℝ)+(d j : ℝ)*(t j+1) <
      (((Finset.Ico a (a+L)).filter (fun i => x ∈ selectorLagRow S s g (A j) (active j)
        (lag j) b (w j) i)).card : ℝ)}
  have hm (j : ℕ) := selectorLagGrid_uniform_tail S s g (A j) (active j) (lag j) (d j)
    (B j) (Z j) (w j) (hLag j) (hd j) (κ j) (t j) (hκ j) (ht j) (horder j) (hbound j)
  have hn : (∑' j, fairRootLaw SelectorCopyRoots (Bad j)) ≠ ∞ :=
    ne_top_of_le_ne_top hsum (tsum_le_tsum hm)
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw SelectorCopyRoots) hn] with x hx
  filter_upwards [hx] with j hj
  intro a L b hB hZ
  exact le_of_not_gt (fun h => hj ⟨a,L,b,hB,hZ,h⟩)

end
end Agafonov.Algthermo.Heads
