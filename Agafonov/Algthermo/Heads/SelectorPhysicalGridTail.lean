module
public import Agafonov.Algthermo.Heads.SelectorPhysicalClockTransfer
public import Agafonov.Algthermo.Heads.StrideRowOccupancy
@[expose] public section

/-!
# Interval occupation of the matched physical copy phase

The physical-clock proof of *Selection-based multi-head
Kamae–Weiss* (§3.14.12) partitions every interval of shared ranks
into widely separated rows. Each row has the conditional free
atom bound and its physical matching event is dominated by that
law. All endpoints and bands can then be unioned in advance.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- The fixed-interface physical clock inherits the interval
occupation tail from its equally spaced free rank rows. -/
theorem selectorPhysicalGrid_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2)
    (a b l m H k cap N M d : ℕ) (hd : 0 < d) (lo : ℤ) (width : ℕ)
    (κ τ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (P : Set (ℕ → Fin 2))
    (hcover : ∀ raw ∈ P, ∃ w : SelectorClockWords, w.1.length = N ∧ w.2.length = M ∧
      selectorClockWordsValid R (s,t) k cap w ∧ a+N ≤ b ∧ b+M ≤ H ∧
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H)
    (hrow : ∀ start n : ℕ, fairRootLaw SelectorPairedRoots {y |
      2*κ*n+τ ≤ (bandHitCount (fun i : Fin n => decide (y ∈ selectorClockBand R (s,t)
        (start+(i.val+1)*d) cap lo width)) : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ)^(-τ)))
    (start L : ℕ) :
    let hit (raw : ℕ → Fin 2) (i : ℕ) := selectorPhysicalClockHit R (tape raw) a b N M i lo width
    fairRootLaw ℕ (P ∩ {raw | 2*κ*(L : ℝ)+(d : ℝ)*(τ+1) <
      (((Finset.Ico start (start+L)).filter (hit raw)).card : ℝ)}) ≤
      (d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ)) := by
  intro hit
  let n (r : Fin d) := (L-1-r.val)/d
  let idx (r : Fin d) (j : ℕ) := start+r.val+(j+1)*d
  let E (r : Fin d) : Set (ℕ → Fin 2) := P ∩ {raw | 2*κ*(n r : ℝ)+τ <
    (((Finset.range (n r)).filter (fun i => hit raw (idx r i))).card : ℝ)}
  have hE (r : Fin d) : fairRootLaw ℕ (E r) ≤ ENNReal.ofReal ((2 : ℝ)^(-τ)) := by
    apply (selectorPhysicalClockRow_le R tape s t a b l m H k cap N M (n r) (idx r) lo width
      (2*κ*(n r : ℝ)+τ) (E r) (fun raw h => hcover raw h.1) ?_).trans
      (hrow (start+r.val) (n r))
    intro raw hraw
    change 2*κ*(n r : ℝ)+τ ≤ (bandHitCount (fun i : Fin (n r) =>
      decide (hit raw (idx r i.val))) : ℝ)
    have heq : bandHitCount (fun i : Fin (n r) => decide (hit raw (idx r i.val))) =
        ((Finset.range (n r)).filter (fun i => hit raw (idx r i))).card := by
      unfold bandHitCount
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
          decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro i hi
        obtain ⟨hin,hP⟩ := Finset.mem_filter.mp hi
        exact ⟨⟨i,Finset.mem_range.mp hin⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hP⟩,rfl⟩
    rw [heq]
    exact (show 2*κ*(n r : ℝ)+τ < (((Finset.range (n r)).filter (fun i => hit raw (idx r i))).card : ℝ) from hraw.2).le
  have hsub : P ∩ {raw | 2*κ*(L : ℝ)+(d : ℝ)*(τ+1) <
      (((Finset.Ico start (start+L)).filter (hit raw)).card : ℝ)} ⊆ ⋃ r, E r := by
    rintro raw ⟨hp,hh⟩
    by_contra hn
    have H' := strideRowOccupancy_le (hit raw) start L d hd (2*κ) τ (by positivity) hτ
      (fun r hr _ => le_of_not_gt (fun h => hn (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,hp,h⟩)))
    exact (not_lt_of_ge H') hh
  calc
    _ ≤ ∑ r, fairRootLaw ℕ (E r) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _r : Fin d, ENNReal.ofReal ((2 : ℝ)^(-τ)) := Finset.sum_le_sum (fun r _ => hE r)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Uniformity over all subintervals and signed bands in a finite
physical horizon follows by a finite union. -/
theorem selectorPhysicalGrid_uniform_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2)
    (a b l m H k cap N M d : ℕ) (hd : 0 < d) (width Z : ℕ)
    (κ τ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (P : Set (ℕ → Fin 2))
    (hcover : ∀ raw ∈ P, ∃ w : SelectorClockWords, w.1.length = N ∧ w.2.length = M ∧
      selectorClockWordsValid R (s,t) k cap w ∧ a+N ≤ b ∧ b+M ≤ H ∧
      SelectorPhysicalPairMatch R (tape raw) raw s t w.1 w.2 a b l m H)
    (hrow : ∀ (lo : ℤ) (start n : ℕ), fairRootLaw SelectorPairedRoots {y |
      2*κ*n+τ ≤ (bandHitCount (fun i : Fin n => decide (y ∈ selectorClockBand R (s,t)
        (start+(i.val+1)*d) cap lo width)) : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ)^(-τ))) :
    let hit (raw : ℕ → Fin 2) (lo : ℤ) (i : ℕ) := selectorPhysicalClockHit R (tape raw) a b N M i lo width
    fairRootLaw ℕ (P ∩ {raw | ∃ start L : ℕ, ∃ lo : ℤ, start+L ≤ k+1 ∧ |lo| ≤ (Z : ℤ) ∧
      2*κ*(L : ℝ)+(d : ℝ)*(τ+1) < (((Finset.Ico start (start+L)).filter (hit raw lo)).card : ℝ)}) ≤
      ((k+2 : ℕ) : ℝ≥0∞)^2*((2*Z+1 : ℕ) : ℝ≥0∞)*(d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ)) := by
  intro hit
  let I := Fin (k+2) × Fin (k+2) × Fin (2*Z+1)
  let band (i : I) : ℤ := (i.2.2.val : ℤ)-Z
  let E (i : I) : Set (ℕ → Fin 2) := P ∩ {raw |
    2*κ*(i.2.1.val : ℝ)+(d : ℝ)*(τ+1) <
      (((Finset.Ico i.1.val (i.1.val+i.2.1.val)).filter (hit raw (band i))).card : ℝ)}
  have hsub : P ∩ {raw | ∃ start L : ℕ, ∃ lo : ℤ, start+L ≤ k+1 ∧ |lo| ≤ (Z : ℤ) ∧
      2*κ*(L : ℝ)+(d : ℝ)*(τ+1) < (((Finset.Ico start (start+L)).filter (hit raw lo)).card : ℝ)} ⊆ ⋃ i, E i := by
    rintro raw ⟨hp,start,L,lo,hs,hz,hh⟩
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz
    let z := (lo+Z).toNat
    have he : (z : ℤ) = lo+Z := Int.toNat_of_nonneg (by omega)
    let i : I := (⟨start,by omega⟩,⟨L,by omega⟩,⟨z,by omega⟩)
    have hb : band i = lo := by dsimp [band,i]; omega
    exact Set.mem_iUnion.mpr ⟨i,hp,by change _ < (((Finset.Ico start (start+L)).filter (hit raw (band i))).card : ℝ); rwa [hb]⟩
  have hE (i : I) : fairRootLaw ℕ (E i) ≤ (d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ)) :=
    selectorPhysicalGrid_tail R tape s t a b l m H k cap N M d hd (band i) width κ τ hκ hτ P hcover
      (hrow (band i)) i.1.val i.2.1.val
  calc
    _ ≤ ∑ i, fairRootLaw ℕ (E i) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : I, (d : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-τ)) := Finset.sum_le_sum (fun i _ => hE i)
    _ = _ := by
      simp only [I,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,pow_two]
      ac_rfl

end
end Agafonov.Algthermo.Heads
