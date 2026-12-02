import Agafonov.Algthermo.SelectorRecurrentClass
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Return ratios in the free graph of a two-head selector

A common positive ratio for the returns to a single vertex of a
reached closed communicating class bounds the discrepancy of the
physical run. Thus a proper run with unbounded discrepancy supplies
distinct positive return ratios at every retained vertex of that
class.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators Classical

noncomputable section

private def freeSelectionMachine {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) :
    Selector (Fin 2 × Fin 2) (Fin q × Fin 2) where
  step := freeSelectorStep R
  keep z := R.accepts z.1
  start := (R.start, 0)

private theorem freeSelectionMachine_run {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (z : Fin q × Fin 2)
    (w : List (Fin 2 × Fin 2)) :
    (freeSelectionMachine R).run z w = w.foldl (freeSelectorStep R) z := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => exact ih (freeSelectorStep R z a)

/-- Number of retained pre-read vertices along a free labeled walk. -/
def selectorFreeCount {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : Fin q × Fin 2) (w : List (Fin 2 × Fin 2)) : ℕ :=
  ((freeSelectionMachine R).select z w).length

/-- Counts concatenate at the actual end vertex of the first walk. -/
theorem selectorFreeCount_append {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : Fin q × Fin 2) (u w : List (Fin 2 × Fin 2)) :
    selectorFreeCount R z (u ++ w) =
      selectorFreeCount R z u +
        selectorFreeCount R (u.foldl (freeSelectorStep R) z) w := by
  unfold selectorFreeCount
  rw [Selector.select_append, List.length_append, freeSelectionMachine_run]

private theorem selectorFreeCount_single {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : Fin q × Fin 2) (a : Fin 2 × Fin 2) :
    selectorFreeCount R z [a] = if R.accepts z.1 = true then 1 else 0 := by
  by_cases h : R.accepts z.1 = true
  · simp [selectorFreeCount, freeSelectionMachine, Selector.select, h]
  · simp [selectorFreeCount, freeSelectionMachine, Selector.select, h]

private theorem selectorFreeCount_pos {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : Fin q × Fin 2) (hk : R.accepts z.1 = true)
    (w : List (Fin 2 × Fin 2)) (hw : w ≠ []) :
    0 < selectorFreeCount R z w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      simp [selectorFreeCount, freeSelectionMachine, Selector.select, hk]

/-- The free labels of the physical run give its exact retained count
on each finite interval, with no change of clock. -/
theorem selectorFreeCount_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (N m : ℕ) :
    retained (adaptiveFlag R x) (N + m) =
      retained (adaptiveFlag R x) N +
        selectorFreeCount R (selectorFreeState R x N)
          (prefixList (fun j => selectorFreeLabel R x (N+j)) m) := by
  induction m with
  | zero =>
      rw [Nat.add_zero, prefix_zero]
      change retained (adaptiveFlag R x) N = retained (adaptiveFlag R x) N + 0
      exact (Nat.add_zero (retained (adaptiveFlag R x) N)).symm
  | succ m ih =>
      have hsingle :
          selectorFreeCount R (selectorFreeState R x (N+m))
              [selectorFreeLabel R x (N+m)] =
            (if adaptiveFlag R x (N+m) then 1 else 0) := by
        have H := selectorFreeCount_single R (selectorFreeState R x (N+m))
          (selectorFreeLabel R x (N+m))
        by_cases h : adaptiveFlag R x (N+m)
        · have ha : R.accepts (selectorFreeState R x (N+m)).1 = true := h
          rw [if_pos ha] at H
          rw [if_pos h]
          exact H
        · have ha : ¬ R.accepts (selectorFreeState R x (N+m)).1 = true := h
          rw [if_neg ha] at H
          rw [if_neg h]
          exact H
      rw [Nat.add_succ, retained_succ, ih,
        AdaptiveMultiheadGambler.prefixList_snoc', selectorFreeCount_append,
        selectorFreeLabel_walk, hsingle]
      exact Nat.add_assoc _ _ _

private def freeSelectionDefect {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (δ : ℝ) (z : Fin q × Fin 2) (w : List (Fin 2 × Fin 2)) : ℝ :=
  (selectorFreeCount R z w : ℝ) - δ * (w.length : ℝ)

private theorem freeSelectionDefect_append {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (δ : ℝ)
    (z : Fin q × Fin 2) (u w : List (Fin 2 × Fin 2)) :
    freeSelectionDefect R δ z (u ++ w) =
      freeSelectionDefect R δ z u +
        freeSelectionDefect R δ (u.foldl (freeSelectorStep R) z) w := by
  simp only [freeSelectionDefect, selectorFreeCount_append,
    List.length_append, Nat.cast_add]
  ring

/-- A positive common ratio for the returns at one vertex of an
eventually reached closed class forces bounded physical discrepancy. -/
theorem selectorFreeClass_discrepancy_of_returnRatio {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (N : ℕ) (hN : ∀ n ≥ N, selectorFreeState R x n ∈ C)
    (z : Fin q × Fin 2) (hz : z ∈ C) (δ : ℝ) (hδ : 0 < δ)
    (hloop : ∀ w : List (Fin 2 × Fin 2), w.foldl (freeSelectorStep R) z = z →
      (selectorFreeCount R z w : ℝ) = δ * (w.length : ℝ)) :
    BoundedDiscrepancy (adaptiveFlag R x) := by
  classical
  obtain ⟨u,hu⟩ := hC.2.2 z hz (selectorFreeState R x N) (hN N le_rfl)
  have hreturn (v : Fin q × Fin 2) :
      ∃ w : List (Fin 2 × Fin 2), v ∈ C → w.foldl (freeSelectorStep R) v = z := by
    by_cases hv : v ∈ C
    · obtain ⟨w,hw⟩ := hC.2.2 v hv z hz
      exact ⟨w,fun _ => hw⟩
    · exact ⟨[],fun h => (hv h).elim⟩
  choose back hback using hreturn
  let K : ℝ := ∑ v : Fin q × Fin 2, |freeSelectionDefect R δ v (back v)|
  have hK (v : Fin q × Fin 2) : |freeSelectionDefect R δ v (back v)| ≤ K :=
    Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin q × Fin 2)))
      (f := fun v => |freeSelectionDefect R δ v (back v)|)
      (fun v _ => abs_nonneg (freeSelectionDefect R δ v (back v)))
      (Finset.mem_univ v)
  let E (n : ℕ) : ℝ := (retained (adaptiveFlag R x) n : ℝ) - δ * (n : ℝ)
  let K₀ : ℝ := ∑ n ∈ Finset.range N, |E n|
  refine ⟨δ,max (|E N| + (|freeSelectionDefect R δ z u| + K)) K₀,hδ,?_⟩
  intro n
  by_cases hn : n < N
  · have hle : |E n| ≤ K₀ :=
      Finset.single_le_sum (fun j _ => abs_nonneg (E j)) (Finset.mem_range.mpr hn)
    exact hle.trans (le_max_right _ _)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    let w := prefixList (fun j => selectorFreeLabel R x (N+j)) m
    let v := selectorFreeState R x (N+m)
    have hv : v ∈ C := hN (N+m) (by omega)
    have hw : w.foldl (freeSelectorStep R) (selectorFreeState R x N) = v :=
      selectorFreeLabel_walk R x N m
    have hclosed : ((u ++ w) ++ back v).foldl (freeSelectorStep R) z = z := by
      rw [List.foldl_append, List.foldl_append, hu, hw, hback v hv]
    have hzero : freeSelectionDefect R δ z ((u ++ w) ++ back v) = 0 :=
      sub_eq_zero.mpr (hloop _ hclosed)
    rw [freeSelectionDefect_append, freeSelectionDefect_append,
      List.foldl_append, hu, hw] at hzero
    have hcost : freeSelectionDefect R δ (selectorFreeState R x N) w =
        -(freeSelectionDefect R δ z u + freeSelectionDefect R δ v (back v)) := by
      calc
        _ = (freeSelectionDefect R δ z u +
              freeSelectionDefect R δ (selectorFreeState R x N) w +
              freeSelectionDefect R δ v (back v)) -
            (freeSelectionDefect R δ z u + freeSelectionDefect R δ v (back v)) := by ring
        _ = _ := by rw [hzero, zero_sub]
    have hbound : |freeSelectionDefect R δ (selectorFreeState R x N) w| ≤
        |freeSelectionDefect R δ z u| + K := by
      rw [hcost, abs_neg]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hK v))
    have hE : E (N+m) = E N + freeSelectionDefect R δ (selectorFreeState R x N) w := by
      dsimp only [E, freeSelectionDefect]
      rw [selectorFreeCount_actual, Nat.cast_add, Nat.cast_add]
      have hlen : w.length = m := prefix_length _ _
      rw [hlen]
      ring
    calc
      |E (N+m)| = |E N + freeSelectionDefect R δ (selectorFreeState R x N) w| :=
        congrArg abs hE
      _ ≤ |E N| + |freeSelectionDefect R δ (selectorFreeState R x N) w| :=
        abs_add_le _ _
      _ ≤ |E N| + (|freeSelectionDefect R δ z u| + K) :=
        add_le_add le_rfl hbound
      _ ≤ _ := le_max_left _ _

/-- On a run with unbounded discrepancy, each retained vertex of
the reached class supports returns with unequal positive ratios. -/
theorem selectorFreeClass_distinctReturnRatios {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (N : ℕ) (hN : ∀ n ≥ N, selectorFreeState R x n ∈ C)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true)
    (hbad : ¬ BoundedDiscrepancy (adaptiveFlag R x)) :
    ∃ u v : List (Fin 2 × Fin 2),
      u.foldl (freeSelectorStep R) z = z ∧ v.foldl (freeSelectorStep R) z = z ∧
      0 < selectorFreeCount R z u ∧ 0 < selectorFreeCount R z v ∧
      selectorFreeCount R z u * v.length ≠ selectorFreeCount R z v * u.length := by
  classical
  let a : Fin 2 × Fin 2 := (0,0)
  obtain ⟨w,hw⟩ := hC.2.2 (freeSelectorStep R z a) (hC.2.1 z hz a) z hz
  let u := a :: w
  have hu : u.foldl (freeSelectorStep R) z = z := hw
  have hun : u ≠ [] := List.cons_ne_nil _ _
  have hcu : 0 < selectorFreeCount R z u := selectorFreeCount_pos R z hk u hun
  by_cases H : ∃ v : List (Fin 2 × Fin 2), v ≠ [] ∧
      v.foldl (freeSelectorStep R) z = z ∧
      selectorFreeCount R z u * v.length ≠ selectorFreeCount R z v * u.length
  · obtain ⟨v,hv,hvr,hcross⟩ := H
    exact ⟨u,v,hu,hvr,hcu,selectorFreeCount_pos R z hk v hv,hcross⟩
  · exfalso
    have hlen : 0 < u.length := Nat.succ_pos w.length
    have hlenR : (0 : ℝ) < u.length := Nat.cast_pos.mpr hlen
    let δ : ℝ := (selectorFreeCount R z u : ℝ) / (u.length : ℝ)
    have hδ : 0 < δ := div_pos (Nat.cast_pos.mpr hcu) hlenR
    apply hbad
    apply selectorFreeClass_discrepancy_of_returnRatio R x C hC N hN z hz δ hδ
    intro v hv
    by_cases hvnil : v = []
    · subst v
      simp [selectorFreeCount]
    · have hc : selectorFreeCount R z u * v.length =
          selectorFreeCount R z v * u.length := by
        by_cases he : selectorFreeCount R z u * v.length =
            selectorFreeCount R z v * u.length
        · exact he
        · exact (H ⟨v,hvnil,hv,he⟩).elim
      have hcR : (selectorFreeCount R z u : ℝ) * (v.length : ℝ) =
          (selectorFreeCount R z v : ℝ) * (u.length : ℝ) := by exact_mod_cast hc
      calc
        _ = ((selectorFreeCount R z v : ℝ) * (u.length : ℝ)) /
            (u.length : ℝ) := (mul_div_cancel_right₀ _ hlenR.ne').symm
        _ = ((selectorFreeCount R z u : ℝ) * (v.length : ℝ)) /
            (u.length : ℝ) := congrArg (fun t : ℝ => t / (u.length : ℝ)) hcR.symm
        _ = δ * (v.length : ℝ) := by dsimp [δ]; ring

/-- The distinct returns can both be taken to have even positive
selection counts, so they return to the initial retained-rank parity. -/
theorem selectorFreeClass_evenReturnRatios {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (N : ℕ) (hN : ∀ n ≥ N, selectorFreeState R x n ∈ C)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true)
    (hbad : ¬ BoundedDiscrepancy (adaptiveFlag R x)) :
    ∃ u v : List (Fin 2 × Fin 2),
      u.foldl (freeSelectorStep R) z = z ∧ v.foldl (freeSelectorStep R) z = z ∧
      0 < selectorFreeCount R z u ∧ 0 < selectorFreeCount R z v ∧
      selectorFreeCount R z u % 2 = 0 ∧ selectorFreeCount R z v % 2 = 0 ∧
      selectorFreeCount R z u * v.length ≠ selectorFreeCount R z v * u.length := by
  obtain ⟨u,v,hu,hv,hcu,hcv,hcross⟩ :=
    selectorFreeClass_distinctReturnRatios R x C hC N hN z hz hk hbad
  have hcu' : selectorFreeCount R z (u ++ u) = 2 * selectorFreeCount R z u := by
    rw [selectorFreeCount_append, hu]
    omega
  have hcv' : selectorFreeCount R z (v ++ v) = 2 * selectorFreeCount R z v := by
    rw [selectorFreeCount_append, hv]
    omega
  refine ⟨u ++ u,v ++ v,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.foldl_append, hu, hu]
  · rw [List.foldl_append, hv, hv]
  · rw [hcu']
    omega
  · rw [hcv']
    omega
  · rw [hcu']
    omega
  · rw [hcv']
    omega
  · intro he
    rw [hcu', hcv', List.length_append, List.length_append] at he
    have he' : 4 * (selectorFreeCount R z u * v.length) =
        4 * (selectorFreeCount R z v * u.length) := by
      calc
        _ = (2 * selectorFreeCount R z u) * (v.length + v.length) := by ring
        _ = (2 * selectorFreeCount R z v) * (u.length + u.length) := he
        _ = _ := by ring
    exact hcross (by omega)

/-- Diverging clocks on a proper full two-head dimension tape with
unbounded discrepancy force a reached closed class containing a
retained vertex with distinct even-count return ratios. -/
theorem selectorDivergent_evenReturnRatios {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2)
    (hx : DimensionNormal 2 x) (hp : PositiveDensity (adaptiveFlag R x))
    (hbad : ¬ BoundedDiscrepancy (adaptiveFlag R x))
    (hun : ∀ K : ℕ, ∃ n, K ≤ (R.run x n).2 0)
    (hgap : ¬ ∃ B : ℕ, ∀ n, n - (R.run x n).2 0 ≤ B) :
    ∃ C : Finset (Fin q × Fin 2), ClosedLetterClass (freeSelectorStep R) C ∧
      (∀ z, z ∈ C ↔ ∀ K : ℕ, ∃ n ≥ K, selectorFreeState R x n = z) ∧
      (∃ N, ∀ n ≥ N, selectorFreeState R x n ∈ C) ∧
      ∃ z ∈ C, R.accepts z.1 = true ∧
        ∃ u v : List (Fin 2 × Fin 2),
          u.foldl (freeSelectorStep R) z = z ∧ v.foldl (freeSelectorStep R) z = z ∧
          0 < selectorFreeCount R z u ∧ 0 < selectorFreeCount R z v ∧
          selectorFreeCount R z u % 2 = 0 ∧ selectorFreeCount R z v % 2 = 0 ∧
          selectorFreeCount R z u * v.length ≠ selectorFreeCount R z v * u.length := by
  obtain ⟨C,hC,hrec,N,hN⟩ := selectorFreeClass_closed R x hx hun hgap
  obtain ⟨z,hz,hk⟩ := selectorFreeClass_has_accepting R x C N hN hp
  exact ⟨C,hC,hrec,⟨N,hN⟩,z,hz,hk,
    selectorFreeClass_evenReturnRatios R x C hC N hN z hz hk hbad⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectorFreeCount_append
#print axioms Agafonov.Algthermo.selectorFreeCount_actual
#print axioms Agafonov.Algthermo.selectorFreeClass_discrepancy_of_returnRatio
#print axioms Agafonov.Algthermo.selectorFreeClass_distinctReturnRatios
#print axioms Agafonov.Algthermo.selectorFreeClass_evenReturnRatios
#print axioms Agafonov.Algthermo.selectorDivergent_evenReturnRatios
