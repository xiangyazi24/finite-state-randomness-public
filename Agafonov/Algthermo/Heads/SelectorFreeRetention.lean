module
public import Agafonov.Algthermo.SelectorFreeCycles
@[expose] public section

/-!
# Uniform retained supply in a prescribed adaptive world

The source and front corridors in *Selection-based multi-head
Kamae–Weiss* (§3.14) use the same finite free transition graph.
A common positive-length word forces a retained position from
every vertex of a closed class that has a retained vertex.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

private abbrev StageLabels := Fin 2 × Fin 2

private theorem selectorFreeFold_mem {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (s : Fin q × Fin 2) (hs : s ∈ C) (w : List StageLabels) :
    w.foldl (freeSelectorStep R) s ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (hC.2.1 s hs a)

/-- A single word forces a retained observation uniformly
throughout a given closed communicating class. -/
theorem selectorFreeCount_forcing_word {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (t : Fin q × Fin 2) (ht : t ∈ C) (ha : R.accepts t.1 = true) :
    ∃ w : List (Fin 2 × Fin 2), 0 < w.length ∧ ∀ s ∈ C, 0 < selectorFreeCount R s w := by
  have hbuild (S : Finset (Fin q × Fin 2)) (hS : S ⊆ C) :
      ∃ w : List StageLabels, ∀ s ∈ S, 0 < selectorFreeCount R s w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert s S hs ih =>
      obtain ⟨w,hw⟩ := ih (fun z hz => hS (Finset.mem_insert_of_mem hz))
      let p := w.foldl (freeSelectorStep R) s
      have hp : p ∈ C := selectorFreeFold_mem R C hC s (hS (Finset.mem_insert_self s S)) w
      obtain ⟨v,hv⟩ := hC.2.2 p hp t ht
      have hOne : selectorFreeCount R t [(0,0)] = 1 := by
        change (if R.accepts t.1 then ([(0,0)] : List StageLabels) else []).length = 1
        rw [ite_eq_left ha]
        rfl
      refine ⟨w++(v++[(0,0)]),?_⟩
      intro z hz
      rw [selectorFreeCount_append]
      rcases Finset.mem_insert.mp hz with rfl|hz
      · change 0 < selectorFreeCount R z w+selectorFreeCount R p (v++[(0,0)])
        rw [selectorFreeCount_append,hv,hOne]
        omega
      · exact (hw z hz).trans_le (Nat.le_add_right _ _)
  obtain ⟨w,hw⟩ := hbuild C (Finset.Subset.refl C)
  refine ⟨w,?_ ,hw⟩
  cases w with
  | nil => exact (Nat.lt_irrefl 0 (hw t ht)).elim
  | cons a w => simp

/-- Every aligned occurrence of a forcing word contributes a
distinct retained position during the corresponding finite walk. -/
theorem selectorFreeCount_ge_word_matches {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (w : List (Fin 2 × Fin 2)) (hw : ∀ s ∈ C, 0 < selectorFreeCount R s w)
    (s : Fin q × Fin 2) (hs : s ∈ C) (x : ℕ → Fin 2 × Fin 2) (n : ℕ) :
    ((Finset.range n).filter (fun i => prefixList (fun j => x (i*w.length+j)) w.length = w)).card ≤
      selectorFreeCount R s (prefixList x (n*w.length)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p := (prefixList x (n*w.length)).foldl (freeSelectorStep R) s
    let v := prefixList (fun j => x (n*w.length+j)) w.length
    rw [Nat.succ_mul,prefix_add,selectorFreeCount_append]
    change _ ≤ selectorFreeCount R s (prefixList x (n*w.length))+selectorFreeCount R p v
    have hp : p ∈ C := selectorFreeFold_mem R C hC s hs _
    simp only [Finset.card_filter,Finset.sum_range_succ] at ih ⊢
    by_cases h : v = w
    · change _ + (if v = w then 1 else 0) ≤ _
      rw [ite_eq_left h,h]
      exact Nat.add_le_add ih (hw p hp)
    · change _ + (if v = w then 1 else 0) ≤ _
      rw [ite_eq_right h,Nat.add_zero]
      exact ih.trans (Nat.le_add_right _ _)

end Agafonov.Algthermo.Heads
