module
public import Agafonov.Algthermo.Heads.SelectorCopyFootprint
@[expose] public section

/-!
# The exact footprint of a selector-copy word

For the stopped non-contact replay in *Selection-based multi-head
Kamae–Weiss* (§3.9.2), a prescribed physical prefix consumes an
initial segment from each source stream. Its queried coordinates
are exactly the images of those two initial segments.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

private theorem selectorCopyQueries_snoc {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (u : List (Fin 2)) (a : Fin 2) :
    selectorCopyQueries S s g (u++[a]) =
      insert (selectorCopyRoot S s g u) (selectorCopyQueries S s g u) := by
  ext x
  simp only [selectorCopyQueries,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val ≤ u.length := by
      have H := i.isLt
      simp only [List.length_append,List.length_singleton] at H
      omega
    rw [List.take_append_of_le_length hi]
    rcases lt_or_eq_of_le hi with he | he
    · exact Or.inr ⟨⟨i.val,he⟩,rfl⟩
    · left
      rw [he,List.take_length]
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨⟨u.length,by simp⟩,by rw [List.take_append_of_le_length le_rfl,List.take_length]⟩
    · have hi := i.isLt
      exact ⟨⟨i.val,by simp only [List.length_append,List.length_singleton]; omega⟩,
        by rw [List.take_append_of_le_length hi.le]⟩

/-- The consumed selected ranks contribute their rank-copy roots,
and the consumed discarded ranks contribute their own roots. -/
theorem selectorCopyQueries_eq_ranges {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (u : List (Fin 2)) :
    selectorCopyQueries S s g u =
      ((Finset.range (S.select s u).length).image (fun i => Sum.inl (rankCopyRoot g i))) ∪
      ((Finset.range (u.length-(S.select s u).length)).image Sum.inr) := by
  induction u using List.reverseRecOn with
  | nil => simp [selectorCopyQueries,Selector.select]
  | append_singleton u a ih =>
    rw [selectorCopyQueries_snoc,ih]
    have hk := S.select_length_le s u
    by_cases h : S.keep (S.run s u) = true
    · have hs : (S.select s (u++[a])).length = (S.select s u).length+1 := by
        rw [Selector.select_append]
        simp [Selector.select,h]
      rw [selectorCopyRoot,ite_eq_left h,hs,List.length_append,List.length_singleton,
        Nat.add_sub_add_right,Finset.range_add_one,Finset.image_insert,Finset.insert_union]
    · have hs : (S.select s (u++[a])).length = (S.select s u).length := by
        rw [Selector.select_append]
        simp [Selector.select,h]
      rw [selectorCopyRoot,ite_eq_right h,hs,List.length_append,List.length_singleton,
        show u.length+1-(S.select s u).length = u.length-(S.select s u).length+1 by omega,
        Finset.range_add_one,Finset.image_insert,Finset.union_insert]

/-- At any retained cut, a prescribed physical prefix has already
queried the roots of every earlier selected rank. -/
theorem selectorCopyQueries_selected_mem {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (u : List (Fin 2)) {i : ℕ} (hi : i < (S.select s u).length) :
    Sum.inl (rankCopyRoot g i) ∈ selectorCopyQueries S s g u := by
  rw [selectorCopyQueries_eq_ranges]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))

/-- At any retained cut, the prefix contains all earlier even
roots even if some of them are used again on subsequent odd ranks. -/
theorem selectorCopyQueries_even_mem {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (u : List (Fin 2)) {i : ℕ} (hi : 2*i < (S.select s u).length) :
    Sum.inl (Sum.inl i) ∈ selectorCopyQueries S s g u := by
  have he : rankCopyRoot g (2*i) = Sum.inl i := by
    rw [rankCopyRoot,ite_eq_left (by omega : (2*i)%2 = 0)]
    congr 1
    omega
  rw [← he]
  exact selectorCopyQueries_selected_mem S s g u hi

/-- A fresh odd-rank root is absent from the footprint before its
one possible selected rank. -/
theorem selectorCopyQueries_odd_fresh {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (u : List (Fin 2)) {i : ℕ} (hi : (S.select s u).length ≤ 2*i+1) :
    Sum.inl (Sum.inr i) ∉ selectorCopyQueries S s g u := by
  rw [selectorCopyQueries_eq_ranges]
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
    have hrank := Finset.mem_range.mp hr
    have H := Sum.inl.inj he
    unfold rankCopyRoot at H
    split at H
    · cases H
    · split at H
      · have he' := Sum.inr.inj H
        omega
      · cases H
  · obtain ⟨r,_,he⟩ := Finset.mem_image.mp h
    cases he

/-- The queried coordinate set depends only on the two consumed
counts, so fixing the physical time and selected rank fixes the
set without fixing the letters in the stopped word. -/
theorem selectorCopyQueries_eq_of_counts {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) {u v : List (Fin 2)} (hL : u.length = v.length)
    (hK : (S.select s u).length = (S.select s v).length) :
    selectorCopyQueries S s g u = selectorCopyQueries S s g v := by
  rw [selectorCopyQueries_eq_ranges,selectorCopyQueries_eq_ranges,hL,hK]

/-- Two realizations of the same cylinder agree on every root
queried in its prescribed word. -/
theorem selectorCopyCylinder_agrees {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) (x y : SelectorCopyRoots → Fin 2)
    (hx : freshQueryWord (selectorCopyRoot S s g) x w.length = w)
    (hy : freshQueryWord (selectorCopyRoot S s g) y w.length = w) :
    ∀ i ∈ selectorCopyQueries S s g w, x i = y i := by
  have hcx := selectorCausalWord_root_cylinder S s g x w
  have hcy := selectorCausalWord_root_cylinder S s g y w
  dsimp only at hcx hcy
  rw [selectorCopyWord_eq_causal,hcx] at hx
  rw [selectorCopyWord_eq_causal,hcy] at hy
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact (hx j).trans (hy j).symm

/-- Extending a word never removes addresses from its footprint. -/
theorem selectorCopyQueries_append_subset {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (u v : List (Fin 2)) :
    selectorCopyQueries S s g u ⊆ selectorCopyQueries S s g (u++v) := by
  intro a ha
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨⟨i.val,by simp only [List.length_append]; have := i.isLt; omega⟩,Finset.mem_univ _,?_⟩
  rw [List.take_append_of_le_length i.isLt.le]
  exact hi

end
end Agafonov.Algthermo.Heads
