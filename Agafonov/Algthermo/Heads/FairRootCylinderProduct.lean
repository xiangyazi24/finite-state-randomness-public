module
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Product law for disjoint prescribed root cylinders with repetitions

The two stopped free histories of *Selection-based multi-head
Kamae–Weiss* (§3.14.10) can prescribe each shared letter twice.
Repeated assignments within either cylinder are allowed; the
second cylinder's distinct root set must be new.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- Two root-cylinder events factor when the new root coordinates
are disjoint from the old ones and are transported injectively.
Both lists of queries may have repeated addresses. -/
theorem fairRoot_cylinderProduct {I J A B : Type*} [DecidableEq I] [DecidableEq J]
    [Fintype A] [Fintype B] (old : A → I) (fresh : B → J) (u : A → Fin 2) (v : B → Fin 2)
    (shift : J → I) (hinj : Function.Injective shift) (hnew : ∀ i j, old i ≠ shift (fresh j)) :
    fairRootLaw I {x | (∀ i, x (old i) = u i) ∧ (∀ j, x (shift (fresh j)) = v j)} =
      fairRootLaw I {x | ∀ i, x (old i) = u i}*fairRootLaw J {x | ∀ j, x (fresh j) = v j} := by
  by_cases h : ∃ y : J → Fin 2, ∀ j, y (fresh j) = v j
  · obtain ⟨y,hy⟩ := h
    let Q := Finset.univ.image fresh
    have hleft : {x : I → Fin 2 | (∀ i, x (old i) = u i) ∧ (∀ j, x (shift (fresh j)) = v j)} =
        {x | (∀ i, x (old i) = u i) ∧ (∀ j : Q, x (shift j.val) = y j.val)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      apply and_congr_right
      intro _
      constructor
      · intro hx j
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp j.property
        rw [← hb,hx,hy]
      · intro hx j
        let a : Q := ⟨fresh j,Finset.mem_image_of_mem fresh (Finset.mem_univ j)⟩
        exact (hx a).trans (hy j)
    have hright : {x : J → Fin 2 | ∀ j, x (fresh j) = v j} =
        {x | ∀ j ∈ Q, x j = y j} := by
      ext x
      constructor
      · intro hx j hj
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hj
        rw [← hb,hx,hy]
      · intro hx j
        rw [hx _ (Finset.mem_image_of_mem fresh (Finset.mem_univ j)),hy]
    rw [hleft,hright,fairRoot_cylinder]
    have H := fairRoot_query_mass old (fun j : Q => shift j.val) u (fun j => y j.val)
      (hinj.comp Subtype.val_injective) (fun i j => by
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp j.property
        rw [← hb]
        exact hnew i b)
    simpa only [Fintype.card_coe] using H
  · have hright : {x : J → Fin 2 | ∀ j, x (fresh j) = v j} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)
    have hleft : {x : I → Fin 2 | (∀ i, x (old i) = u i) ∧ (∀ j, x (shift (fresh j)) = v j)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x ∘ shift,hx.2⟩)
    simp only [hleft,hright,measure_empty,mul_zero]

end
end Agafonov.Algthermo.Heads
