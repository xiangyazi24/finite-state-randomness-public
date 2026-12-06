module
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Comparing physical and prescribed root cylinders

The adaptive source/front proof in *Selection-based multi-head
Kamae–Weiss* (§3.14.12) transfers a finite history by its queried
root coordinates. The matching event may impose extra restrictions.
A prescribed free history only identifies the two occurrences of
a copied shared letter, and additional physical restrictions can
only decrease its cylinder mass.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

/-- A consistent prescribed cylinder bounds the mass of a physical
cylinder whenever every distinct prescribed coordinate has a distinct
physical representative. No conditioning on the matching event is
needed. -/
theorem fairRoot_query_compare {I J A : Type*} [DecidableEq I] [DecidableEq J] [Fintype A]
    (physical : A → I) (prescribed : A → J) (value : A → Fin 2)
    (hsep : ∀ a b, physical a = physical b → prescribed a = prescribed b)
    (hvalue : ∀ a b, prescribed a = prescribed b → value a = value b) :
    fairRootLaw I {x | ∀ a, x (physical a) = value a} ≤
      fairRootLaw J {x | ∀ a, x (prescribed a) = value a} := by
  let S := Finset.univ.image prescribed
  have hex (j : S) : ∃ a, prescribed a = j.val := by
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp j.property
    exact ⟨a,ha⟩
  let rep (j : S) := Classical.choose (hex j)
  have hrep (j : S) : prescribed (rep j) = j.val := Classical.choose_spec (hex j)
  have hinj : Function.Injective (physical ∘ rep) := by
    intro j k h
    apply Subtype.ext
    rw [← hrep j,← hrep k]
    exact hsep (rep j) (rep k) h
  have hr : {x : J → Fin 2 | ∀ a, x (prescribed a) = value a} =
      {x | ∀ j : S, x j.val = value (rep j)} := by
    ext x
    constructor
    · intro hx j
      rw [← hrep j]
      exact hx (rep j)
    · intro hx a
      let j : S := ⟨prescribed a,Finset.mem_image_of_mem prescribed (Finset.mem_univ a)⟩
      have hv : value (rep j) = value a := hvalue (rep j) a (hrep j)
      exact (hx j).trans hv
  have hsub : {x : I → Fin 2 | ∀ a, x (physical a) = value a} ⊆
      {x | ∀ j : S, x ((physical ∘ rep) j) = value (rep j)} := by
    intro x hx j
    exact hx (rep j)
  rw [hr]
  have hm₁ := fairRoot_injective_mass (physical ∘ rep) (value ∘ rep) hinj
  have hm₂ := fairRoot_injective_mass (fun j : S => j.val) (value ∘ rep) Subtype.val_injective
  exact (measure_mono hsub).trans_eq (hm₁.trans hm₂.symm)

/-- For a countable family of disjoint prescribed history events,
cylinder comparison transfers any covered physical bad event. -/
theorem fairRoot_replay_union_le {I J K : Type*} [Countable K]
    (bad : Set (I → Fin 2)) (physical : K → Set (I → Fin 2))
    (prescribed : K → Set (J → Fin 2)) (test : Set (J → Fin 2))
    (hcover : bad ⊆ ⋃ k, physical k)
    (hbound : ∀ k, fairRootLaw I (physical k) ≤ fairRootLaw J (prescribed k))
    (hdisjoint : Pairwise (fun i j => Disjoint (prescribed i) (prescribed j)))
    (hmeasurable : ∀ k, MeasurableSet (prescribed k))
    (htest : ∀ k, prescribed k ⊆ test) :
    fairRootLaw I bad ≤ fairRootLaw J test := by
  calc
    _ ≤ fairRootLaw I (⋃ k, physical k) := measure_mono hcover
    _ ≤ ∑' k, fairRootLaw I (physical k) := measure_iUnion_le _
    _ ≤ ∑' k, fairRootLaw J (prescribed k) := tsum_le_tsum hbound
    _ = fairRootLaw J (⋃ k, prescribed k) := (measure_iUnion hdisjoint hmeasurable).symm
    _ ≤ _ := measure_mono (Set.iUnion_subset htest)

end Agafonov.Algthermo.Heads
