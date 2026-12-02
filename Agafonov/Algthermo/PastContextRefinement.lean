import Agafonov.Algthermo.NormalOutput

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- Refinement of the form list, congruence modulus, and macroscopic
phase partition. -/
def PastContext.Refines (D C : PastContext) : Prop :=
  C.forms ⊆ D.forms ∧ C.modulus ∣ D.modulus ∧ C.cuts ⊆ D.cuts

theorem PastContext.Refines.trans {B C D : PastContext}
    (hDC : D.Refines C) (hCB : C.Refines B) : D.Refines B :=
  ⟨fun _ h => hDC.1 (hCB.1 h), dvd_trans hCB.2.1 hDC.2.1,
    fun _ h => hDC.2.2 (hCB.2.2 h)⟩

/-- A pair of past contexts has a common refinement, with the product
modulus sufficient in place of the least common multiple. -/
def pastContextJoin (C D : PastContext) : PastContext := by
  classical
  exact {
    forms := C.forms ++ D.forms
    modulus := C.modulus * D.modulus
    positive := Nat.mul_pos C.positive D.positive
    cuts := C.cuts ∪ D.cuts
    interior := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact C.interior p hp
      · exact D.interior p hp
  }

theorem pastContextJoin_refines_left (C D : PastContext) :
    (pastContextJoin C D).Refines C := by
  classical
  refine ⟨?_, ⟨D.modulus, rfl⟩, ?_⟩
  · intro a ha
    change a ∈ C.forms ++ D.forms
    exact List.mem_append.mpr (Or.inl ha)
  · intro p hp
    change p ∈ C.cuts ∪ D.cuts
    exact Finset.mem_union.mpr (Or.inl hp)

theorem pastContextJoin_refines_right (C D : PastContext) :
    (pastContextJoin C D).Refines D := by
  classical
  refine ⟨?_, ⟨C.modulus, Nat.mul_comm _ _⟩, ?_⟩
  · intro a ha
    change a ∈ C.forms ++ D.forms
    exact List.mem_append.mpr (Or.inr ha)
  · intro p hp
    change p ∈ C.cuts ∪ D.cuts
    exact Finset.mem_union.mpr (Or.inr hp)

/-- Any fixed finite list of contexts has a single refinement, chosen
independently of the empirical sample size. -/
theorem exists_pastContext_refining_list (Cs : List PastContext) :
    ∃ D : PastContext, ∀ C ∈ Cs, D.Refines C := by
  induction Cs with
  | nil =>
      exact ⟨⟨[], 1, by decide, ∅, by simp⟩, by simp⟩
  | cons C Cs ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨pastContextJoin C D, ?_⟩
      intro E hE
      rcases List.mem_cons.mp hE with hEC | hE
      · subst E
        exact pastContextJoin_refines_left C D
      · exact (pastContextJoin_refines_right C D).trans (hD E hE)

/-- Data processing under context refinement holds for arbitrary
alphabets: only finitely many observations occur in any sample. -/
theorem conditionalBits_of_context_refinement {A : Type*}
    (z : ℕ → A) {C D : PastContext} (h : D.Refines C) (N : ℕ) :
    conditionalBits z (D.observe z N) N ≤
      conditionalBits z (C.observe z N) N := by
  have H :
      (fun t => C.projectObservation D (D.observe z N t)) =
        C.observe z N := by
    funext t
    exact pastObservationProjection C D h.1 h.2.1 h.2.2 z N t
  change empiricalContextBits z (D.observe z N) N ≤
    empiricalContextBits z (C.observe z N) N
  rw [← H]
  exact empiricalBits_factor z (D.observe z N) (C.projectObservation D) N

/-- A strict upper bound on the context infimum is witnessed by a
single context with a strict upper bound on its limsup. -/
theorem exists_pastContext_lt_of_pastEntropy_lt {A : Type*}
    (z : ℕ → A) {a : ℝ} (h : pastEntropy z < a) :
    ∃ C : PastContext,
      limsup (fun N => conditionalBits z (C.observe z N) N) atTop < a := by
  classical
  by_cases H : ∃ C : PastContext,
      limsup (fun N => conditionalBits z (C.observe z N) N) atTop < a
  · exact H
  · exfalso
    apply not_le_of_gt h
    letI : Nonempty PastContext := ⟨⟨[], 1, by decide, ∅, by simp⟩⟩
    unfold pastEntropy
    apply le_ciInf
    intro C
    exact le_of_not_gt (fun hC => H ⟨C, hC⟩)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.PastContext.Refines.trans
#print axioms Agafonov.Algthermo.pastContextJoin_refines_left
#print axioms Agafonov.Algthermo.pastContextJoin_refines_right
#print axioms Agafonov.Algthermo.exists_pastContext_refining_list
#print axioms Agafonov.Algthermo.conditionalBits_of_context_refinement
#print axioms Agafonov.Algthermo.exists_pastContext_lt_of_pastEntropy_lt
