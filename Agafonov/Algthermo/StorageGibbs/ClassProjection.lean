module
public import Agafonov.Algthermo.StorageGibbs.ClassEmissions
public import Agafonov.Algthermo.StorageGibbs.TransientMass
@[expose] public section

/-!
# Projections onto closed classes

In *Gibbs-generic likelihood ratios*, §3, classes are disjoint.
Removing paths through the other closed classes leaves the total
likelihood of paths ending in a chosen class unchanged.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

/-- The diagonal projections of disjoint classes sum to their union projection. -/
theorem sum_closedClass_projections :
    (∑ J ∈ closedClasses (fun i j => 0 < hiddenTransition M i j), stateProjection J) =
      stateProjection ((closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id) := by
  classical
  let E := fun i j => 0 < hiddenTransition M i j
  let C := closedClasses E
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply, stateProjection, Matrix.diagonal_apply_eq]
    by_cases hm : i ∈ C.biUnion id
    · rw [ite_eq_left hm]
      obtain ⟨J,hJ,hi⟩ := Finset.mem_biUnion.mp hm
      rw [Finset.sum_eq_single J]
      · exact ite_eq_left hi
      · intro K hK hne
        apply ite_eq_right
        intro hiK
        exact hne (((mem_closedClasses E).mp hK).eq_of_mem E ((mem_closedClasses E).mp hJ) hiK hi)
      · exact fun hn => (hn hJ).elim
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun J hJ => ite_eq_right fun hi => hm (Finset.mem_biUnion.mpr ⟨J,hJ,hi⟩)
  · simp [Matrix.sum_apply, stateProjection, Matrix.diagonal_apply_ne _ h]

/-- Delete all rows and columns outside the retained set of hidden states. -/
def restrictedEmission (S : Finset (Fin d)) (a : Fin b) : Matrix (Fin d) (Fin d) ℝ :=
  outsideRows S (M a) * (1 - stateProjection S)

/-- Only transitions whose initial and final states are outside S survive. -/
theorem restrictedEmission_apply (S : Finset (Fin d)) (a : Fin b) (i j : Fin d) :
    restrictedEmission M S a i j = if i ∈ S ∨ j ∈ S then 0 else M a i j := by
  classical
  have he : (1-stateProjection S : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun i => if i ∈ S then 0 else 1) := by
    ext i j
    by_cases h : i=j
    · subst j; by_cases hi : i∈S <;> simp [stateProjection,hi]
    · simp [stateProjection,h]
  rw [restrictedEmission, he, Matrix.mul_diagonal, outsideRows_apply]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi,hj]

/-- The aggregate of all classes other than J is closed. -/
theorem complementClass_isClosed (J : Finset (Fin d)) :
    let S := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
    ∀ i ∈ S, ∀ j, 0 < hiddenTransition M i j → j ∈ S := by
  classical
  let E := fun i j => 0 < hiddenTransition M i j
  let C := closedClasses E
  change ∀ i ∈ (C.erase J).biUnion id, ∀ j, E i j → j ∈ (C.erase J).biUnion id
  intro i hi j h
  obtain ⟨K,hK,hiK⟩ := Finset.mem_biUnion.mp hi
  have hKC : K ∈ C := (Finset.mem_erase.mp hK).2
  refine Finset.mem_biUnion.mpr ⟨K,hK,?_⟩
  exact ((mem_closedClasses E).mp hKC).edge_mem E hiK h

/-- The retained class and the union of the removed classes are disjoint. -/
theorem complementClass_disjoint (J : Finset (Fin d))
    (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J) :
    Disjoint (((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id) J := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hJmem
  obtain ⟨K,hK,hiK⟩ := Finset.mem_biUnion.mp hi
  have hk := Finset.mem_erase.mp hK
  exact hk.1 (((mem_closedClasses _).mp hk.2).eq_of_mem _ hJ hiK hJmem)

/-- Restriction away from a disjoint closed set preserves all
matrix entries for products ending in the retained set. -/
theorem restrictedEmissionProduct_apply (S J : Finset (Fin d))
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hS : ∀ i ∈ S, ∀ j, 0 < hiddenTransition M i j → j ∈ S)
    (hSJ : Disjoint S J) (w : List (Fin b)) (i j : Fin d) (hj : j ∈ J) :
    emissionProduct (restrictedEmission M S) w i j = emissionProduct M w i j := by
  classical
  have hjS : j ∉ S := fun h => (Finset.disjoint_left.mp hSJ) h hj
  have gone (a : Fin b) (i k : Fin d) (hi : i∈S) (hk : k∉S) : M a i k = 0 := by
    apply emission_eq_zero_of_transition_eq_zero M hM _ a
    apply le_antisymm (le_of_not_gt fun hp => hk (hS i hi k hp))
    simp only [hiddenTransition, Matrix.sum_apply]
    exact Finset.sum_nonneg fun a _ => hM _ _ _
  have outside (w : List (Fin b)) (i : Fin d) (hi : i∈S) : emissionProduct M w i j = 0 := by
    induction w generalizing i with
    | nil =>
        have he : i≠j := fun h => hjS (h ▸ hi)
        simp [emissionProduct,he]
    | cons a w ih =>
        change (M a * emissionProduct M w) i j = 0
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k∈S
        · rw [ih k hk,mul_zero]
        · rw [gone a i k hi hk,zero_mul]
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
      change (restrictedEmission M S a * emissionProduct (restrictedEmission M S) w) i j =
        (M a * emissionProduct M w) i j
      simp only [Matrix.mul_apply, ih]
      apply Finset.sum_congr rfl
      intro k _
      rw [restrictedEmission_apply]
      by_cases hk : k∈S
      · rw [outside w k hk,mul_zero,mul_zero]
      · by_cases hi : i∈S
        · simp [hi, gone a i k hi hk]
        · simp [hi,hk]

/-- Paths ending in J may be evaluated after removing all the other closed classes. -/
theorem otherClasses_restriction_preserves {J : Finset (Fin d)}
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (w : List (Fin b)) (i j : Fin d) (hj : j∈J) :
    let S := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
    emissionProduct (restrictedEmission M S) w i j = emissionProduct M w i j :=
  restrictedEmissionProduct_apply M _ _ hM (complementClass_isClosed M J)
    (complementClass_disjoint M J hJ) w i j hj

end

end Agafonov.Algthermo.StorageGibbs
