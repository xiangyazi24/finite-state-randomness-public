module
public import Agafonov.Algthermo.StorageGibbs.HiddenSupport
public import Agafonov.Algthermo.StorageGibbs.EmissionMarginals
@[expose] public section

/-!
# Word laws of a closed hidden class

A closed communicating class in *Gibbs-generic likelihood ratios*,
§3, gets its own finite emission matrices. The restricted law
is stochastic and preserves the likelihood from each class state.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

/-- Index the member states by a finite ordinal. -/
def classStateCode (J : Finset (Fin d)) : {i // i ∈ J} ≃ Fin (Fintype.card {i // i ∈ J}) :=
  Fintype.equivFin _

/-- The original hidden state represented by the given class index. -/
def classOriginal (J : Finset (Fin d)) (i : Fin (Fintype.card {i // i ∈ J})) : Fin d :=
  ((classStateCode J).symm i).val

/-- Restrict emissions to the designated class. -/
def classEmission (J : Finset (Fin d)) :
    Fin b → Matrix (Fin (Fintype.card {i // i ∈ J})) (Fin (Fintype.card {i // i ∈ J})) ℝ :=
  fun a => (M a).submatrix (classOriginal J) (classOriginal J)

/-- The ordinal code represents a member of the indicated class. -/
theorem classOriginal_mem (J : Finset (Fin d))
    (i : Fin (Fintype.card {i // i ∈ J})) : classOriginal J i ∈ J :=
  ((classStateCode J).symm i).property

private theorem classOriginal_injective (J : Finset (Fin d)) :
    Function.Injective (classOriginal J) := fun _ _ h =>
  (classStateCode J).symm.injective (Subtype.ext h)

/-- Summing over the class ordinal agrees with summing over the class set. -/
theorem classSum_eq {R : Type*} [AddCommMonoid R] (J : Finset (Fin d)) (f : Fin d → R) :
    (∑ i, f (classOriginal J i)) = ∑ j ∈ J, f j := by
  rw [← Finset.sum_attach J f]
  exact Fintype.sum_equiv (classStateCode J).symm
    (fun i => f (classOriginal J i)) (fun x => f x.val) (fun _ => rfl)

/-- Every emission is nonnegative on the class when the original emissions are. -/
theorem classEmission_nonneg (J : Finset (Fin d)) (hM : ∀ a i j, 0 ≤ M a i j)
    (a : Fin b) (i j : Fin (Fintype.card {s // s ∈ J})) :
    0 ≤ classEmission M J a i j := hM _ _ _

/-- A zero hidden transition entry forces all its labelled entries to vanish. -/
theorem emission_eq_zero_of_transition_eq_zero (hM : ∀ a i j, 0 ≤ M a i j)
    {i j : Fin d} (hz : hiddenTransition M i j = 0) (a : Fin b) : M a i j = 0 := by
  simp only [hiddenTransition, Matrix.sum_apply] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hM a i j)).mp hz a (Finset.mem_univ a)

/-- Paths from a closed class cannot emit any word ending outside the class. -/
theorem classEmissionProduct_zero (J : Finset (Fin d))
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (w : List (Fin b)) (i j : Fin d) (hi : i ∈ J) (hj : j ∉ J) :
    emissionProduct M w i j = 0 := by
  have hzero (a : Fin b) (i k : Fin d) (hi : i ∈ J) (hk : k ∉ J) : M a i k = 0 := by
    apply emission_eq_zero_of_transition_eq_zero M hM _ a
    have hnon : 0 ≤ hiddenTransition M i k := by
      simp only [hiddenTransition, Matrix.sum_apply]
      exact Finset.sum_nonneg fun a _ => hM a _ _
    exact le_antisymm (le_of_not_gt (fun h => hk (hJ.edge_mem _ hi h))) hnon
  induction w generalizing i with
  | nil =>
      have he : i ≠ j := fun h => hj (h ▸ hi)
      simp [emissionProduct, he]
  | cons a w ih =>
      change (M a * emissionProduct M w) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ J
      · rw [ih k hk,mul_zero]
      · rw [hzero a i k hi hk,zero_mul]

/-- One-word products on the restricted class agree entrywise with the
corresponding entries of the original matrices. -/
theorem classEmissionProduct (J : Finset (Fin d))
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (w : List (Fin b)) (i j : Fin (Fintype.card {s // s ∈ J})) :
    emissionProduct (classEmission M J) w i j =
      emissionProduct M w (classOriginal J i) (classOriginal J j) := by
  induction w generalizing i j with
  | nil =>
      have he : classOriginal J i = classOriginal J j ↔ i = j :=
        (classOriginal_injective J).eq_iff
      simp [emissionProduct, Matrix.one_apply, he]
  | cons a w ih =>
      change (classEmission M J a * emissionProduct (classEmission M J) w) i j =
        (M a * emissionProduct M w) (classOriginal J i) (classOriginal J j)
      simp only [Matrix.mul_apply, ih, classEmission, Matrix.submatrix_apply]
      rw [classSum_eq J (fun s => M a (classOriginal J i) s * emissionProduct M w s (classOriginal J j))]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have he := classEmissionProduct_zero M J hM hJ [a] (classOriginal J i) s
        (classOriginal_mem J i) hs
      have hEntry : M a (classOriginal J i) s = 0 := by simpa [emissionProduct] using he
      rw [hEntry,zero_mul]

/-- Starting from a class state gives the same law before and after restriction. -/
theorem classStateEmissionMass (J : Finset (Fin d))
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (w : List (Fin b)) (i : Fin (Fintype.card {s // s ∈ J})) :
    stateEmissionMass (classEmission M J) i w = stateEmissionMass M (classOriginal J i) w := by
  simp only [stateEmissionMass, classEmissionProduct M J hM hJ]
  rw [classSum_eq]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
    classEmissionProduct_zero M J hM hJ w (classOriginal J i) j (classOriginal_mem J i) hj)

/-- The class transition matrix is the corresponding restriction of the
unlabelled hidden transition. -/
theorem classEmission_hiddenTransition (J : Finset (Fin d)) :
    hiddenTransition (classEmission M J) =
      (hiddenTransition M).submatrix (classOriginal J) (classOriginal J) := by
  ext i j
  simp only [hiddenTransition, Matrix.sum_apply, Matrix.submatrix_apply, classEmission]

/-- The class emissions have unit row sums. -/
theorem classEmission_stochastic (J : Finset (Fin d)) (hM : ∀ a i j, 0 ≤ M a i j)
    (hS : ∀ i, (∑ a, ∑ j, M a i j) = 1)
    (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (i : Fin (Fintype.card {s // s ∈ J})) :
    (∑ a, ∑ j, classEmission M J a i j) = 1 := by
  let P := hiddenTransition M
  have h := Matrix.sum_row_of_mem_rowStochastic
    (closedClass_restriction_rowStochastic P (hiddenTransition_rowStochastic M hM hS) J hJ)
    ((classStateCode J).symm i)
  change (∑ j : {j // j ∈ J}, P (classOriginal J i) j.val) = 1 at h
  rw [Finset.univ_eq_attach J, Finset.sum_attach J (fun j => P (classOriginal J i) j)] at h
  simp only [classEmission, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  simp_rw [← Matrix.sum_apply]
  exact (classSum_eq J (fun j => P (classOriginal J i) j)).trans h

end

end Agafonov.Algthermo.StorageGibbs
