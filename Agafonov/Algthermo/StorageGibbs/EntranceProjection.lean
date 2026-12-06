module
public import Agafonov.Algthermo.StorageGibbs.ClassProjection
@[expose] public section

/-!
# First entrances and likelihoods resolved by closed class

The class contributions in *Gibbs-generic likelihood ratios*, §3,
follow by multiplying the first-entrance expansion by a class projection.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

/-- Left multiplication by a class projection retains the corresponding rows. -/
theorem stateProjection_mul_apply {d : ℕ} (S : Finset (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (stateProjection S * A) i j = if i ∈ S then A i j else 0 := by
  classical
  simp only [stateProjection, Matrix.diagonal_mul]
  split <;> simp

/-- Right multiplication by a class projection retains the corresponding columns. -/
theorem mul_stateProjection_apply {d : ℕ} (S : Finset (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (A * stateProjection S) i j = if j ∈ S then A i j else 0 := by
  classical
  simp only [stateProjection, Matrix.mul_diagonal]
  split <;> simp

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

private theorem closed_projection_wordProduct (hM : ∀ a i j, 0 ≤ M a i j)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (v : List (Fin b)) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    stateProjection S * emissionProduct M v * stateProjection J =
      stateProjection J * emissionProduct M v := by
  classical
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  have hJS : J ⊆ S := fun i hi => Finset.mem_biUnion.mpr
    ⟨J,(mem_closedClasses _).mpr hJ,hi⟩
  ext i j
  simp only [mul_stateProjection_apply,stateProjection_mul_apply]
  change (if j ∈ J then (if i ∈ S then emissionProduct M v i j else 0) else 0) =
    if i ∈ J then emissionProduct M v i j else 0
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · rw [ite_eq_left hj, ite_eq_left (hJS hi), ite_eq_left hi]
    · rw [ite_eq_right hj, ite_eq_left hi, classEmissionProduct_zero M J hM hJ v i j hi hj]
  · by_cases hj : j ∈ J
    · by_cases hiS : i ∈ S
      · obtain ⟨K,hKc,hiK⟩ := Finset.mem_biUnion.mp hiS
        have hK := (mem_closedClasses _).mp hKc
        have hjK : j ∉ K := fun hjK => hi ((hK.eq_of_mem _ hJ hjK hj) ▸ hiK)
        rw [ite_eq_left hj, ite_eq_left hiS, ite_eq_right hi, classEmissionProduct_zero M K hM hK v i j hiK hjK]
      · rw [ite_eq_left hj, ite_eq_right hiS, ite_eq_right hi]
    · rw [ite_eq_right hj, ite_eq_right hi]

/-- The complement projection annihilates every selected subclass projection. -/
theorem outside_class_projection {d : ℕ} {S J : Finset (Fin d)} (h : J ⊆ S) :
    (1-stateProjection S : Matrix (Fin d) (Fin d) ℝ) * stateProjection J = 0 := by
  classical
  ext i j
  rw [mul_stateProjection_apply]
  by_cases hj : j∈J
  · rw [ite_eq_left hj]
    by_cases he : i=j
    · subst i
      simp [stateProjection,h hj]
    · simp [stateProjection,he]
  · simp [hj]

/-- Only first entrances into J contribute to the output paths ending in J. -/
theorem classEntrance_product (hM : ∀ a i j, 0 ≤ M a i j)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (w : List (Fin b)) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    emissionProduct M w * stateProjection J =
      ∑ t ∈ Finset.range (w.length+1),
        emissionProduct (fun a => outsideRows S (M a)) (w.take t) *
          (stateProjection J * emissionProduct M (w.drop t)) := by
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  have hJS : J ⊆ S := fun i hi => Finset.mem_biUnion.mpr ⟨J,(mem_closedClasses _).mpr hJ,hi⟩
  change emissionProduct M w * stateProjection J = _
  rw [emissionProduct_firstEntrance M (stateProjection S) w, add_mul,
    mul_assoc _ (1-stateProjection S) _, outside_class_projection hJS, mul_zero, zero_add,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  change (emissionProduct (fun a => outsideRows S (M a)) (w.take t) * stateProjection S *
      emissionProduct M (w.drop t)) * stateProjection J = _
  rw [mul_assoc _ (emissionProduct M (w.drop t)), mul_assoc _ (stateProjection S),
    ← mul_assoc (stateProjection S), closed_projection_wordProduct M hM J hJ]

/-- The hidden mass functional on matrices is linear. -/
def matrixMass {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun := fun A => ∑ i, ∑ j, α i * A i j
  map_add' A B := by simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The part of the word likelihood consisting of paths ending in J. -/
def classEndMass (α : Fin d → ℝ) (J : Finset (Fin d)) (w : List (Fin b)) : ℝ :=
  matrixMass α (emissionProduct M w * stateProjection J)

/-- For nonnegative initial weight, each class contribution is nonnegative. -/
theorem classEndMass_nonneg (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hM : ∀ a i j, 0 ≤ M a i j) (J : Finset (Fin d)) (w : List (Fin b)) :
    0 ≤ classEndMass M α J w := by
  classical
  unfold classEndMass
  change 0 ≤ ∑ i, ∑ j, α i * ((emissionProduct M w * stateProjection J) i j)
  simp only [mul_stateProjection_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hα i) (by split <;> first | exact emissionProduct_nonnegative M hM _ _ _ | exact le_rfl)

/-- The complete mass splits into terminal transient mass and the
class contributions. -/
theorem emissionMass_classes_split (α : Fin d → ℝ) (w : List (Fin b)) :
    let C := closedClasses (fun i j => 0 < hiddenTransition M i j)
    let S := C.biUnion id
    emissionMass M α w =
      matrixMass α (emissionProduct M w * (1-stateProjection S)) +
        ∑ J ∈ C, classEndMass M α J w := by
  let C := closedClasses (fun i j => 0 < hiddenTransition M i j)
  let S := C.biUnion id
  change matrixMass α (emissionProduct M w) = _
  simp only [classEndMass, ← map_sum, ← Finset.mul_sum, sum_closedClass_projections, ← map_add, ← mul_add]
  change _ = matrixMass α (emissionProduct M w * (1-stateProjection S+stateProjection S))
  rw [sub_add_cancel, mul_one]

end

end Agafonov.Algthermo.StorageGibbs
