module
public import Agafonov.Algthermo.StorageGibbs.RestrictedStationary
@[expose] public section

/-!
# Stationary rows on the retained class

The finite stationary law of a closed class in *Gibbs-generic
likelihood ratios*, §3, determines every stationary subprobability
row of the retained system up to its total mass.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (hS : ∀ i, (∑ a, ∑ j, M a i j) = 1)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)

include hM hS hJ in
/-- Irreducibility transfers through the finite ordinal indexing of the class. -/
theorem classHidden_irreducible : (hiddenTransition (classEmission M J)).IsIrreducible := by
  let P := hiddenTransition M
  let A := P.submatrix (fun i : {j // j∈J} => i.val) (fun j : {j // j∈J} => j.val)
  let e := (classStateCode J).symm
  have hA := closedClass_restriction_irreducible P (hiddenTransition_rowStochastic M hM hS) J hJ
  rw [classEmission_hiddenTransition]
  change (A.submatrix e e).IsIrreducible
  apply (Matrix.isIrreducible_iff_exists_pow_pos (A := A.submatrix e e)
    (fun i j => hA.nonneg (e i) (e j))).mpr
  intro i j
  obtain ⟨n,hn,hij⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA (e i) (e j)
  refine ⟨n,hn,?_⟩
  have he (n : ℕ) : (A.submatrix e e)^n = (A^n).submatrix e e := by
    induction n with
    | zero => simp [Matrix.submatrix_one_equiv]
    | succ n ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv _ _ _ e _, pow_succ]
  change 0 < ((A.submatrix e e)^n) i j
  rw [he]
  exact hij

include hM hS hJ in
/-- The class law exists and is strictly positive on its states. -/
theorem exists_classStationary :
    ∃ π : Fin (Fintype.card {i // i ∈ J}) → ℝ,
      FiniteMarkov.IsStationary (hiddenTransition (classEmission M J)) π ∧ ∀ i, 0 < π i := by
  obtain ⟨i,hi⟩ := hJ.1
  let : Nonempty (Fin (Fintype.card {i // i ∈ J})) := ⟨classStateCode J ⟨i,hi⟩⟩
  obtain ⟨π,hπ⟩ := FiniteMarkov.exists_stationary
    (hiddenTransition_rowStochastic _ (classEmission_nonneg M J hM)
      (classEmission_stochastic M J hM hS hJ))
  exact ⟨π,hπ,hπ.pos (classHidden_irreducible M hM hS J hJ)⟩

include hM hJ in
/-- Starting in J preserves all word likelihoods after the other
closed classes are removed. -/
theorem restricted_classStateMass (w : List (Fin b)) (i : Fin (Fintype.card {s // s∈J})) :
    let F := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
    stateEmissionMass (restrictedEmission M F) (classOriginal J i) w =
      stateEmissionMass (classEmission M J) i w := by
  let F := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
  let M' := restrictedEmission M F
  rw [classStateEmissionMass M J hM hJ]
  unfold stateEmissionMass
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ J
  · exact otherClasses_restriction_preserves M hM hJ w _ _ hj
  · have hM' (a : Fin b) (i j : Fin d) : 0 ≤ M' a i j := by
      simp only [M', restrictedEmission_apply]
      split <;> simp [hM]
    have hLe (a : Fin b) (i j : Fin d) : M' a i j ≤ M a i j := by
      simp only [M', restrictedEmission_apply]
      split <;> simp [hM]
    have hprod (w : List (Fin b)) (i j : Fin d) :
        emissionProduct M' w i j ≤ emissionProduct M w i j := by
      induction w generalizing i with
      | nil => exact le_rfl
      | cons a w ih =>
          change (M' a * emissionProduct M' w) i j ≤ (M a * emissionProduct M w) i j
          simp only [Matrix.mul_apply]
          exact Finset.sum_le_sum fun k _ => mul_le_mul (hLe _ _ _) (ih k)
            (emissionProduct_nonnegative M' hM' _ _ _) (hM _ _ _)
    have hzero := classEmissionProduct_zero M J hM hJ w _ _ (classOriginal_mem J i) hj
    have hbound := hprod w (classOriginal J i) j
    rw [hzero] at hbound ⊢
    exact le_antisymm hbound (emissionProduct_nonnegative M' hM' _ _ _)

include hM hS hJ in
/-- A stationary subprobability row restricts to a scalar multiple of
the positive stationary row of the retained class. -/
theorem restrictedStationary_class_vector (π : Fin (Fintype.card {i // i ∈ J}) → ℝ)
    (hπ : FiniteMarkov.IsStationary (hiddenTransition (classEmission M J)) π)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) (hv₁ : ∑ i, v i ≤ 1)
    (hstat : v ᵥ* hiddenTransition (restrictedEmission M
      (((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id)) = v) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ i, v (classOriginal J i) = c * π i := by
  classical
  let F := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
  let A := hiddenTransition (restrictedEmission M F)
  let B := hiddenTransition (classEmission M J)
  let u (i : Fin (Fintype.card {i // i ∈ J})) := v (classOriginal J i)
  have hF (i : Fin (Fintype.card {i // i ∈ J})) : classOriginal J i ∉ F :=
    fun h => Finset.disjoint_left.mp (complementClass_disjoint M J hJ) h (classOriginal_mem J i)
  have hSup := otherClasses_stationary_support M hM hS J v hv hstat
  have hstatU : u ᵥ* B = u := by
    funext i
    have he (j : Fin (Fintype.card {i // i ∈ J})) : B j i = A (classOriginal J j) (classOriginal J i) := by
      simp only [B, A, classEmission_hiddenTransition, Matrix.submatrix_apply,
        restricted_hiddenTransition_apply, ite_eq_right (not_or.mpr ⟨hF j,hF i⟩)]
    change (∑ j, u j * B j i) = u i
    simp_rw [he]
    unfold u
    rw [classSum_eq J (fun j => v j * A j (classOriginal J i))]
    have h := congrFun hstat (classOriginal J i)
    change (∑ j, v j * A j (classOriginal J i)) = _ at h
    exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hSup j hj,zero_mul])).trans h
  let c := ∑ i, u i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hv _
  have hcle : c ≤ 1 := by
    unfold c u
    rw [classSum_eq J v]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hv i)).trans hv₁
  refine ⟨c,hc,hcle,fun i => ?_⟩
  by_cases he : c = 0
  · rw [he,zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv (classOriginal J i))).mp he i (Finset.mem_univ i)
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm he)
    let p := c⁻¹ • u
    have hp : FiniteMarkov.IsStationary B p := by
      refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr hc) (hv _), ?_⟩,?_⟩
      · change (∑ i, c⁻¹ * u i) = 1
        rw [← Finset.mul_sum, show (∑ i,u i) = c from rfl, inv_mul_cancel₀ he]
      · change (c⁻¹ • u) ᵥ* B = c⁻¹ • u
        rw [Matrix.smul_vecMul,hstatU]
    have hEq := hp.unique (classHidden_irreducible M hM hS J hJ) hπ
    have h := congrFun hEq i
    change c⁻¹ * u i = π i at h
    change u i = c * π i
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

end

end Agafonov.Algthermo.StorageGibbs
