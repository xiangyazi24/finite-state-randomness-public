module
public import Agafonov.Algthermo.StorageGibbs.ClassProjection
public import Agafonov.Algthermo.StorageGibbs.SubstochasticCesaro
@[expose] public section

/-!
# Stationary rows after removing competing closed classes

For the nonmatching-class estimate in *Gibbs-generic likelihood
ratios*, §3, any stationary subprobability row left after killing
the other closed classes is supported in the retained class.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

/-- A closed state cannot reach its complement at any finite time. -/
theorem closed_power_zero {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (S : Finset (Fin d)) (hS : ∀ i ∈ S, ∀ j, 0 < P i j → j ∈ S)
    (n : ℕ) (i j : Fin d) (hi : i ∈ S) (hj : j ∉ S) :
    (P^n) i j = 0 := by
  have hEdge (i k : Fin d) (hi : i ∈ S) (hk : k ∉ S) : P i k = 0 :=
    le_antisymm (le_of_not_gt (fun h => hk (hS i hi k h))) (hP i k)
  induction n generalizing i with
  | zero =>
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hne]
  | succ n ih =>
      rw [pow_succ',Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ S
      · rw [ih k hk,mul_zero]
      · rw [hEdge i k hi hk,zero_mul]

/-- Matrix entry comparison propagates from nonnegative matrices to powers. -/
theorem nonnegative_pow_entry_mono {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hP : ∀ i j, 0 ≤ P i j) (hLe : ∀ i j, A i j ≤ P i j)
    (n : ℕ) (i j : Fin d) : (A^n) i j ≤ (P^n) i j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
      simp only [pow_succ,Matrix.mul_apply]
      exact Finset.sum_le_sum fun k _ => mul_le_mul (ih i k) (hLe k j) (hA k j)
        (Matrix.pow_apply_nonneg hP n i k)

/-- If a stochastic transition has a uniformly escaping transient
part, no stationary nonnegative row of a smaller matrix can charge it. -/
theorem submatrix_stationary_transient_zero {d : ℕ} (P A : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) (hA : ∀ i j, 0 ≤ A i j)
    (hLe : ∀ i j, A i j ≤ P i j) (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hstat : v ᵥ* A = v) :
    let S := (closedClasses (fun i j => 0 < P i j)).biUnion id
    ∀ j ∉ S, v j = 0 := by
  classical
  let S := (closedClasses (fun i j => 0 < P i j)).biUnion id
  change ∀ j ∉ S, v j = 0
  let T := outsideRows S P
  let C := Finset.univ \ S
  have hp (i j : Fin d) : 0 ≤ P i j := Matrix.nonneg_of_mem_rowStochastic hP
  have ht (i j : Fin d) : 0 ≤ T i j := by
    simp only [T, outsideRows_apply]
    split <;> simp [hp]
  have hC (i : Fin d) : i ∈ C ↔ i ∉ S := by simp [C]
  have hClosed (i : Fin d) (hi : i ∈ S) (j : Fin d) (hj : 0 < P i j) : j ∈ S :=
    closedClasses_biUnion_closed _ hi hj
  have hA_zero (n : ℕ) (i j : Fin d) (hi : i ∈ S) (hj : j ∉ S) : (A^n) i j = 0 :=
    le_antisymm ((nonnegative_pow_entry_mono hA hp hLe n i j).trans_eq
      (closed_power_zero P hp S hClosed n i j hi hj)) (Matrix.pow_apply_nonneg hA n i j)
  have hPow (n : ℕ) (i j : Fin d) (hj : j ∉ S) : (A^n) i j ≤ (T^n) i j := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
        by_cases hi : i ∈ S
        · rw [hA_zero _ i j hi hj]
          exact Matrix.pow_apply_nonneg ht _ _ _
        · simp only [pow_succ',Matrix.mul_apply]
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul (by simpa only [T, outsideRows_apply, ite_eq_right hi] using hLe i k)
            (ih k) (Matrix.pow_apply_nonneg hA n k j) (ht _ _)
  obtain ⟨L,r,_,_,hr₁,hR⟩ := outsideRows_uniform_pow P hP
  have hMass (i : Fin d) : (∑ j ∈ C, (A^L) i j) ≤ r := by
    refine (Finset.sum_le_sum fun j hj => hPow L i j ((hC j).mp hj)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Matrix.pow_apply_nonneg ht _ _ _)).trans (hR i)
  have hsum : (∑ j ∈ C, v j) ≤ r * (∑ j ∈ C, v j) := by
    have hs := FiniteMarkov.stationary_pow hstat L
    conv_lhs => rw [← hs]
    simp only [Matrix.vecMul,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have he : (∑ i, v i * ∑ j ∈ C, (A^L) i j) =
        ∑ i ∈ C, v i * ∑ j ∈ C, (A^L) i j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have his : i ∈ S := by by_contra hn; exact hi ((hC i).mpr hn)
      rw [Finset.sum_eq_zero (fun j hj => hA_zero _ i j his ((hC j).mp hj)),mul_zero]
    rw [he,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left (hMass i) (hv i)
  have hzero : (∑ j ∈ C,v j) = 0 := by
    have hnon := Finset.sum_nonneg (s := C) (fun j _ => hv j)
    by_contra hne
    have hpos := lt_of_le_of_ne hnon (Ne.symm hne)
    have hstrict := mul_lt_mul_of_pos_right hr₁ hpos
    rw [one_mul] at hstrict
    exact (not_lt_of_ge hsum) hstrict
  intro j hj
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hzero j ((hC j).mpr hj)

/-- The hidden transition of the restricted system deletes exactly
the rows and columns already deleted from each emission. -/
theorem restricted_hiddenTransition_apply {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (i j : Fin d) :
    hiddenTransition (restrictedEmission M S) i j =
      if i∈S ∨ j∈S then 0 else hiddenTransition M i j := by
  simp only [hiddenTransition,Matrix.sum_apply,restrictedEmission_apply]
  split <;> simp_all

/-- A stationary nonnegative row for paths retained for J has all its
support in J. -/
theorem otherClasses_stationary_support {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (hS : ∀ i, (∑ a,∑ j, M a i j)=1)
    (J : Finset (Fin d))
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hstat : v ᵥ* hiddenTransition (restrictedEmission M
      (((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id)) = v) :
    ∀ i ∉ J, v i = 0 := by
  classical
  let P := hiddenTransition M
  let C := closedClasses (fun i j => 0 < P i j)
  let S := C.biUnion id
  let F := (C.erase J).biUnion id
  let A := hiddenTransition (restrictedEmission M F)
  have hp := hiddenTransition_rowStochastic M hM hS
  have hA (i j : Fin d) : 0 ≤ A i j := by
    simp only [A, restricted_hiddenTransition_apply]
    split
    · exact le_rfl
    · exact Matrix.nonneg_of_mem_rowStochastic hp
  have hLe (i j : Fin d) : A i j ≤ P i j := by
    simp only [A, restricted_hiddenTransition_apply]
    split
    · exact Matrix.nonneg_of_mem_rowStochastic hp
    · exact le_rfl
  intro i hi
  by_cases his : i ∈ S
  · obtain ⟨K,hK,hiK⟩ := Finset.mem_biUnion.mp his
    have hne : K ≠ J := fun h => hi (h ▸ hiK)
    have hiF : i ∈ F := Finset.mem_biUnion.mpr ⟨K,Finset.mem_erase.mpr ⟨hne,hK⟩,hiK⟩
    have hzero (j : Fin d) : A j i = 0 := by
      simp only [A, restricted_hiddenTransition_apply, ite_eq_left (.inr hiF : j ∈ F ∨ i ∈ F)]
    have h := congrFun hstat i
    change (∑ j, v j * A j i) = v i at h
    simp only [hzero,mul_zero,Finset.sum_const_zero] at h
    exact h.symm
  · exact submatrix_stationary_transient_zero P A hp hA hLe v hv hstat i his

end

end Agafonov.Algthermo.StorageGibbs
