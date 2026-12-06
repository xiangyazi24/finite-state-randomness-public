module
public import Agafonov.Algthermo.StorageGibbs.ClosedClasses
public import Agafonov.FiniteStationary
@[expose] public section

/-!
# Closed classes of the hidden transition matrix

The finite graph of positive transition entries supplies the closed
classes in *Gibbs-generic likelihood ratios*, §3. Closed-set mass
is nondecreasing with the number of hidden steps.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Relation
open scoped BigOperators Matrix

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Matrix Q Q ℝ)

/-- A path of positive transitions gives a positive transition power. -/
theorem positive_power_of_reaches (hP : ∀ i j, 0 ≤ P i j)
    {i j : Q} (h : ReflTransGen (fun i j => 0 < P i j) i j) :
    ∃ n : ℕ, 0 < (P^n) i j := by
  induction h with
  | refl => exact ⟨0,by simp⟩
  | @tail j k _ hEdge ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact (mul_pos hn hEdge).trans_le
        (Finset.single_le_sum (fun z _ => mul_nonneg (Matrix.pow_apply_nonneg hP n i z) (hP z k))
          (Finset.mem_univ j))

/-- A nonempty closed class inherits a stochastic transition matrix
on its subtype of states. -/
theorem closedClass_restriction_rowStochastic
    (hP : P ∈ Matrix.rowStochastic ℝ Q) (J : Finset Q)
    (hJ : IsClosedClass (fun i j => 0 < P i j) J) :
    P.submatrix (fun i : {j // j ∈ J} => i.val) (fun j : {j // j ∈ J} => j.val) ∈
      Matrix.rowStochastic ℝ {j // j ∈ J} := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => Matrix.nonneg_of_mem_rowStochastic hP, fun i => ?_⟩
  have hz (j : Q) (hj : j ∉ J) : P i j = 0 := by
    by_contra hne
    exact hj (hJ.edge_mem _ i.property (lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hP) (Ne.symm hne)))
  change (∑ j : {j // j ∈ J}, P i j) = 1
  rw [Finset.univ_eq_attach J, Finset.sum_attach J (fun j => P i j)]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hz j hj)).trans
    (Matrix.sum_row_of_mem_rowStochastic hP _)

/-- A restricted closed class is irreducible. For the diagonal use a
positive first transition followed by a return path. -/
theorem closedClass_restriction_irreducible
    (hP : P ∈ Matrix.rowStochastic ℝ Q) (J : Finset Q)
    (hJ : IsClosedClass (fun i j => 0 < P i j) J) :
    (P.submatrix (fun i : {j // j ∈ J} => i.val) (fun j : {j // j ∈ J} => j.val)).IsIrreducible := by
  let A := P.submatrix (fun i : {j // j ∈ J} => i.val) (fun j : {j // j ∈ J} => j.val)
  have hS : A ∈ Matrix.rowStochastic ℝ {j // j ∈ J} :=
    closedClass_restriction_rowStochastic P hP J hJ
  have hnon (i j : {j // j ∈ J}) : 0 ≤ A i j := Matrix.nonneg_of_mem_rowStochastic hS
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun i j => hnon i j)).mpr
  intro i j
  obtain ⟨k,hk⟩ : ∃ k, 0 < A i k := by
    by_contra h
    push Not at h
    have hzero : ∑ k, A i k = 0 := Finset.sum_eq_zero fun k _ =>
      le_antisymm (h k) (hnon _ _)
    rw [Matrix.sum_row_of_mem_rowStochastic hS i] at hzero
    exact one_ne_zero hzero
  obtain ⟨n,hn⟩ := positive_power_of_reaches A hnon (hJ.internal_reaches _ k j)
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  rw [pow_succ', Matrix.mul_apply]
  exact (mul_pos hk hn).trans_le
    (Finset.single_le_sum (fun z _ => mul_nonneg (hnon i z) (Matrix.pow_apply_nonneg hnon n z j))
      (Finset.mem_univ k))

/-- Once a set is closed, an additional transition preserves all
probability already in it. -/
theorem closedMass_mono (hP : P ∈ Matrix.rowStochastic ℝ Q)
    (J : Finset Q) (hJ : ∀ i ∈ J, ∀ j, 0 < P i j → j ∈ J) (i : Q) :
    Monotone (fun n : ℕ => ∑ j ∈ J, (P^n) i j) := by
  apply monotone_nat_of_le_succ
  intro n
  have hR (k : Q) (hk : k ∈ J) : ∑ j ∈ J, P k j = 1 := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).trans
      (Matrix.sum_row_of_mem_rowStochastic hP _)
    intro j _ hj
    by_contra hne
    exact hj (hJ k hk j (lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hP) (Ne.symm hne)))
  simp only [pow_succ, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ k ∈ J, (P^n) i k * ∑ j ∈ J, P k j := by
      exact Finset.sum_congr rfl fun k hk => by rw [hR k hk,mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      mul_nonneg (Matrix.pow_apply_nonneg (fun i j => Matrix.nonneg_of_mem_rowStochastic hP) n i k)
        (Finset.sum_nonneg fun _ _ => Matrix.nonneg_of_mem_rowStochastic hP)

end

end Agafonov.Algthermo.StorageGibbs
