module
public import Agafonov.Algthermo.Energy.ChannelMixing
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-!
# Random permutations as transition kernels

The return action in §4 of *Partition functions of finite-state energies
and loss of normality* drives a finite permutation chain with a discrete
block law. Each entry is the probability of all blocks taking the given
source cluster to the given destination.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators Classical

/-- A discrete mixture of permutations, read in source-to-target order. -/
noncomputable def permutationKernel {I Ω : Type*}
    (q : Ω → ℝ) (σ : Ω → Equiv.Perm I) (i j : I) : ℝ :=
  ∑' x, if σ x i = j then q x else 0

private theorem permutationFiber_summable {I Ω : Type*}
    (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : Summable q) (σ : Ω → Equiv.Perm I) (i j : I) :
    Summable fun x => if σ x i = j then q x else 0 := by
  classical
  exact hs.of_nonneg_of_le (fun x => by split_ifs <;> first | exact hq x | exact le_rfl)
    (fun x => by split_ifs <;> first | exact hq x | exact le_rfl)

/-- Each row of a probabilistic mixture of permutations has mass one. -/
theorem permutationKernel_row_sum {I Ω : Type*} [Fintype I]
    (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : HasSum q 1) (σ : Ω → Equiv.Perm I) (i : I) :
    (∑ j, permutationKernel q σ i j) = 1 := by
  classical
  unfold permutationKernel
  rw [← Summable.tsum_finsetSum
    (fun j _ => permutationFiber_summable q hq hs.summable σ i j)]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hs.tsum_eq

/-- Each column of a probabilistic mixture of permutations has mass one. -/
theorem permutationKernel_column_sum {I Ω : Type*} [Fintype I]
    (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : HasSum q 1) (σ : Ω → Equiv.Perm I) (j : I) :
    (∑ i, permutationKernel q σ i j) = 1 := by
  classical
  unfold permutationKernel
  rw [← Summable.tsum_finsetSum
    (fun i _ => permutationFiber_summable q hq hs.summable σ i j)]
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro x
  exact (Equiv.sum_comp (σ x) (fun k => if k = j then q x else 0)).trans (by simp)

/-- Any positive-probability block taking one cluster to another gives a
positive transition entry. -/
theorem permutationKernel_pos_of_action {I Ω : Type*}
    (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : Summable q) (σ : Ω → Equiv.Perm I)
    {i j : I} (x : Ω) (hx : 0 < q x) (hact : σ x i = j) :
    0 < permutationKernel q σ i j := by
  classical
  have hnonneg (y : Ω) : 0 ≤ (if σ y i = j then q y else 0) := by
    split_ifs <;> first | exact hq y | exact le_rfl
  have h := (permutationFiber_summable q hq hs σ i j).sum_le_tsum {x} (fun y _ => hnonneg y)
  rw [Finset.sum_singleton, ite_eq_left hact] at h
  exact hx.trans_le h

end Agafonov.Algthermo.Energy
