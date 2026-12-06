module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# A threshold estimate for stretched source correlations

For item 7, Theorem 4, the information bound may be applied only to
windows whose correlation exceeds a fixed threshold. The remaining
windows cost at most the threshold times their total weight.
-/

namespace Agafonov.Algthermo.Order

open scoped BigOperators Classical

/-- Bound an average of stretched correlations by the total weight
of the windows with large absolute correlation and a uniform threshold term. -/
theorem stretch_correlation_threshold {P J : Type*} (phases : Finset P) (windows : P → Finset J)
    (weight : P → ℝ) (correlation : P → J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ p ∈ phases, 0 ≤ weight p)
    (hc : ∀ p ∈ phases, ∀ j ∈ windows p, |correlation p j| ≤ 1) :
    |∑ p ∈ phases, weight p * ∑ j ∈ windows p, correlation p j| ≤
      ε * (∑ p ∈ phases, weight p * ((windows p).card : ℝ)) +
        ∑ p ∈ phases, weight p * (((windows p).filter fun j => ε < |correlation p j|).card : ℝ) := by
  classical
  let large (p : P) (j : J) := ε < |correlation p j|
  have H (p : P) (hp : p ∈ phases) :
      |∑ j ∈ windows p, correlation p j| ≤
        ε * ((windows p).card : ℝ) + ((windows p).filter (large p)).card := by
    calc
      _ ≤ ∑ j ∈ windows p, |correlation p j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ windows p, (ε + if large p j then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases h : large p j
        · rw [ite_eq_left h]
          exact (hc p hp j hj).trans (by linarith)
        · rw [ite_eq_right h, add_zero]
          exact le_of_not_gt h
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [mul_comm]
  calc
    _ ≤ ∑ p ∈ phases, |weight p * ∑ j ∈ windows p, correlation p j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ phases, weight p * (ε * ((windows p).card : ℝ) + ((windows p).filter (large p)).card) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul, abs_of_nonneg (hw p hp)]
      exact mul_le_mul_of_nonneg_left (H p hp) (hw p hp)
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring

end Agafonov.Algthermo.Order
