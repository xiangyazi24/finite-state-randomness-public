module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Agafonov.Algthermo.Order.PairGeometry
@[expose] public section

/-!
# Density of integers avoiding a finite set of primes

For the multiplicative mask of item 7, Theorem 4, a finite set of
small prime divisors supplies predictors on all but a small fraction
of the integers. The exceptional density is the totient ratio of the
product of these primes.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The reciprocal sums over finite initial sets of primes are unbounded. -/
theorem exists_prime_reciprocal_sum_gt (A : ℝ) :
    ∃ K : ℕ, A < ∑ p ∈ K.primesBelow, (1 : ℝ) / p := by
  by_contra! H
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (fun n => ?_) (c := A) (fun n => ?_)
  · simp only [Set.indicator_apply]
    split <;> positivity
  · simpa only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
      Nat.primesBelow] using H n

/-- A finite initial prime product has arbitrarily small totient ratio. -/
theorem exists_primorial_small_totient_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, let M := ∏ p ∈ K.primesBelow, p
      0 < M ∧ (M.totient : ℝ) / M < ε := by
  obtain ⟨K, hK⟩ := exists_prime_reciprocal_sum_gt (-Real.log ε)
  let P := K.primesBelow
  let M := ∏ p ∈ P, p
  have hM : 0 < M := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesBelow hp).pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hP : M.primeFactors = P := Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primesBelow hp)
  refine ⟨K, hM, ?_⟩
  have hR : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    have H := Nat.totient_eq_mul_prod_factors M
    rw [hP] at H
    have H' := congrArg (fun x : ℚ => (x : ℝ)) H
    push_cast at H'
    exact H'
  change (M.totient : ℝ) / (M : ℝ) < ε
  rw [hR, mul_div_cancel_left₀ _ hMr.ne']
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-(1 : ℝ) / p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply sub_nonneg.mpr
        apply inv_le_one_of_one_le₀
        exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le
      · intro p _
        have H := Real.add_one_le_exp (-(1 : ℝ) / p)
        simpa only [neg_div, one_div, sub_eq_add_neg, add_comm] using H
    _ = Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) := by
      rw [← Real.exp_sum]
      simp only [neg_div, Finset.sum_neg_distrib]
    _ < ε := by
      rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.mpr (by change -Real.log ε < ∑ p ∈ P, (1 : ℝ) / p at hK; linarith)

/-- The coprime count in an interval is bounded by its length times
the totient ratio plus a single incomplete period. -/
theorem count_coprime_Ico_bound {M : ℕ} (hM : 0 < M) (a N : ℕ) :
    (((Finset.Ico a (a+N)).filter (fun n => M.Coprime n)).card : ℝ) ≤
      ((M.totient : ℝ) / M) * N + M.totient := by
  calc
    _ ≤ (M.totient : ℝ) * ((N / M : ℕ) + 1) := by
      exact_mod_cast Nat.Ico_filter_coprime_le a N hM.ne'
    _ ≤ (M.totient : ℝ) * ((N : ℝ) / M + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have H := Nat.cast_div_le (α := ℝ) (m := N) (n := M)
      linarith
    _ = _ := by ring

end

end Agafonov.Algthermo.Order
