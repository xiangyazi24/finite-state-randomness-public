module
public import Agafonov.Algthermo.Energy.ReturnDeficits
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Exponential deficit families

The deficit lemma and Theorem C use this counting implication.

A family of return words with linear energy deficit and linear length
bound contradicts negative normality if it has a sufficiently large
uniform probability. The polynomial cost of grouping letter lengths
drops out of the comparison.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators

/-- Arbitrarily long deficit families whose uniform probability exceeds
a cheaper exponential rate exclude normality at the selected temperature. -/
theorem not_negativeNormal_of_returnDeficitFamilies {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ) (hβ : β < 0)
    {v : List (Fin b)} (hv : v ≠ []) (B : ℕ) (D Q q : ℝ) (hQ : 0 < Q) (hq : 0 < q)
    (hrate : (2 : ℝ)^(β * D) * Q < 1)
    (hfam : ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
      ∃ T : Finset (Fin k → {y : List (Fin b) // FirstReturnWord v y}),
        (∀ Y ∈ T, ((List.ofFn fun i => (Y i).val).flatten).length ≤ B * n) ∧
        (∀ Y ∈ T, let w := (List.ofFn fun i => (Y i).val).flatten
          A w ≤ uniformMeanEnergy A * w.length - D * n) ∧
        q / Q^n ≤ ∑ Y ∈ T, ((b : ℝ) ^ ((List.ofFn fun i => (Y i).val).flatten).length)⁻¹) :
    β ∉ normalTemperatures A := by
  intro hN
  let r := (2 : ℝ)^(β * D) * Q
  have hr0 : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hQ.le
  have hr1 : r < 1 := hrate
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) * r^n) atTop (𝓝 0) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have ht := hs.tendsto_atTop_zero
    simpa only [pow_one] using ht
  have hgap : Tendsto (fun n : ℕ => (((B * n + 1 : ℕ) : ℝ)) * r^n) atTop (𝓝 0) := by
    have ht := (hlin.const_mul (B : ℝ)).add hpow
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul, mul_assoc, one_mul,
      mul_zero, zero_add] using ht
  obtain ⟨N, hN'⟩ := eventually_atTop.mp (hgap.eventually (eventually_lt_nhds hq))
  obtain ⟨n, hn, k, T, hlen, hdef, hmass⟩ := hfam N
  have hup := negativeNormal_returnTuples_lengthRange hb A hA β hβ hN hv k (B*n) T
    (D * n) hlen hdef
  have hmul := (div_le_iff₀ (pow_pos hQ n)).mp (hmass.trans hup)
  have hcast : (2 : ℝ)^(β * (D * n)) = ((2 : ℝ)^(β * D))^n := by
    rw [mul_assoc β D n |>.symm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hcast, mul_assoc, ← mul_pow] at hmul
  exact (not_le_of_gt (hN' n hn)) hmul

end Agafonov.Algthermo.Energy
