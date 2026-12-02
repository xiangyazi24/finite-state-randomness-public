import Agafonov.Wall1949.WallGreedyOrbit
import Agafonov.Wall1949.WallGreedyExtremal
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real value of Wall's greedy cycle

The periodic binary stream defining Wall's alpha_n is rational, with
denominator 2^(2^n)-1. Its rescaling theta_n tends to one. The proof
uses the periodic positional series, the strict orbit boxes, and the
initial all-ones state. D. D. Wall, *Normal numbers* (1949), Part
Three, Section 4, s04:68-76, and Section 5, s05:84-90.
-/

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- The integer represented by one full period of the greedy binary
word, read from its most significant digit to its least significant
digit. Wall (1949), Part Three, Section 4, s04:68-76. -/
private def wallCycleNumerator (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ n),
    ((wallCycleBit n hn i).val * 2 ^ (2 ^ n - (i + 1)))

/-- Multiplying the first 2^n terms of the positional series by
2^(2^n) gives the integer represented by that block of digits.
Wall (1949), Part Three, Section 4, s04:68-76. -/
private theorem wallCycle_prefix_scaled (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 ^ n) *
      (∑ i ∈ Finset.range (2 ^ n),
        Real.ofDigitsTerm (wallCycleBit n hn) i) =
      (wallCycleNumerator n hn : ℝ) := by
  rw [Finset.mul_sum]
  unfold wallCycleNumerator
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hie : i + 1 ≤ 2 ^ n :=
    Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hpow :
      (2 : ℝ) ^ (2 ^ n - (i + 1)) =
        (2 : ℝ) ^ (2 ^ n) * ((2 : ℝ) ^ (i + 1))⁻¹ :=
    pow_sub₀ (2 : ℝ) (by norm_num : (2 : ℝ) ≠ 0) hie
  change
    (2 : ℝ) ^ (2 ^ n) *
        (((wallCycleBit n hn i).val : ℝ) *
          ((2 : ℝ) ^ (i + 1))⁻¹) =
      (((wallCycleBit n hn i).val *
        2 ^ (2 ^ n - (i + 1)) : ℕ) : ℝ)
  push_cast
  rw [hpow]
  ring

/-- Splitting the positional series after one period and using
periodicity identifies its tail with the original series.
Wall (1949), Part Three, Section 4, s04:68-76. -/
private theorem wallCycleReal_periodic_decomposition
    (n : ℕ) (hn : 1 ≤ n) :
    wallCycleReal n hn =
      (∑ i ∈ Finset.range (2 ^ n),
        Real.ofDigitsTerm (wallCycleBit n hn) i) +
        ((2 : ℝ) ^ (2 ^ n))⁻¹ * wallCycleReal n hn := by
  have hdecomp :=
    Real.ofDigits_eq_sum_add_ofDigits
      (b := 2) (wallCycleBit n hn) (2 ^ n)
  have hshift :
      (fun i : ℕ => wallCycleBit n hn (i + 2 ^ n)) =
        wallCycleBit n hn := by
    funext i
    exact wallCycleBit_periodic n hn i
  rw [hshift] at hdecomp
  change wallCycleReal n hn =
    (∑ i ∈ Finset.range (2 ^ n),
      Real.ofDigitsTerm (wallCycleBit n hn) i) +
      ((2 : ℝ) ^ (2 ^ n))⁻¹ * wallCycleReal n hn
  exact hdecomp

/-- The periodic-series equation after clearing the denominator of
the finite prefix. Wall (1949), Part Three, Section 4, s04:68-76. -/
private theorem wallCycleReal_scaled_identity
    (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 ^ n) * wallCycleReal n hn =
      (wallCycleNumerator n hn : ℝ) + wallCycleReal n hn := by
  have hdecomp := wallCycleReal_periodic_decomposition n hn
  calc
    (2 : ℝ) ^ (2 ^ n) * wallCycleReal n hn =
        (2 : ℝ) ^ (2 ^ n) *
          ((∑ i ∈ Finset.range (2 ^ n),
            Real.ofDigitsTerm (wallCycleBit n hn) i) +
            ((2 : ℝ) ^ (2 ^ n))⁻¹ * wallCycleReal n hn) :=
      congrArg (fun x : ℝ => (2 : ℝ) ^ (2 ^ n) * x) hdecomp
    _ = (wallCycleNumerator n hn : ℝ) + wallCycleReal n hn := by
      rw [mul_add, wallCycle_prefix_scaled]
      rw [← mul_assoc,
        mul_inv_cancel₀
          (pow_ne_zero (2 ^ n) (by norm_num : (2 : ℝ) ≠ 0)), one_mul]

private theorem wallCycle_rational_denominator_pos (n : ℕ) :
    0 < 2 ^ (2 ^ n) - 1 := by
  have hexp : 0 < 2 ^ n :=
    pow_pos (by norm_num : 0 < (2 : ℕ)) _
  have hsplit : 2 ^ n = (2 ^ n - 1) + 1 := by omega
  have hpow : 0 < 2 ^ (2 ^ n - 1) :=
    pow_pos (by norm_num : 0 < (2 : ℕ)) _
  have hlarge : 1 < 2 ^ (2 ^ n) := by
    rw [hsplit, pow_succ]
    omega
  omega

/-- The real represented by Wall's periodic binary word is the
rational number whose denominator is one less than the radix raised
to the period length. The numerator is the integer represented by
the period. Wall (1949), Part Three, Section 4, s04:68-76. -/
theorem wallCycleReal_rational (n : ℕ) (hn : 1 ≤ n) :
    ∃ p d : ℕ, d = 2 ^ (2 ^ n) - 1 ∧
      wallCycleReal n hn = (p : ℝ) / d := by
  let p : ℕ := wallCycleNumerator n hn
  let d : ℕ := 2 ^ (2 ^ n) - 1
  have hdpos : 0 < d := by
    dsimp [d]
    exact wallCycle_rational_denominator_pos n
  have hDreal : (d : ℝ) = (2 : ℝ) ^ (2 ^ n) - 1 := by
    dsimp [d]
    have hpos : 0 < 2 ^ (2 ^ n) :=
      pow_pos (by norm_num : 0 < (2 : ℕ)) _
    have hle : 1 ≤ 2 ^ (2 ^ n) := by omega
    rw [Nat.cast_sub hle, Nat.cast_pow]
    norm_num
  have hdenPos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hdpos
  have hden : (d : ℝ) ≠ 0 := ne_of_gt hdenPos
  have hscaled := wallCycleReal_scaled_identity n hn
  have hprod : (d : ℝ) * wallCycleReal n hn = (p : ℝ) := by
    rw [hDreal]
    dsimp [p]
    nlinarith [hscaled]
  refine ⟨p, d, rfl, ?_⟩
  apply (eq_div_iff hden).2
  calc
    wallCycleReal n hn * (d : ℝ) =
        (d : ℝ) * wallCycleReal n hn := mul_comm _ _
    _ = (p : ℝ) := hprod

private theorem wallCycle_nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      have hpos : 0 < 2 ^ n :=
        pow_pos (by norm_num : 0 < (2 : ℕ)) _
      calc
        n + 1 ≤ 2 ^ n := by omega
        _ < 2 ^ (n + 1) := by
          rw [pow_succ]
          omega

/-- At time n the greedy state is the all-ones n-bit word.
Wall (1949), Part Three, Section 4, s04:68-76. -/
private theorem wallCycle_state_at_order
    (n : ℕ) (hn : 1 ≤ n) :
    (wallOrbitState n hn n).val = 2 ^ n - 1 := by
  change (wallGreedy n (n % 2 ^ n)).val = 2 ^ n - 1
  rw [Nat.mod_eq_of_lt (wallCycle_nat_lt_two_pow n)]
  exact wallGreedy_initial_values n n le_rfl n le_rfl

private theorem wallCycleReal_lt_one
    (n : ℕ) (hn : 1 ≤ n) :
    wallCycleReal n hn < 1 := by
  have hle : wallCycleReal n hn ≤ 1 := by
    change Real.ofDigits (wallCycleBit n hn) ≤ 1
    exact Real.ofDigits_le_one _
  have hne : wallCycleReal n hn ≠ 1 := by
    intro h
    apply wallCycle_not_dyadic n hn (1 : ℤ) 0
    rw [h]
    norm_num
  exact lt_of_le_of_ne hle hne

/-- The rescaled real theta_n = 2^n alpha_n lies strictly between
1-2^(-n) and 1. The strict inequalities follow from the strict
dyadic boxes at positions 0 and n. Wall (1949), Part Three,
Section 5, s05:84-90. -/
noncomputable def wallTheta (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  (2 : ℝ) ^ n * wallCycleReal n hn

/-- The actual endpoint behavior is strict: theta_n is greater than
1-2^(-n) and less than 1. Wall (1949), Part Three, Section 5,
s05:84-90. -/
theorem wallTheta_strict_bounds (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) - 1 / (2 : ℝ) ^ n < wallTheta n hn ∧
      wallTheta n hn < 1 := by
  have halpha_nonneg : 0 ≤ wallCycleReal n hn := by
    change 0 ≤ Real.ofDigits (wallCycleBit n hn)
    exact Real.ofDigits_nonneg _
  have halpha_lt_one := wallCycleReal_lt_one n hn
  have hfract0 :
      Int.fract (wallCycleReal n hn) = wallCycleReal n hn :=
    Int.fract_eq_self.mpr ⟨halpha_nonneg, halpha_lt_one⟩
  have hstate0 : (wallOrbitState n hn 0).val = 0 := by
    change (wallGreedy n (0 % 2 ^ n)).val = 0
    rw [Nat.zero_mod]
    rfl
  have hsmall : wallCycleReal n hn < 1 / (2 : ℝ) ^ n := by
    have h := (wallCycle_strict_box n hn 0).2
    simpa [hstate0, hfract0] using h
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ n :=
    pow_pos (by norm_num : (0 : ℝ) < 2) _
  have htheta_lt :
      wallCycleReal n hn * (2 : ℝ) ^ n < 1 :=
    (lt_div_iff₀ hDpos).mp hsmall
  have hfracttheta :
      Int.fract (wallCycleReal n hn * (2 : ℝ) ^ n) =
        wallCycleReal n hn * (2 : ℝ) ^ n :=
    Int.fract_eq_self.mpr
      ⟨mul_nonneg halpha_nonneg (le_of_lt hDpos), htheta_lt⟩
  have hstateN := wallCycle_state_at_order n hn
  have hcastSub :
      ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    have hpos : 0 < 2 ^ n :=
      pow_pos (by norm_num : 0 < (2 : ℕ)) _
    have hle : 1 ≤ 2 ^ n := by omega
    rw [Nat.cast_sub hle, Nat.cast_pow]
    norm_num
  have hratio :
      ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n =
        1 - 1 / (2 : ℝ) ^ n := by
    rw [hcastSub]
    field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
  have hupperRatio :
      (((2 ^ n - 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n = 1 := by
    rw [hcastSub]
    field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hlowBox :
      ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n <
        wallCycleReal n hn * (2 : ℝ) ^ n := by
    have h := (wallCycle_strict_box n hn n).1
    rw [hstateN, hfracttheta] at h
    exact h
  have hhighBox :
      wallCycleReal n hn * (2 : ℝ) ^ n <
        (((2 ^ n - 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n := by
    have h := (wallCycle_strict_box n hn n).2
    rw [hstateN, hfracttheta] at h
    exact h
  constructor
  · calc
      (1 : ℝ) - 1 / (2 : ℝ) ^ n =
          ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := hratio.symm
      _ < wallCycleReal n hn * (2 : ℝ) ^ n := hlowBox
      _ = wallTheta n hn := by
        dsimp [wallTheta]
        exact mul_comm _ _
  · calc
      wallTheta n hn =
          wallCycleReal n hn * (2 : ℝ) ^ n := by
        dsimp [wallTheta]
        exact mul_comm _ _
      _ < (((2 ^ n - 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n :=
        hhighBox
      _ = 1 := hupperRatio

/-- The requested weak form of the bounds follows from the strict
bounds. Wall (1949), Part Three, Section 5, s05:84-90. -/
theorem wallTheta_bounds (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) - 1 / (2 : ℝ) ^ n ≤ wallTheta n hn ∧
      wallTheta n hn ≤ 1 := by
  obtain ⟨hlower, hupper⟩ := wallTheta_strict_bounds n hn
  exact ⟨le_of_lt hlower, le_of_lt hupper⟩

/-- The normalized values theta_(n+1) converge to one. The lower
bound is squeezed by a geometric sequence with ratio one half.
Wall (1949), Part Three, Section 5, s05:84-90. -/
theorem wallTheta_tendsto_one :
    Tendsto (fun n : ℕ => wallTheta (n + 1) (by omega))
      atTop (𝓝 (1 : ℝ)) := by
  have hgeom :
      Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hlower :
      Tendsto (fun n : ℕ => (1 : ℝ) - (2 : ℝ)⁻¹ ^ n)
        atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hgeom
  have hlower_bound :
      ∀ n : ℕ,
        1 - (2 : ℝ)⁻¹ ^ n ≤ wallTheta (n + 1) (by omega) := by
    intro n
    have hb := (wallTheta_strict_bounds (n + 1) (by omega)).1
    have heq :
        (2 : ℝ)⁻¹ ^ (n + 1) = 1 / (2 : ℝ) ^ (n + 1) := by
      rw [inv_pow, one_div]
    rw [← heq] at hb
    have hpow :
        (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n := by
      rw [pow_succ]
      calc
        (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ≤
            (2 : ℝ)⁻¹ ^ n * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ n := by ring
    linarith
  have hupper_bound :
      ∀ n : ℕ, wallTheta (n + 1) (by omega) ≤ 1 := by
    intro n
    exact le_of_lt (wallTheta_strict_bounds (n + 1) (by omega)).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    hlower tendsto_const_nhds hlower_bound hupper_bound

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallCycleReal_rational
#print axioms Agafonov.Wall1949.wallTheta_strict_bounds
#print axioms Agafonov.Wall1949.wallTheta_bounds
#print axioms Agafonov.Wall1949.wallTheta_tendsto_one
