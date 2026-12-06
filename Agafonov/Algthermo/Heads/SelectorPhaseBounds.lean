module
public import Agafonov.Algthermo.Heads.SelectorPhaseContacts
public import Agafonov.Algthermo.Heads.SelectorClockScales
@[expose] public section

/-!
# Vanishing physical costs in the selector lag phases

The source width and stride in *Selection-based multi-head
Kamae–Weiss* (§3.9.3) are polynomial in the phase index. Dividing
the width by the square root of the lag leaves a vanishing
coefficient even after charging the longest physical blocks.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

/-- The band fraction times the logarithmic physical-gap cost
vanishes along the chosen selector phase scales. -/
theorem selectorPhaseBand_coefficient (q D j : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    2*((q : ℝ)*(4*selectorPhaseReadWidth D j : ℕ)*
      (B/Real.sqrt (((2*selectorPhaseLag j : ℕ) : ℝ)+1))) ≤
        16*(q : ℝ)*(D : ℝ)*B/((j : ℝ)+1)^2 := by
  let x : ℝ := (j : ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hW : ((4*selectorPhaseReadWidth D j : ℕ) : ℝ) = 8*(D : ℝ)*x^5 := by
    unfold selectorPhaseReadWidth selectorPhaseBudget x
    push_cast
    ring
  have hlag : (((2*selectorPhaseLag j : ℕ) : ℝ)+1) = 2*x^14+1 := by
    unfold selectorPhaseLag x
    push_cast
    rfl
  have hden : x^7 ≤ Real.sqrt (((2*selectorPhaseLag j : ℕ) : ℝ)+1) := by
    rw [hlag]
    have hsq : (x^7)^2 ≤ 2*x^14+1 := by
      rw [← pow_mul]
      norm_num
      linarith only [show 0 ≤ x^14 by positivity]
    have H := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (pow_nonneg hx.le _)] at H
  rw [hW]
  calc
    _ ≤ 2*((q : ℝ)*(8*(D : ℝ)*x^5)*(B/x^7)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (by positivity) hden) (by positivity)
    _ = _ := by field_simp; ring

/-- The simultaneous grid union is summable with an index cutoff
of two times the phase start and the polynomial physical delay
envelope. -/
theorem selectorPhase_union_summable (D : ℕ) :
    (∑' j, ((2^(j+1)+1 : ℕ) : ℝ≥0∞)^2*
      ((selectorPhaseDelayBound D j+1 : ℕ) : ℝ≥0∞)*(selectorPhaseStride j : ℝ≥0∞)*
        ENNReal.ofReal ((2 : ℝ)^(-(8*((j : ℝ)+1))))) ≠ ∞ := by
  let F (j : ℕ) : ℝ :=
    ((2 : ℝ)^(j+1)+1)^2*((selectorPhaseDelayBound D j : ℝ)+1)*(selectorPhaseStride j : ℝ)*
      (2 : ℝ)^(-(8*((j : ℝ)+1)))
  have hsum : Summable F := by
    let K : ℝ := 9*(2*(D : ℝ)+1)*3*64
    have H := (summable_pow_mul_geometric_of_norm_lt_one 29
        (by norm_num : ‖(1/64 : ℝ)‖ < 1)).mul_left K
    have H' := (summable_nat_add_iff (f := fun n : ℕ =>
      K*((n : ℝ)^29*(1/64 : ℝ)^n)) 1).2 H
    apply Summable.of_nonneg_of_le (fun j => by unfold F; positivity) ?_
      H'
    intro j
    let x : ℝ := (j : ℝ)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd : (selectorPhaseStride j : ℝ) ≤ 3*x^14 := by
      unfold selectorPhaseStride selectorPhaseLag x
      push_cast
      nlinarith only [one_le_pow₀ hx (n := 14)]
    have hM : (selectorPhaseDelayBound D j : ℝ)+1 ≤ (2*(D : ℝ)+1)*x^15 := by
      unfold selectorPhaseDelayBound selectorPhaseLag x
      push_cast
      have H : 1 ≤ x^15 := one_le_pow₀ hx
      change 2*x^14*((D : ℝ)*x)+1 ≤ (2*(D : ℝ)+1)*x^15
      nlinarith only [H]
    have h₂ : (2 : ℝ)^(j+1)+1 ≤ 3*(2 : ℝ)^j := by
      rw [pow_succ]
      nlinarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    have hconst : (2 : ℝ)^(-(8*((j : ℝ)+1))) = (1/256 : ℝ)^(j+1) := by
      rw [show (j : ℝ)+1 = ((j+1 : ℕ) : ℝ) by push_cast; rfl,
        ← neg_mul,Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_natCast]
      norm_num
    have hq : ((2 : ℝ)^j)^2*(1/256 : ℝ)^(j+1) = (1/64 : ℝ)^j*(1/256) := by
      rw [← pow_mul (2 : ℝ) j 2,Nat.mul_comm j 2,pow_mul (2 : ℝ) 2 j,
        pow_succ (1/256 : ℝ),← mul_assoc,← mul_pow]
      norm_num
    rw [Nat.cast_add,Nat.cast_one]
    change F j ≤ K*(x^29*(1/64 : ℝ)^(j+1))
    unfold F
    rw [hconst]
    calc
      _ ≤ (3*(2 : ℝ)^j)^2*((2*(D : ℝ)+1)*x^15)*(3*x^14)*(1/256 : ℝ)^(j+1) := by gcongr
      _ = (9*(2*(D : ℝ)+1)*3*x^29)*(((2 : ℝ)^j)^2*(1/256 : ℝ)^(j+1)) := by ring
      _ ≤ K*(x^29*(1/64 : ℝ)^(j+1)) := by
        rw [hq,pow_succ (1/64 : ℝ)]
        unfold K
        have H : 0 ≤ (2*(D : ℝ)+1)*x^29*(1/64 : ℝ)^j := by positivity
        nlinarith only [H]
  have hF (j : ℕ) : ENNReal.ofReal (F j) =
      ((2^(j+1)+1 : ℕ) : ℝ≥0∞)^2*((selectorPhaseDelayBound D j+1 : ℕ) : ℝ≥0∞)*
        (selectorPhaseStride j : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-(8*((j : ℝ)+1)))) := by
    let K : ℕ := (2^(j+1)+1)^2*(selectorPhaseDelayBound D j+1)*selectorPhaseStride j
    have hK : F j = (K : ℝ)*(2 : ℝ)^(-(8*((j : ℝ)+1))) := by
      unfold F K
      push_cast
      rfl
    rw [hK,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    simp only [K,Nat.cast_mul,Nat.cast_pow]
  simpa only [hF] using hsum.tsum_ofReal_ne_top

end
end Agafonov.Algthermo.Heads
