import Agafonov.Algthermo.HardWallDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Localized return density and its pressure value

For an interior return density the inverse temperature is finite and
strictly supercritical. Substituting its reward weight into the pressure
gives exactly the stated microcanonical entropy. The endpoint values
use the totalized real logarithm in the given formula.
-/

namespace Agafonov.Algthermo

noncomputable section

theorem wallEntropy_zero : wallEntropy 0 = 1 := by
  norm_num [wallEntropy, logBits]

theorem wallEntropy_half : wallEntropy (1 / 2) = 0 := by
  have hlog : logBits (1 / 2) = -1 := by
    unfold logBits
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub, neg_div, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  unfold wallEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]
  ring

/-- The reward at the specified inverse temperature is the positive
ratio corresponding to the given return density. -/
theorem wallInverseReward (ε r : ℝ) (hε : 0 < ε)
    (hr : r ∈ Set.Ioo 0 (1 / 2)) :
    (2 : ℝ) ^ ((logBits (2 * (1 - r) / (1 - 2 * r)) / ε) * ε) =
      2 * (1 - r) / (1 - 2 * r) := by
  have hr' : 0 < 1 - 2 * r := by
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hr.2
    exact sub_pos.mpr (by simpa only [mul_comm r 2] using h)
  have ha : 0 < 1 - r := sub_pos.mpr (hr.2.trans (by norm_num))
  have hu : 0 < 2 * (1 - r) / (1 - 2 * r) :=
    div_pos (mul_pos (by norm_num) ha) hr'
  rw [div_mul_cancel₀ _ hε.ne']
  unfold logBits
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.log 2 *
    (Real.log (2 * (1 - r) / (1 - 2 * r)) / Real.log 2) =
      Real.log (2 * (1 - r) / (1 - 2 * r)) by
        rw [mul_comm (Real.log 2), div_mul_cancel₀ _ hlog]]
  exact Real.exp_log hu

/-- The inverse temperature for a strictly interior density lies above
the critical temperature. -/
theorem wallInverse_supercritical (ε r : ℝ) (hε : 0 < ε)
    (hr : r ∈ Set.Ioo 0 (1 / 2)) :
    1 / ε < logBits (2 * (1 - r) / (1 - 2 * r)) / ε := by
  have hr' : 0 < 1 - 2 * r := by
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hr.2
    exact sub_pos.mpr (by simpa only [mul_comm r 2] using h)
  have hu : (2 : ℝ) < 2 * (1 - r) / (1 - 2 * r) := by
    apply (lt_div_iff₀ hr').2
    calc
      2 * (1 - 2 * r) < 2 * (1 - 2 * r) + 2 * r :=
        lt_add_of_pos_right _ (mul_pos (by norm_num) hr.1)
      _ = _ := by ring
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hu
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  apply div_lt_div_of_pos_right _ hε
  unfold logBits
  exact (lt_div_iff₀ hlog).2 (by simpa only [one_mul] using hl)

/-- At an interior return density the explicit inverse temperature
evaluates the pressure minus the return reward to the frozen entropy. -/
theorem wallEntropy_localized_value (ε r : ℝ) (hε : 0 < ε)
    (hr : r ∈ Set.Ioo 0 (1 / 2)) :
    let β := logBits (2 * (1 - r) / (1 - 2 * r)) / ε
    pinningFreePressure ε β - β * ε * r = wallEntropy r := by
  let u : ℝ := 2 * (1 - r) / (1 - 2 * r)
  let β : ℝ := logBits u / ε
  change pinningFreePressure ε β - β * ε * r = wallEntropy r
  have hb : 1 / ε < β := wallInverse_supercritical ε r hε hr
  have hden : 0 < 1 - 2 * r := by
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hr.2
    rw [mul_comm] at h
    exact sub_pos.mpr h
  have ha : 0 < 1 - r := sub_pos.mpr (hr.2.trans (by norm_num))
  have hu : (2 : ℝ) ^ (β * ε) = u := wallInverseReward ε r hε hr
  have hβ : β * ε = logBits u := div_mul_cancel₀ _ hε.ne'
  have hm : u - 1 = 1 / (1 - 2 * r) := by
    dsimp [u]
    apply (eq_div_iff hden.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hden.ne', one_mul]
    ring
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have huLog : logBits u = 1 + logBits (1 - r) - logBits (1 - 2 * r) := by
    dsimp [u]
    unfold logBits
    rw [Real.log_div (mul_ne_zero (by norm_num) ha.ne') hden.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne']
    rw [sub_div, add_div, div_self hlog]
  have hmLog : logBits (u - 1) = -logBits (1 - 2 * r) := by
    rw [hm]
    unfold logBits
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hden.ne',
      Real.log_one, zero_sub, neg_div]
  rw [pinningFreePressure, if_neg hb.not_ge, hu, hβ, huLog, hmLog]
  unfold wallEntropy
  ring

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.wallEntropy_zero
#print axioms Agafonov.Algthermo.wallEntropy_half
#print axioms Agafonov.Algthermo.wallInverseReward
#print axioms Agafonov.Algthermo.wallInverse_supercritical
#print axioms Agafonov.Algthermo.wallEntropy_localized_value
