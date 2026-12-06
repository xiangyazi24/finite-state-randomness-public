module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# Exponential moment of pairing displacement

The regenerative lag of the adaptive three-head separation (§7.1)
has increment zero with mass one half and increment `±j` with
mass `2^(-(j+2))` for positive `j`. Its centered exponential
moment has a quadratic bound near zero.
-/

namespace Agafonov.Algthermo.Heads

/-- Moment of the symmetric geometric displacement in one excursion. -/
noncomputable def pairingDisplacementMoment (t : ℝ) : ℝ :=
  1/2+1/4*((∑' j : ℕ, (Real.exp t/2)^(j+1)) +
    (∑' j : ℕ, (Real.exp (-t)/2)^(j+1)))

private theorem exp_linear_quadratic (t : ℝ) (ht : |t| ≤ 1) :
    Real.exp t ≤ 1+t+t^2 := by
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  linarith

private theorem geom_positive_tail (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x < 1) :
    (∑' n : ℕ, x^(n+1)) = x/(1-x) := by
  simp_rw [pow_succ',tsum_mul_left,tsum_geometric_of_lt_one h₀ h₁,div_eq_mul_inv]

/-- Uniform quadratic upper bound for the one-excursion log moment. -/
theorem pairingDisplacementMoment_le (t : ℝ) (ht : |t| ≤ 1/4) :
    pairingDisplacementMoment t ≤ Real.exp (4*t^2) := by
  have h₁ : |t| ≤ 1 := ht.trans (by norm_num)
  have h₂ : |-t| ≤ 1 := by simpa only [abs_neg] using h₁
  have htpos := (abs_le.mp ht).2
  have htneg := (abs_le.mp ht).1
  have ht₂ : t^2 ≤ 1/16 := by
    have ha₀ : 0 ≤ 1/4-t := sub_nonneg.mpr htpos
    have hb₀ : 0 ≤ 1/4+t := by linarith only [htneg]
    nlinarith only [mul_nonneg ha₀ hb₀]
  let a := Real.exp t/2
  let b := Real.exp (-t)/2
  let d := a+b-1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ha : a < 1 := by dsimp [a]; linarith only [exp_linear_quadratic t h₁,htpos,ht₂]
  have hb : b < 1 := by
    dsimp [b]
    nlinarith only [exp_linear_quadratic (-t) h₂,htneg,ht₂]
  have hd : d ≤ t^2 := by
    dsimp [d,a,b]
    nlinarith only [exp_linear_quadratic t h₁,exp_linear_quadratic (-t) h₂]
  have hab : a*b = 1/4 := by
    dsimp [a,b]
    rw [div_mul_div_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    norm_num
  have hden : 3/4 ≤ 1-4*d := by linarith only [hd,ht₂]
  have he : pairingDisplacementMoment t = 1+3*d/(1-4*d) := by
    unfold pairingDisplacementMoment
    change 1/2+1/4*((∑' j : ℕ,a^(j+1))+(∑' j : ℕ,b^(j+1))) = _
    rw [geom_positive_tail a ha_pos.le ha,geom_positive_tail b hb_pos.le hb]
    have hproduct : (1-a)*(1-b) = 1/4-d := by dsimp [d]; nlinarith only [hab]
    have hnum : a*(1-b)+b*(1-a) = 1/2+d := by dsimp [d]; nlinarith only [hab]
    rw [div_add_div a b (sub_ne_zero.mpr ha.ne') (sub_ne_zero.mpr hb.ne'),hproduct,
      mul_comm (1-a) b,hnum]
    field_simp (disch := linarith only [hden])
    ring
  rw [he]
  calc
    _ ≤ 1+4*t^2 := by
      apply add_le_add_right
      apply (div_le_iff₀ (by linarith only [hden])).2
      nlinarith only [hd,mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*t^2 by positivity)]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (4*t^2)]

end Agafonov.Algthermo.Heads
