import Agafonov.Wall1949.WallOVMetricStatements
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oscillatory integrals for Wall's metric theorem

For distinct positive powers, the phase derivative is dominated by its
highest power throughout the interval. Integration by parts with its
reciprocal gives the correlation estimate used in Wall (1949), Section 2,
item A1.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators Interval

namespace Agafonov.Wall1949

private def metricFirst (n m : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * t ^ (n - 1) - (m : ℝ) * t ^ (m - 1)

private def metricSecond (n m : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ ((n - 1) - 1) -
    (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ ((m - 1) - 1)

private def metricPhaseConstant : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I

private def metricPhaseDerivative (h : ℤ) (n m : ℕ) (t : ℝ) : ℂ :=
  metricPhaseConstant * (((h : ℝ) * metricFirst n m t : ℝ) : ℂ)

private def metricPhaseSecond (h : ℤ) (n m : ℕ) (t : ℝ) : ℂ :=
  metricPhaseConstant * (((h : ℝ) * metricSecond n m t : ℝ) : ℂ)

/-- The exponential character with phase h times the difference of two powers. -/
def metricOsc (h : ℤ) (n m : ℕ) (t : ℝ) : ℂ :=
  Complex.exp
    (metricPhaseConstant * (((h : ℝ) * (t ^ n - t ^ m) : ℝ) : ℂ))

private def metricAmplitude (h : ℤ) (n m : ℕ) (t : ℝ) : ℂ :=
  (metricPhaseDerivative h n m t)⁻¹

private def metricAmplitudeDeriv (h : ℤ) (n m : ℕ) (t : ℝ) : ℂ :=
  -metricPhaseSecond h n m t / (metricPhaseDerivative h n m t) ^ 2

private theorem metricFirst_lower {n m : ℕ} (_hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    (9 / 10 : ℝ) * n * t ^ (n - 1) ≤ metricFirst n m t := by
  have hcoef : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.le_of_lt hmn)
  have hexp : m - 1 ≤ n - 2 := by omega
  have htpos : 0 < t := by linarith
  have hpow : t ^ (m - 1) ≤ t ^ (n - 2) :=
    pow_le_pow_right₀ (by linarith : 1 ≤ t) hexp
  have htpow : t ^ (n - 2) ≤ t ^ (n - 1) / 10 := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).2
    nlinarith [pow_nonneg htpos.le (n - 2)]
  have hterm :
      (m : ℝ) * t ^ (m - 1) ≤ (n : ℝ) * t ^ (n - 1) / 10 := by
    calc
      (m : ℝ) * t ^ (m - 1) ≤ (n : ℝ) * t ^ (n - 2) :=
        mul_le_mul hcoef hpow (pow_nonneg htpos.le _) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (t ^ (n - 1) / 10) :=
        mul_le_mul_of_nonneg_left htpow (Nat.cast_nonneg n)
      _ = (n : ℝ) * t ^ (n - 1) / 10 := by ring
  dsimp [metricFirst]
  linarith

private theorem metricFirst_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    0 < metricFirst n m t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < (9 / 10 : ℝ) * n * t ^ (n - 1) :=
    mul_pos (mul_pos (by norm_num) hn) (pow_pos (by linarith) _)
  exact lt_of_lt_of_le hp (metricFirst_lower hm hmn ht)

private theorem metricSecond_bounds {n m : ℕ} (_hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    0 ≤ metricSecond n m t ∧
      metricSecond n m t ≤ (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) := by
  have htpos : 0 < t := by linarith
  have hcoef :
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have h₁ : (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_of_lt hmn)
    have h₂ : ((m - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le_sub_right (Nat.le_of_lt hmn) 1)
    exact mul_le_mul h₁ h₂ (Nat.cast_nonneg (m - 1)) (Nat.cast_nonneg n)
  have hexp : (m - 1) - 1 ≤ (n - 1) - 1 := by omega
  have hpow :
      t ^ ((m - 1) - 1) ≤ t ^ ((n - 1) - 1) :=
    pow_le_pow_right₀ (by linarith : 1 ≤ t) hexp
  have hterm :
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ ((m - 1) - 1) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ ((n - 1) - 1) :=
    mul_le_mul hcoef hpow (pow_nonneg htpos.le _)
      (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (n - 1)))
  have hcoef' :
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn' : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.sub_le n 1)
    nlinarith
  constructor
  · dsimp [metricSecond]
    exact sub_nonneg.mpr hterm
  · dsimp [metricSecond]
    have hnonneg :
        0 ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) *
          t ^ ((m - 1) - 1) := by positivity
    calc
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ ((n - 1) - 1) -
          (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ ((m - 1) - 1) ≤
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ ((n - 1) - 1) := by
            linarith
      _ ≤ (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) :=
        mul_le_mul_of_nonneg_right hcoef' (pow_nonneg htpos.le _)

private theorem metricFirst_hasDerivAt (n m : ℕ) (t : ℝ) :
    HasDerivAt (metricFirst n m)
      (metricSecond n m t) t := by
  have hn :
      HasDerivAt (fun y : ℝ => (n : ℝ) * y ^ (n - 1))
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ ((n - 1) - 1)) t := by
    simpa [mul_assoc] using
      (hasDerivAt_pow (n - 1) t).const_mul (n : ℝ)
  have hm :
      HasDerivAt (fun y : ℝ => (m : ℝ) * y ^ (m - 1))
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ ((m - 1) - 1)) t := by
    simpa [mul_assoc] using
      (hasDerivAt_pow (m - 1) t).const_mul (m : ℝ)
  change HasDerivAt
    ((fun y : ℝ => (n : ℝ) * y ^ (n - 1)) -
      (fun y : ℝ => (m : ℝ) * y ^ (m - 1)))
    ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * t ^ ((n - 1) - 1) -
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ ((m - 1) - 1)) t
  exact hn.sub hm

private theorem metricPhaseConstant_ne_zero :
    metricPhaseConstant ≠ 0 := by
  unfold metricPhaseConstant
  apply mul_ne_zero
  · apply mul_ne_zero
    · norm_num
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · exact Complex.I_ne_zero

private theorem metricPhaseConstant_norm :
    ‖metricPhaseConstant‖ = 2 * Real.pi := by
  unfold metricPhaseConstant
  simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

private theorem metricPhaseDerivative_ne_zero
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    metricPhaseDerivative h n m t ≠ 0 := by
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hd : metricFirst n m t ≠ 0 :=
    (metricFirst_pos hm hmn ht).ne'
  unfold metricPhaseDerivative
  apply mul_ne_zero metricPhaseConstant_ne_zero
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hhR hd)

private theorem metricPhaseDerivative_norm
    (h : ℤ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    ‖metricPhaseDerivative h n m t‖ =
      (2 * Real.pi) * |(h : ℝ)| * metricFirst n m t := by
  have hd : 0 ≤ metricFirst n m t :=
    (metricFirst_pos hm hmn ht).le
  unfold metricPhaseDerivative
  rw [norm_mul, metricPhaseConstant_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  ring

private theorem metricPhaseSecond_norm
    (h : ℤ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    ‖metricPhaseSecond h n m t‖ =
      (2 * Real.pi) * |(h : ℝ)| * metricSecond n m t := by
  have hd := (metricSecond_bounds hm hmn ht).1
  unfold metricPhaseSecond
  rw [norm_mul, metricPhaseConstant_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  ring

private theorem metricPhaseDerivative_hasDerivAt
    (h : ℤ) (n m : ℕ) (t : ℝ) :
    HasDerivAt (metricPhaseDerivative h n m)
      (metricPhaseSecond h n m t) t := by
  have hreal := (metricFirst_hasDerivAt n m t).const_mul (h : ℝ)
  have hreal' := hreal.ofReal_comp
  have hcomplex := hreal'.const_mul metricPhaseConstant
  change HasDerivAt
    (fun y : ℝ =>
      metricPhaseConstant * (((h : ℝ) * metricFirst n m y : ℝ) : ℂ))
    (metricPhaseConstant * (((h : ℝ) * metricSecond n m t : ℝ) : ℂ)) t
  exact hcomplex

private theorem metricOsc_hasDerivAt (h : ℤ) (n m : ℕ) (t : ℝ) :
    HasDerivAt (metricOsc h n m)
      (metricOsc h n m t * metricPhaseDerivative h n m t) t := by
  have hpoly :
      HasDerivAt
        ((fun x : ℝ => x ^ n) - (fun x : ℝ => x ^ m))
        (metricFirst n m t) t := by
    simpa [metricFirst] using
      (hasDerivAt_pow n t).sub (hasDerivAt_pow m t)
  have hscaled := (hpoly.const_mul (h : ℝ)).ofReal_comp
  have hinner := hscaled.const_mul metricPhaseConstant
  change HasDerivAt
    (fun x : ℝ =>
      Complex.exp
        (metricPhaseConstant * (((h : ℝ) * (x ^ n - x ^ m) : ℝ) : ℂ)))
    (Complex.exp
        (metricPhaseConstant * (((h : ℝ) * (t ^ n - t ^ m) : ℝ) : ℂ)) *
      (metricPhaseConstant * (((h : ℝ) * metricFirst n m t : ℝ) : ℂ))) t
  exact hinner.cexp

private theorem metricAmplitude_hasDerivAt
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (t : ℝ) (ht : 10 ≤ t) :
    HasDerivAt (metricAmplitude h n m)
      (metricAmplitudeDeriv h n m t) t := by
  change HasDerivAt
    (fun y : ℝ => (metricPhaseDerivative h n m y)⁻¹)
    (-metricPhaseSecond h n m t / (metricPhaseDerivative h n m t) ^ 2) t
  have hrecip :
      HasDerivAt (fun y : ℝ => (metricPhaseDerivative h n m y)⁻¹)
        (-(metricPhaseDerivative h n m t ^ 2)⁻¹ *
          metricPhaseSecond h n m t) t :=
    (hasDerivAt_inv
      (metricPhaseDerivative_ne_zero h hh hm hmn ht)).comp t
        (metricPhaseDerivative_hasDerivAt h n m t)
  convert hrecip using 1
  simp [div_eq_mul_inv]
  ring

theorem metricOsc_eq_char (h : ℤ) (n m : ℕ) (t : ℝ) :
    metricOsc h n m t =
      char ((h : ℝ) * (t ^ n - t ^ m)) 1 := by
  unfold metricOsc char metricPhaseConstant
  congr 1
  push_cast
  ring

private theorem metricOsc_norm (h : ℤ) (n m : ℕ) (t : ℝ) :
    ‖metricOsc h n m t‖ = 1 := by
  rw [metricOsc_eq_char]
  exact norm_char_eq_one _ _

private theorem metricOsc_continuous (h : ℤ) (n m : ℕ) :
    Continuous (metricOsc h n m) := by
  unfold metricOsc metricPhaseConstant
  fun_prop

private theorem metricPhaseDerivative_continuous (h : ℤ) (n m : ℕ) :
    Continuous (metricPhaseDerivative h n m) := by
  unfold metricPhaseDerivative metricPhaseConstant metricFirst
  fun_prop

private theorem metricPhaseSecond_continuous (h : ℤ) (n m : ℕ) :
    Continuous (metricPhaseSecond h n m) := by
  unfold metricPhaseSecond metricPhaseConstant metricSecond
  fun_prop

private theorem metricAmplitude_continuousOn
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ContinuousOn (metricAmplitude h n m) (uIcc (10 : ℝ) 11) := by
  apply (metricPhaseDerivative_continuous h n m).continuousOn.inv₀
  intro t ht
  have ht10 : 10 ≤ t := by
    rw [uIcc_of_le (by norm_num : (10 : ℝ) ≤ 11)] at ht
    exact ht.1
  exact metricPhaseDerivative_ne_zero h hh hm hmn ht10

private theorem metricAmplitudeDeriv_continuousOn
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ContinuousOn (metricAmplitudeDeriv h n m) (uIcc (10 : ℝ) 11) := by
  apply ContinuousOn.div
  · exact (metricPhaseSecond_continuous h n m).continuousOn.neg
  · exact ((metricPhaseDerivative_continuous h n m).continuousOn).pow 2
  · intro t ht
    have ht10 : 10 ≤ t := by
      rw [uIcc_of_le (by norm_num : (10 : ℝ) ≤ 11)] at ht
      exact ht.1
    exact pow_ne_zero 2 (metricPhaseDerivative_ne_zero h hh hm hmn ht10)

private theorem metricAmplitude_mul_phaseDerivative
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    metricAmplitude h n m t * metricPhaseDerivative h n m t = 1 := by
  unfold metricAmplitude
  exact inv_mul_cancel₀ (metricPhaseDerivative_ne_zero h hh hm hmn ht)

private theorem metricAmplitude_norm_le
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    ‖metricAmplitude h n m t‖ ≤
      1 / (5 * (10 : ℝ) ^ (n - 1)) := by
  have hhR : 1 ≤ |(h : ℝ)| := by
    rcases le_total h 0 with hneg | hpos
    · have hle : h ≤ -1 := by omega
      have hcast : (h : ℝ) ≤ -1 := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hge : 1 ≤ h := by omega
      have hcast : 1 ≤ (h : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonneg (by linarith)]
      linarith
  let phaseScale : ℝ := 2 * Real.pi * |(h : ℝ)|
  have hphaseScale : 6 ≤ phaseScale := by
    have hpi : 6 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    dsimp [phaseScale]
    nlinarith [Real.pi_gt_three, hhR]
  have hphaseScalePos : 0 < phaseScale := by linarith
  have hpow : (10 : ℝ) ^ (n - 1) ≤ t ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) ht (n - 1)
  have hfirst :
      (9 / 10 : ℝ) * n * (10 : ℝ) ^ (n - 1) ≤ metricFirst n m t := by
    calc
      (9 / 10 : ℝ) * n * (10 : ℝ) ^ (n - 1) ≤
          (9 / 10 : ℝ) * n * t ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ metricFirst n m t := metricFirst_lower hm hmn ht
  have hn : 2 ≤ n := by omega
  have hcoef : 5 ≤ phaseScale * ((9 / 10 : ℝ) * n) := by
    have hprod : 12 ≤ phaseScale * n := by
      calc
        (12 : ℝ) = 6 * 2 := by norm_num
        _ ≤ phaseScale * n :=
          mul_le_mul hphaseScale (by exact_mod_cast hn) (by norm_num) hphaseScalePos.le
    have hprod' :=
      mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 9 / 10)
    nlinarith
  have hden : 5 * (10 : ℝ) ^ (n - 1) ≤
      phaseScale * metricFirst n m t := by
    have hp : 0 ≤ (10 : ℝ) ^ (n - 1) := by positivity
    calc
      5 * (10 : ℝ) ^ (n - 1) ≤
          (phaseScale * ((9 / 10 : ℝ) * n)) *
            (10 : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hcoef hp
      _ = phaseScale *
          ((9 / 10 : ℝ) * n * (10 : ℝ) ^ (n - 1)) := by ring
      _ ≤ phaseScale * metricFirst n m t :=
        mul_le_mul_of_nonneg_left hfirst hphaseScalePos.le
  have hnorm :
      ‖metricAmplitude h n m t‖ =
        1 / (phaseScale * metricFirst n m t) := by
    unfold metricAmplitude
    rw [norm_inv, metricPhaseDerivative_norm h hm hmn ht]
    simp [phaseScale, one_div]
  rw [hnorm]
  apply (div_le_div_iff₀
    (mul_pos hphaseScalePos (metricFirst_pos hm hmn ht))
    (mul_pos (by norm_num : (0 : ℝ) < 5)
      (pow_pos (by norm_num : (0 : ℝ) < 10) _))).2
  simpa only [one_mul] using hden

private theorem metricAmplitudeDeriv_norm_le
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {t : ℝ} (ht : 10 ≤ t) :
    ‖metricAmplitudeDeriv h n m t‖ ≤
      1 / (10 : ℝ) ^ n := by
  have hhR : 1 ≤ |(h : ℝ)| := by
    rcases le_total h 0 with hneg | hpos
    · have hle : h ≤ -1 := by omega
      have hcast : (h : ℝ) ≤ -1 := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hge : 1 ≤ h := by omega
      have hcast : 1 ≤ (h : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonneg (by linarith)]
      linarith
  let phaseScale : ℝ := 2 * Real.pi * |(h : ℝ)|
  have hphaseScale : 6 ≤ phaseScale := by
    have hpi : 6 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    dsimp [phaseScale]
    nlinarith [Real.pi_gt_three, hhR]
  have hphaseScalePos : 0 < phaseScale := by linarith
  have hfirst := metricFirst_lower hm hmn ht
  have hsecond := metricSecond_bounds hm hmn ht
  have htpos : 0 < t := by linarith
  have hpow : (10 : ℝ) ^ n ≤ t ^ n :=
    pow_le_pow_left₀ (by norm_num) ht n
  have hpowid :
      t ^ ((n - 1) - 1) * t ^ n = (t ^ (n - 1)) ^ 2 := by
    have hexp : ((n - 1) - 1) + n = 2 * (n - 1) := by omega
    calc
      t ^ ((n - 1) - 1) * t ^ n =
          t ^ (((n - 1) - 1) + n) := by rw [pow_add]
      _ = t ^ (2 * (n - 1)) := by rw [hexp]
      _ = (t ^ (n - 1)) ^ 2 := by rw [mul_comm, pow_mul]
  have hfactor : 1 ≤ phaseScale * (81 / 100 : ℝ) := by
    dsimp [phaseScale]
    nlinarith [Real.pi_gt_three, hhR]
  have hscalePow :
      (10 : ℝ) ^ n ≤ phaseScale * (81 / 100 : ℝ) * t ^ n := by
    calc
      (10 : ℝ) ^ n ≤ t ^ n := hpow
      _ ≤ phaseScale * (81 / 100 : ℝ) * t ^ n := by
        have h := mul_le_mul_of_nonneg_right hfactor (pow_nonneg htpos.le n)
        simpa only [one_mul] using h
  have hcore :
      (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) * (10 : ℝ) ^ n ≤
        phaseScale * ((9 / 10 : ℝ) * n * t ^ (n - 1)) ^ 2 := by
    calc
      (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) * (10 : ℝ) ^ n ≤
          (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) *
            (phaseScale * (81 / 100 : ℝ) * t ^ n) :=
        mul_le_mul_of_nonneg_left hscalePow (by positivity)
      _ = phaseScale * ((9 / 10 : ℝ) * n * t ^ (n - 1)) ^ 2 := by
        calc
          (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) *
              (phaseScale * (81 / 100 : ℝ) * t ^ n) =
            phaseScale * ((81 / 100 : ℝ) * (n : ℝ) ^ 2 *
              (t ^ ((n - 1) - 1) * t ^ n)) := by ring
          _ = phaseScale * ((81 / 100 : ℝ) * (n : ℝ) ^ 2 *
              (t ^ (n - 1)) ^ 2) := by rw [hpowid]
          _ = phaseScale * ((9 / 10 : ℝ) * n * t ^ (n - 1)) ^ 2 := by ring
  have hfirstSq :
      ((9 / 10 : ℝ) * n * t ^ (n - 1)) ^ 2 ≤
        metricFirst n m t ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfirst 2
  have hleft :
      metricSecond n m t * (10 : ℝ) ^ n ≤
        (n : ℝ) ^ 2 * t ^ ((n - 1) - 1) * (10 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right hsecond.2 (pow_nonneg (by norm_num) n)
  have hright :
      phaseScale * ((9 / 10 : ℝ) * n * t ^ (n - 1)) ^ 2 ≤
        phaseScale * metricFirst n m t ^ 2 :=
    mul_le_mul_of_nonneg_left hfirstSq hphaseScalePos.le
  have hnum :
      metricSecond n m t * (10 : ℝ) ^ n ≤
        phaseScale * metricFirst n m t ^ 2 :=
    hleft.trans (hcore.trans hright)
  have hnorm :
      ‖metricAmplitudeDeriv h n m t‖ =
        metricSecond n m t /
          (phaseScale * metricFirst n m t ^ 2) := by
    unfold metricAmplitudeDeriv
    rw [norm_div, norm_neg, metricPhaseSecond_norm h hm hmn ht,
      norm_pow, metricPhaseDerivative_norm h hm hmn ht]
    have hs : phaseScale ≠ 0 := ne_of_gt hphaseScalePos
    have hf : metricFirst n m t ≠ 0 :=
      (metricFirst_pos hm hmn ht).ne'
    field_simp [hs, hf]
    ring
  rw [hnorm]
  apply (div_le_div_iff₀
    (mul_pos hphaseScalePos (sq_pos_of_pos (metricFirst_pos hm hmn ht)))
    (pow_pos (by norm_num : (0 : ℝ) < 10) n)).2
  simpa only [one_mul] using hnum

/--
For n > m >= 1 and h != 0, the oscillatory integral of the phase
h (t^n - t^m) over [10,11] is bounded by 10^(-(n-1)).
Wall (1949), Section 2, item A1.
-/
theorem metricOsc_integral_bound
    (h : ℤ) (hh : h ≠ 0) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∫ t in (10 : ℝ)..11, metricOsc h n m t‖ ≤
      1 / (10 : ℝ) ^ (n - 1) := by
  have huCont : ContinuousOn (metricAmplitude h n m) (uIcc (10 : ℝ) 11) :=
    metricAmplitude_continuousOn h hh hm hmn
  have hvCont : ContinuousOn (metricOsc h n m) (uIcc (10 : ℝ) 11) :=
    (metricOsc_continuous h n m).continuousOn
  have huPrimeCont :
      ContinuousOn (metricAmplitudeDeriv h n m) (uIcc (10 : ℝ) 11) :=
    metricAmplitudeDeriv_continuousOn h hh hm hmn
  have hvPrimeCont :
      ContinuousOn
        (fun t => metricOsc h n m t * metricPhaseDerivative h n m t)
        (uIcc (10 : ℝ) 11) :=
    hvCont.mul (metricPhaseDerivative_continuous h n m).continuousOn
  have huPrimeInt :
      IntervalIntegrable (metricAmplitudeDeriv h n m) volume 10 11 :=
    huPrimeCont.intervalIntegrable
  have hvPrimeInt :
      IntervalIntegrable
        (fun t => metricOsc h n m t * metricPhaseDerivative h n m t)
        volume 10 11 :=
    hvPrimeCont.intervalIntegrable
  have hErrCont :
      ContinuousOn
        (fun t => metricAmplitudeDeriv h n m t * metricOsc h n m t)
        (uIcc (10 : ℝ) 11) :=
    huPrimeCont.mul hvCont
  have hErrInt :
      IntervalIntegrable
        (fun t => metricAmplitudeDeriv h n m t * metricOsc h n m t)
        volume 10 11 :=
    hErrCont.intervalIntegrable
  have hOscInt : IntervalIntegrable (metricOsc h n m) volume 10 11 :=
    hvCont.intervalIntegrable
  have hIBP :
      ∫ t in (10 : ℝ)..11,
          metricAmplitudeDeriv h n m t * metricOsc h n m t +
            metricAmplitude h n m t *
              (metricOsc h n m t * metricPhaseDerivative h n m t) =
        metricAmplitude h n m 11 * metricOsc h n m 11 -
          metricAmplitude h n m 10 * metricOsc h n m 10 :=
    intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      huCont hvCont
      (fun t ht => by
        have ht10 : 10 ≤ t := by
          have h1 := ht.1
          rw [min_eq_left (by norm_num : (10 : ℝ) ≤ 11)] at h1
          exact h1.le
        exact metricAmplitude_hasDerivAt h hh hm hmn t ht10)
      (fun t _ht => metricOsc_hasDerivAt h n m t)
      huPrimeInt hvPrimeInt
  have hEqOn :
      EqOn
        (fun t =>
          metricAmplitudeDeriv h n m t * metricOsc h n m t +
            metricAmplitude h n m t *
              (metricOsc h n m t * metricPhaseDerivative h n m t))
        (fun t =>
          metricAmplitudeDeriv h n m t * metricOsc h n m t +
            metricOsc h n m t)
        (uIcc (10 : ℝ) 11) := by
    intro t ht
    have ht10 : 10 ≤ t := by
      rw [uIcc_of_le (by norm_num : (10 : ℝ) ≤ 11)] at ht
      exact ht.1
    calc
      _ = metricAmplitudeDeriv h n m t * metricOsc h n m t +
          (metricAmplitude h n m t * metricPhaseDerivative h n m t) *
            metricOsc h n m t := by ring
      _ = metricAmplitudeDeriv h n m t * metricOsc h n m t +
          metricOsc h n m t := by
            rw [metricAmplitude_mul_phaseDerivative h hh hm hmn ht10]
            ring
  have hFTC :
      ∫ t in (10 : ℝ)..11,
          metricAmplitudeDeriv h n m t * metricOsc h n m t +
            metricOsc h n m t =
        metricAmplitude h n m 11 * metricOsc h n m 11 -
          metricAmplitude h n m 10 * metricOsc h n m 10 :=
    (intervalIntegral.integral_congr hEqOn).symm.trans hIBP
  rw [intervalIntegral.integral_add hErrInt hOscInt] at hFTC
  have hI :
      ∫ t in (10 : ℝ)..11, metricOsc h n m t =
        (metricAmplitude h n m 11 * metricOsc h n m 11 -
          metricAmplitude h n m 10 * metricOsc h n m 10) -
          ∫ t in (10 : ℝ)..11,
            metricAmplitudeDeriv h n m t * metricOsc h n m t := by
    calc
      ∫ t in (10 : ℝ)..11, metricOsc h n m t =
          ((∫ t in (10 : ℝ)..11,
              metricAmplitudeDeriv h n m t * metricOsc h n m t) +
            ∫ t in (10 : ℝ)..11, metricOsc h n m t) -
            ∫ t in (10 : ℝ)..11,
              metricAmplitudeDeriv h n m t * metricOsc h n m t := by ring
      _ = _ := by rw [hFTC]
  have hBoundary :
      ‖metricAmplitude h n m 11 * metricOsc h n m 11 -
          metricAmplitude h n m 10 * metricOsc h n m 10‖ ≤
        2 / (5 * (10 : ℝ) ^ (n - 1)) := by
    calc
      _ ≤ ‖metricAmplitude h n m 11 * metricOsc h n m 11‖ +
          ‖metricAmplitude h n m 10 * metricOsc h n m 10‖ :=
        norm_sub_le _ _
      _ = ‖metricAmplitude h n m 11‖ + ‖metricAmplitude h n m 10‖ := by
        rw [norm_mul, norm_mul, metricOsc_norm, metricOsc_norm]
        simp
      _ ≤ 1 / (5 * (10 : ℝ) ^ (n - 1)) +
          1 / (5 * (10 : ℝ) ^ (n - 1)) :=
        add_le_add
          (metricAmplitude_norm_le h hh hm hmn (by norm_num))
          (metricAmplitude_norm_le h hh hm hmn (by norm_num))
      _ = 2 / (5 * (10 : ℝ) ^ (n - 1)) := by ring
  have hErrNorm :
      ∀ t ∈ uIoc (10 : ℝ) 11,
        ‖metricAmplitudeDeriv h n m t * metricOsc h n m t‖ ≤
          1 / (10 : ℝ) ^ n := by
    intro t ht
    have ht10 : 10 ≤ t := by
      rw [uIoc_of_le (by norm_num : (10 : ℝ) ≤ 11)] at ht
      exact le_of_lt ht.1
    rw [norm_mul, metricOsc_norm]
    simpa using metricAmplitudeDeriv_norm_le h hh hm hmn ht10
  have hErrIntegral :
      ‖∫ t in (10 : ℝ)..11,
          metricAmplitudeDeriv h n m t * metricOsc h n m t‖ ≤
        1 / (10 : ℝ) ^ n := by
    calc
      _ ≤ (1 / (10 : ℝ) ^ n) * |(11 : ℝ) - 10| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hErrNorm
      _ = 1 / (10 : ℝ) ^ n := by norm_num
  have hpow : (10 : ℝ) ^ n = (10 : ℝ) ^ (n - 1) * 10 := by
    have hn1 : n = (n - 1) + 1 := by omega
    calc (10 : ℝ) ^ n = (10 : ℝ) ^ ((n - 1) + 1) := by rw [← hn1]
      _ = (10 : ℝ) ^ (n - 1) * 10 := pow_succ _ _
  have htotal :
      2 / (5 * (10 : ℝ) ^ (n - 1)) + 1 / (10 : ℝ) ^ n ≤
        1 / (10 : ℝ) ^ (n - 1) := by
    rw [hpow]
    have hp : (10 : ℝ) ^ (n - 1) ≠ 0 :=
      ne_of_gt (pow_pos (by norm_num) _)
    field_simp [hp]
    norm_num
  rw [hI]
  calc
    _ ≤ ‖metricAmplitude h n m 11 * metricOsc h n m 11 -
          metricAmplitude h n m 10 * metricOsc h n m 10‖ +
        ‖∫ t in (10 : ℝ)..11,
          metricAmplitudeDeriv h n m t * metricOsc h n m t‖ :=
      norm_sub_le _ _
    _ ≤ 2 / (5 * (10 : ℝ) ^ (n - 1)) + 1 / (10 : ℝ) ^ n :=
      add_le_add hBoundary hErrIntegral
    _ ≤ 1 / (10 : ℝ) ^ (n - 1) := by
      simpa only [one_mul] using htotal

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.metricOsc_eq_char
#print axioms Agafonov.Wall1949.metricOsc_integral_bound
