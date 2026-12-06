module
public import Agafonov.Algthermo.StorageGibbs.TiltedEnergy
@[expose] public section

/-!
# A positive linear block tilt

The distinguishing block score in *Gibbs-generic likelihood ratios*,
§3, can be tilted by a positive affine function. Its expectation
under the hidden laws is below one, while its logarithmic expectation
under the reference law is positive.
-/

namespace Agafonov.Algthermo.StorageGibbs

open scoped BigOperators

private theorem log_one_add_lower_of_small (s : ℝ) (hs : |s| ≤ 1/2) :
    s - 2*s^2 ≤ Real.log (1+s) := by
  have hlo := (abs_le.mp hs).1
  have hp : 0 < 1+s := by linarith only [hlo]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : 1 - (1+s)⁻¹ = s/(1+s) := by
    field_simp [hp.ne']
    ring
  have hLog : s/(1+s) ≤ Real.log (1+s) := by
    rw [← he]
    linarith only [h]
  apply le_trans _ hLog
  apply (le_div_iff₀ hp).mpr
  nlinarith only [mul_nonneg (by linarith only [hlo] : 0 ≤ 1+2*s) (sq_nonneg s)]

/-- A sufficiently small affine tilt has positive reference mean logarithm. -/
theorem exists_positive_logLinearTilt {I : Type*} [Fintype I] (p F : I → ℝ) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hF : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hGap : a < ∑ i, p i * F i) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      ∀ i, 0 < 1 + t*(F i-a) ∧ 1+t*(F i-a) ≤ 3/2 ∧
        0 < ∑ j, p j * Real.log (1+t*(F j-a)) := by
  let g := (∑ i, p i * F i) - a
  have hg : 0 < g := sub_pos.mpr hGap
  let t := min (1/2 : ℝ) (g/4)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1/2 := min_le_left _ _
  have ht₂ : t ≤ g/4 := min_le_right _ _
  have hsmall (i : I) : |t * (F i-a)| ≤ t := by
    rw [abs_mul, abs_of_pos ht]
    have h := hF i
    have he : |F i-a| ≤ 1 := abs_le.mpr ⟨by linarith [h.1,ha.2],by linarith [h.2,ha.1]⟩
    nlinarith only [mul_le_mul_of_nonneg_left he ht.le]
  refine ⟨t,ht,ht₁,fun i => ?_⟩
  have hi := abs_le.mp ((hsmall i).trans ht₁)
  refine ⟨by linarith only [hi.1],by linarith only [hi.2],?_⟩
  have hpoint (j : I) : t*(F j-a)-2*t^2 ≤ Real.log (1+t*(F j-a)) := by
    have htj := log_one_add_lower_of_small _ ((hsmall j).trans ht₁)
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hsmall j) 2
    rw [sq_abs] at hs
    linarith only [htj,hs]
  have hmean : t*g - 2*t^2 ≤ ∑ j, p j * Real.log (1+t*(F j-a)) := by
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => mul_le_mul_of_nonneg_left (hpoint j) (hp j))
    have he : (∑ j, p j * (t*(F j-a)-2*t^2)) = t*g-2*t^2 := by
      simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, one_mul]
      rw [show (∑ j, p j * (t*F j)) = t * ∑ j, p j * F j by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring]
    rwa [he] at hs
  have hprod := mul_le_mul_of_nonneg_left ht₂ ht.le
  have hpositive : 0 < t*g - 2*t^2 := by nlinarith only [mul_pos ht hg, hprod]
  exact hpositive.trans_le hmean

/-- Nonnegative row weights of mass at most one keep a strict bound
after tilting a score whose expected value is below the cut. -/
theorem sum_linearTilt_le {I : Type*} [Fintype I] (q F : I → ℝ) (m a t : ℝ)
    (_hq : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i ≤ 1)
    (hm : ∑ i, q i * F i ≤ m) (ht : 0 < t) (ha : 0 ≤ 1-t*a) :
    (∑ i, q i * (1+t*(F i-a))) ≤ 1-t*(a-m) := by
  have h : (∑ i, q i * (1+t*(F i-a))) =
      (1-t*a)*(∑ i, q i) + t*(∑ i, q i * F i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  have h₁ := mul_le_mul_of_nonneg_left hq₁ ha
  have h₂ := mul_le_mul_of_nonneg_left hm ht.le
  linarith only [h₁,h₂]

end Agafonov.Algthermo.StorageGibbs
