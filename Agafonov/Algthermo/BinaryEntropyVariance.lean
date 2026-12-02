import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary entropy and the square root of variance

The binary entropy in bits is bounded by twice the square root of
the Bernoulli variance. The finite sample inequality preserves this
constant under averaging.
-/

namespace Agafonov.Algthermo

open Set
open scoped BigOperators

noncomputable section

private theorem oneSubDerivative (t : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y) (-1) t := by
  have H := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
  change HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) t at H
  simpa only [zero_sub] using H

/-- The difference of the two logarithmic contributions is
nonpositive on the first half of the Bernoulli parameter interval. -/
private theorem binaryLogBalance {p : ℝ} (hp : 0 ≤ p) (hh : p ≤ 1 / 2) :
    p * Real.log p ≤ (1 - p) * Real.log (1 - p) := by
  let F : ℝ → ℝ := fun t => t * Real.log t - (1 - t) * Real.log (1 - t)
  have hder (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      HasDerivAt F (Real.log t + Real.log (1 - t) + 2) t := by
    have H := (Real.hasDerivAt_mul_log ht.ne').sub
      ((Real.hasDerivAt_mul_log (sub_pos.mpr ht').ne').comp t
        (oneSubDerivative t))
    change HasDerivAt F ((Real.log t + 1) -
      (Real.log (1 - t) + 1) * (-1)) t at H
    convert H using 1; ring
  have hc : Continuous F := by
    have hsub : Continuous (fun t : ℝ => 1 - t) :=
      continuous_const.sub continuous_id
    exact Real.continuous_mul_log.sub (Real.continuous_mul_log.comp hsub)
  have hd : DifferentiableOn ℝ F (interior (Icc (0 : ℝ) (1 / 2))) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hder t ht.1 (ht.2.trans (by norm_num))).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn (deriv F) (interior (Icc (0 : ℝ) (1 / 2))) := by
    intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    have hx' : x < 1 := hx.2.trans (by norm_num)
    have hy' : y < 1 := hy.2.trans (by norm_num)
    rw [(hder x hx.1 hx').deriv, (hder y hy.1 hy').deriv]
    have hsum : y + x ≤ (1 : ℝ) := by
      calc
        y + x ≤ 1 / 2 + 1 / 2 := add_le_add hy.2.le hx.2.le
        _ = 1 := by norm_num
    have hfactor : 0 ≤ 1 - y - x := by
      rw [sub_sub]
      exact sub_nonneg.mpr hsum
    have hprod : x * (1 - x) ≤ y * (1 - y) := by
      calc
        _ ≤ x * (1 - x) + (y - x) * (1 - y - x) :=
          le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hxy) hfactor)
        _ = _ := by ring
    have H := Real.log_le_log (mul_pos hx.1 (sub_pos.mpr hx')) hprod
    rw [Real.log_mul hx.1.ne' (sub_pos.mpr hx').ne',
      Real.log_mul hy.1.ne' (sub_pos.mpr hy').ne'] at H
    exact add_le_add H (le_refl (2 : ℝ))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) (1 / 2)) F :=
    MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hc.continuousOn hd hm
  have hcoeff : 0 ≤ 1 - 2 * p := by
    apply sub_nonneg.mpr
    calc
      2 * p ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = 1 := by norm_num
  have H : F ((1 - 2 * p) • (0 : ℝ) + (2 * p) • (1 / 2 : ℝ)) ≤
      max (F 0) (F (1 / 2)) :=
    ConvexOn.le_on_segment' hconv
      (show (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by norm_num)
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) by norm_num)
      hcoeff (mul_nonneg (by norm_num) hp) (by ring)
  have hpoint : (1 - 2 * p) • (0 : ℝ) + (2 * p) • (1 / 2 : ℝ) = p := by
    change (1 - 2 * p) * 0 + (2 * p) * (1 / 2) = p
    ring
  have hzero : F 0 = 0 := by simp [F]
  have hhalf : F (1 / 2) = 0 := by
    change (1 / 2 : ℝ) * Real.log (1 / 2) -
      (1 - 1 / 2) * Real.log (1 - 1 / 2) = 0
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  rw [hpoint, hzero, hhalf] at H
  have H' : F p ≤ 0 := by simpa only [max_self] using H
  exact sub_nonpos.mp H'

/-- On the positive half-interval the ratio of binary entropy
to the square root of variance is increasing. -/
private theorem binaryEntropy_half_bound {p : ℝ} (hp : 0 < p) (hh : p ≤ 1 / 2) :
    Real.binEntropy p ≤ 2 * Real.sqrt (p * (1 - p)) * Real.log 2 := by
  let r : ℝ → ℝ := fun t => Real.sqrt (t * (1 - t))
  let F : ℝ → ℝ := fun t => Real.binEntropy t / r t
  have hr (t : ℝ) (ht : 0 < t) (ht' : t < 1) : 0 < r t :=
    Real.sqrt_pos.2 (mul_pos ht (sub_pos.mpr ht'))
  have hs (t : ℝ) (ht : 0 < t) (ht' : t < 1) : (r t) ^ 2 = t * (1 - t) :=
    Real.sq_sqrt (mul_nonneg ht.le (sub_nonneg.mpr ht'.le))
  have hder (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      HasDerivAt F
        (((Real.log (1 - t) - Real.log t) * r t -
          Real.binEntropy t * ((1 - 2 * t) / (2 * r t))) / (r t)^2) t := by
    have hprod : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * t) t := by
      have H := (hasDerivAt_id' t).mul (oneSubDerivative t)
      change HasDerivAt (fun y : ℝ => y * (1 - y)) (1 * (1 - t) + t * (-1)) t at H
      convert H using 1; ring
    have hroot : HasDerivAt r ((1 - 2 * t) / (2 * r t)) t :=
      hprod.sqrt (mul_pos ht (sub_pos.mpr ht')).ne'
    exact (Real.hasDerivAt_binEntropy ht.ne' (ne_of_lt ht')).div
      hroot (hr t ht ht').ne'
  have hnonneg (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
      0 ≤ deriv F t := by
    have htone : t < 1 := ht'.trans_lt (by norm_num)
    have hrt := hr t ht htone
    let A : ℝ := (Real.log (1 - t) - Real.log t) * r t -
      Real.binEntropy t * ((1 - 2 * t) / (2 * r t))
    have hcalc : (2 * r t) * A =
        (1 - t) * Real.log (1 - t) - t * Real.log t := by
      calc
        _ = 2 * (r t)^2 * (Real.log (1 - t) - Real.log t) -
            Real.binEntropy t * (1 - 2 * t) := by
              dsimp only [A]
              field_simp [hrt.ne']
        _ = _ := by
          rw [hs t ht htone, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
          unfold Real.negMulLog
          ring
    have hA : 0 ≤ A := by
      apply le_of_not_gt
      intro hneg
      have H := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 2) hrt) hneg
      rw [hcalc] at H
      exact (not_lt_of_ge (sub_nonneg.mpr (binaryLogBalance ht.le ht'))) H
    rw [(hder t ht htone).deriv]
    exact div_nonneg hA (sq_nonneg _)
  have hc : ContinuousOn F (Icc p (1 / 2)) := by
    have hsub : Continuous (fun t : ℝ => 1 - t) :=
      continuous_const.sub continuous_id
    have hroot : Continuous r := Real.continuous_sqrt.comp (continuous_id.mul hsub)
    exact Real.binEntropy_continuous.continuousOn.div hroot.continuousOn
      (fun t ht => (hr t (hp.trans_le ht.1) (ht.2.trans_lt (by norm_num))).ne')
  have hd : DifferentiableOn ℝ F (interior (Icc p (1 / 2))) := by
    intro t ht
    have ht' : t ∈ Icc p (1 / 2) := interior_subset ht
    exact (hder t (hp.trans_le ht'.1)
      (ht'.2.trans_lt (by norm_num))).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn F (Icc p (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hd
      (fun t ht => hnonneg t (hp.trans_le (interior_subset ht).1)
        (interior_subset ht).2)
  have H := hm (show p ∈ Icc p (1 / 2) from ⟨le_rfl, hh⟩)
    (show (1 / 2 : ℝ) ∈ Icc p (1 / 2) from ⟨hh, le_rfl⟩) hh
  have hhalf : r (1 / 2) = 1 / 2 := by
    change Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hent : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    simpa only [one_div] using Real.binEntropy_two_inv
  change Real.binEntropy p / r p ≤ Real.binEntropy (1 / 2) / r (1 / 2) at H
  rw [hent, hhalf] at H
  calc
    _ ≤ (Real.log 2 / (1 / 2)) * r p :=
      (div_le_iff₀ (hr p hp (hh.trans_lt (by norm_num)))).mp H
    _ = _ := by
      change (Real.log 2 / (1 / 2)) * r p = 2 * r p * Real.log 2
      ring

/-- The Bernoulli entropy in bits is at most twice the square root
of its variance, with equality at the fair parameter. -/
theorem bernoulliEntropyBits_le_sqrt (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Real.binEntropy p / Real.log 2 ≤ 2 * Real.sqrt (p * (1 - p)) := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  by_cases hzero : p = 0
  · subst p
    simp
  by_cases hone : p = 1
  · subst p
    simp
  have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hzero)
  have hlt : p < 1 := lt_of_le_of_ne hp' hone
  by_cases hh : p ≤ 1 / 2
  · exact binaryEntropy_half_bound hpos hh
  · have hq : 1 - p ≤ 1 / 2 := by
      apply (sub_le_iff_le_add).mpr
      calc
        1 = 1 / 2 + 1 / 2 := by norm_num
        _ ≤ 1 / 2 + p := add_le_add le_rfl (le_of_lt (lt_of_not_ge hh))
    have H := binaryEntropy_half_bound (sub_pos.mpr hlt) hq
    rw [Real.binEntropy_one_sub,
      show (1 - p) * (1 - (1 - p)) = p * (1 - p) by ring] at H
    exact H

/-- The square of the sum of Bernoulli entropies is bounded by four
times the sample size times the sum of the Bernoulli variances. -/
theorem bernoulliEntropyBits_sum_sq_le {ι : Type*} (S : Finset ι)
    (p : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) :
    (∑ i ∈ S, Real.binEntropy (p i) / Real.log 2)^2 ≤
      4 * (S.card : ℝ) * ∑ i ∈ S, p i * (1 - p i) := by
  let h : ι → ℝ := fun i => Real.binEntropy (p i) / Real.log 2
  let v : ι → ℝ := fun i => p i * (1 - p i)
  have hv (i : ι) (hi : i ∈ S) : 0 ≤ v i :=
    mul_nonneg (hp i hi).1 (sub_nonneg.mpr (hp i hi).2)
  have hnon (i : ι) (hi : i ∈ S) : 0 ≤ h i :=
    div_nonneg (Real.binEntropy_nonneg (hp i hi).1 (hp i hi).2)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hsq (i : ι) (hi : i ∈ S) : (h i)^2 ≤ 1 * (4 * v i) := by
    have H : h i ≤ 2 * Real.sqrt (v i) :=
      bernoulliEntropyBits_le_sqrt (p i) (hp i hi).1 (hp i hi).2
    calc
      _ ≤ (2 * Real.sqrt (v i))^2 := by
        simpa only [pow_two] using
          mul_le_mul H H (hnon i hi)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))
      _ = _ := by rw [mul_pow, Real.sq_sqrt (hv i hi)]; ring
  change (∑ i ∈ S, h i)^2 ≤ 4 * (S.card : ℝ) * ∑ i ∈ S, v i
  calc
    _ ≤ (∑ _i ∈ S, (1 : ℝ)) * ∑ i ∈ S, 4 * v i :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun _ _ => zero_le_one)
        (fun i hi => mul_nonneg (by norm_num) (hv i hi)) hsq
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ring

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.bernoulliEntropyBits_le_sqrt
#print axioms Agafonov.Algthermo.bernoulliEntropyBits_sum_sq_le
