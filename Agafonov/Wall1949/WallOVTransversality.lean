import Agafonov.Wall1949.WallOVMetricStatements
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Transversality of signed Laurent polynomials

In the metric estimates A2 and A3 for Wall's Class V, the first nonzero digit
controls the derivative on the interval of bases. Bounding the derivative
tail by a geometric series makes the estimate uniform in the truncation length.
-/

namespace Agafonov.Wall1949

open MeasureTheory Set

private theorem index_bound (j : ℕ) : (j : ℝ) + 1 ≤ 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]

private theorem geom_tail_bound (L : ℕ) :
    (∑ j ∈ Finset.range L, (1/5 : ℝ) ^ (j+1)) ≤ 1/4 := by
  have he : (∑ j ∈ Finset.range L, (1/5 : ℝ) ^ (j+1)) =
      (1 - (1/5 : ℝ)^L) / 4 := by
    induction L with
    | zero => norm_num
    | succ L ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [he]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/5) L]

/-- The absolute leading slope survives truncation in the metric estimates A2 and A3. -/
theorem signedTruncation_abs_deriv_lower (h s L : ℕ) (σ : ℕ → ℤ) {t : ℝ}
    (ht : 10 < t) (hs : 1 ≤ s) (hσ : IsSigned σ) (htop : σ 0 ≠ 0) :
    (1/2 : ℝ) * (s : ℝ) * t ^ (s-1) ≤ |deriv (signedTruncationFunction h s L σ) t| := by
  let A := (s : ℝ) * t ^ (s-1)
  let D (j : ℕ) := (σ j : ℝ) * ((s : ℝ) - (j : ℝ)) * t ^ ((s : ℤ) - (j : ℤ) - 1)
  have htpos : 0 < t := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hexp (j : ℕ) : t ^ ((s : ℤ) - (j : ℤ) - 1) =
      t ^ (s-1) * (t⁻¹)^j := by
    rw [show (s : ℤ) - (j : ℤ) - 1 = ((s-1 : ℕ) : ℤ) + -(j : ℤ) by omega,
      zpow_add₀ htpos.ne', zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
  have hhead : |D 0| = A := by
    have h : |(σ 0 : ℝ)| = 1 := by
      rcases hσ 0 with h | h | h
      · simp [h]
      · exact (htop h).elim
      · simp [h]
    simp [D, hexp, abs_mul, h, abs_of_nonneg htpos.le, A]
  have hterm (j : ℕ) : |D j| ≤ A * (1/5 : ℝ)^j := by
    have hd : |(σ j : ℝ)| ≤ 1 := by
      rcases hσ j with hj | hj | hj <;> simp [hj]
    have hc : |(s : ℝ) - (j : ℝ)| ≤ (s : ℝ) * 2^j := by
      have hj := mul_le_mul_of_nonneg_left (index_bound j) (Nat.cast_nonneg s : 0 ≤ (s : ℝ))
      have hprod := mul_le_mul_of_nonneg_right hsR (Nat.cast_nonneg j : 0 ≤ (j : ℝ))
      apply abs_le.mpr
      constructor <;> nlinarith
    have hr : 2 * t⁻¹ ≤ (1/5 : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ htpos]
      linarith
    calc
      |D j| = |(σ j : ℝ)| * |(s : ℝ) - (j : ℝ)| * (t ^ (s-1) * (t⁻¹)^j) := by
        dsimp only [D]
        rw [abs_mul, abs_mul, hexp, abs_of_nonneg (by positivity : 0 ≤ t ^ (s-1) * (t⁻¹)^j)]
      _ ≤ 1 * ((s : ℝ) * 2^j) * (t ^ (s-1) * (t⁻¹)^j) := by gcongr
      _ = A * (2*t⁻¹)^j := by rw [mul_pow]; dsimp [A]; ring
      _ ≤ _ := by gcongr
  have htail : |∑ j ∈ Finset.range L, D (j+1)| ≤ A/4 := by
    calc
      _ ≤ ∑ j ∈ Finset.range L, |D (j+1)| := by
        simpa only [Real.norm_eq_abs] using (norm_sum_le (Finset.range L) (fun j => D (j+1)))
      _ ≤ ∑ j ∈ Finset.range L, A * (1/5 : ℝ)^(j+1) := Finset.sum_le_sum fun j _ => hterm _
      _ ≤ A/4 := by
        rw [← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (geom_tail_bound L) hA]
  have hsum := abs_sub (∑ j ∈ Finset.range (L+1), D j) (∑ j ∈ Finset.range L, D (j+1))
  rw [Finset.sum_range_succ', add_sub_cancel_left, hhead] at hsum
  rw [deriv_signedTruncationFunction _ _ _ _ _ ht]
  change _ ≤ |∑ j ∈ Finset.range (L+1), D j|
  rw [Finset.sum_range_succ']
  dsimp [A] at htail hsum
  linarith

/-- The mean value estimate for Wall's signed truncations holds between any two ordered bases. -/
theorem signedTruncation_sub_le (h s L : ℕ) (σ : ℕ → ℤ) {x y : ℝ} (hx : 10 < x)
    (hxy : x ≤ y) (hs : 1 ≤ s) (hσ : IsSigned σ) (htop : σ 0 ≠ 0) :
    (1/2 : ℝ) * (s : ℝ) * x^(s-1) * (y-x) ≤
      |signedTruncationFunction h s L σ y - signedTruncationFunction h s L σ x| := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  let f := signedTruncationFunction h s L σ
  have hd (z : ℝ) (hz : 10 < z) : DifferentiableAt ℝ f z := by
    apply differentiableAt_of_deriv_ne_zero
    have hb := signedTruncation_abs_deriv_lower h s L σ hz hs hσ htop
    have hzpos : 0 < z := by linarith
    have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    intro heq
    change deriv (signedTruncationFunction h s L σ) z = 0 at heq
    rw [heq, abs_zero] at hb
    exact (not_lt_of_ge hb) (by positivity)
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hxy
    (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (hx.trans hz.1)).differentiableWithinAt)
  have hbound := signedTruncation_abs_deriv_lower h s L σ (hx.trans hz.1) hs hσ htop
  change _ ≤ |deriv f z| at hbound
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hxy)] at hbound
  apply (le_div_iff₀ (sub_pos.mpr hxy)).mp
  apply le_trans _ hbound
  gcongr
  exact hz.1.le

/-- The sublevel set of an A2 truncation with nonzero leading digit has length at most four times its radius. -/
theorem signedTruncation_sublevel (h s L : ℕ) (σ : ℕ → ℤ) (hs : 1 ≤ s)
    (hσ : IsSigned σ) (htop : σ 0 ≠ 0) {ε : ℝ} :
    volume {t : ℝ | t ∈ G ∧ |signedTruncationFunction h s L σ t| ≤ ε} ≤
      ENNReal.ofReal (4*ε) := by
  let U := {t : ℝ | t ∈ G ∧ |signedTruncationFunction h s L σ t| ≤ ε}
  have hord {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≤ y) : y - x ≤ 4*ε := by
    have hh := signedTruncation_sub_le h s L σ hx.1.1 hxy hs hσ htop
    have hab := abs_sub (signedTruncationFunction h s L σ y) (signedTruncationFunction h s L σ x)
    have hhalf : (1/2 : ℝ) ≤ (1/2 : ℝ) * (s : ℝ) * x^(s-1) := by
      have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hpow := one_le_pow₀ (show 1 ≤ x by linarith [hx.1.1]) (n := s-1)
      nlinarith [mul_le_mul hsR hpow (by norm_num) (Nat.cast_nonneg s)]
    linarith [mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hxy), hx.2, hy.2]
  apply (Real.volume_le_diam U).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hord hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord hy hx hyx

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.signedTruncation_abs_deriv_lower
#print axioms Agafonov.Wall1949.signedTruncation_sub_le
#print axioms Agafonov.Wall1949.signedTruncation_sublevel
