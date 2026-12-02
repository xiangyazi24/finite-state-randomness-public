import Agafonov.Wall1949.WallOVExtract
import Agafonov.Wall1949.WallOVFourierEnvelope
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sample points from Fourier covariance bounds

Wall (1949), Section 2, item D: a summable envelope in the smaller
exponent and in the difference of exponents gives linear second moments.
Compact-support extraction handles countably many phase-weighted averages.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate
namespace Agafonov.Wall1949

private def fourierCovariance {β : ℝ} (W : FourierWitness β) (f : ℕ → ℝ)
    (c : ℂ) (n m : ℕ) : ℂ :=
  W.F (f n - f m) - conj c * W.F (f n) - c * W.F (-f m) + c * conj c

private theorem char_conjugate (t y : ℝ) : conj (char t y) = char (-t) y := by
  have hu : conj (char t y) * char t y = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_char_eq_one]
    norm_num
  have hv : char t y * char (-t) y = 1 := by rw [← char_add, add_neg_cancel, char_zero]
  calc
    conj (char t y) = conj (char t y) * (char t y * char (-t) y) := by rw [hv]; ring
    _ = (conj (char t y) * char t y) * char (-t) y := by ring
    _ = char (-t) y := by rw [hu]; simp

private def centeredCharacter (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ)
    (n : ℕ) (y : ℝ) : ℂ := a n * (char (f n) y - c)

private theorem centeredCharacter_norm (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ)
    (hc : ‖c‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) (n : ℕ) (y : ℝ) :
    ‖centeredCharacter f c a n y‖ ≤ 2 := by
  unfold centeredCharacter
  rw [norm_mul]
  have ht := norm_sub_le (char (f n) y) c
  rw [norm_char_eq_one] at ht
  calc
    ‖a n‖ * ‖char (f n) y - c‖ ≤ 1 * ‖char (f n) y - c‖ :=
      mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
    _ ≤ 2 := by linarith

private theorem centeredCharacter_pair_integral (ν : PMeasure) (f : ℕ → ℝ)
    (c : ℂ) (a : ℕ → ℂ) (n m : ℕ) :
    (∫ y, centeredCharacter f c a n y * conj (centeredCharacter f c a m y)
      ∂(ν : Measure ℝ)) =
      a n * conj (a m) *
        (probChar ν (f n - f m) - conj c * probChar ν (f n) -
          c * probChar ν (-f m) + c * conj c) := by
  have heq (y : ℝ) :
      centeredCharacter f c a n y * conj (centeredCharacter f c a m y) =
        (a n * conj (a m)) * (char (f n - f m) y -
          conj c * char (f n) y - c * char (-f m) y + c * conj c) := by
    unfold centeredCharacter
    rw [map_mul, map_sub, char_conjugate, sub_eq_add_neg (f n), char_add]
    ring
  simp_rw [heq]
  have hn := integrable_char ν (f n)
  have hm := integrable_char ν (-f m)
  have hnm := integrable_char ν (f n - f m)
  erw [integral_const_mul,
    integral_add ((hnm.sub (hn.const_mul (conj c))).sub (hm.const_mul c))
      (integrable_const (c * conj c)),
    integral_sub (hnm.sub (hn.const_mul (conj c))) (hm.const_mul c),
    integral_sub hnm (hn.const_mul (conj c)),
    integral_const_mul, integral_const_mul, integral_const]
  simp [probChar]

private theorem centeredCharacter_pair_tendsto {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ) (n m : ℕ) :
    Tendsto (fun k => ∫ y,
      centeredCharacter f c a n y * conj (centeredCharacter f c a m y)
      ∂(W.μ k : Measure ℝ)) atTop
      (nhds (a n * conj (a m) * fourierCovariance W f c n m)) := by
  simp_rw [centeredCharacter_pair_integral]
  exact ((((W.tends (f n - f m)).sub ((W.tends (f n)).const_mul (conj c))).sub
    ((W.tends (-f m)).const_mul c)).add_const (c * conj c)).const_mul _

private theorem covariance_norm_le {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (c : ℂ) (hc : ‖c‖ ≤ 1) (n m : ℕ) :
    ‖fourierCovariance W f c n m‖ ≤ 4 := by
  unfold fourierCovariance
  have hn := norm_fourier_le_one W (f n)
  have hm := norm_fourier_le_one W (-f m)
  have hnm := norm_fourier_le_one W (f n - f m)
  calc
    _ ≤ ‖W.F (f n - f m)‖ + ‖conj c * W.F (f n)‖ +
        ‖c * W.F (-f m)‖ + ‖c * conj c‖ := by
      have hs := norm_sub_le (W.F (f n - f m)) (conj c * W.F (f n))
      have ht := norm_sub_le (W.F (f n - f m) - conj c * W.F (f n))
        (c * W.F (-f m))
      have hu := norm_add_le (W.F (f n - f m) - conj c * W.F (f n) -
        c * W.F (-f m)) (c * conj c)
      linarith
    _ ≤ 4 := by
      simp only [norm_mul, Complex.norm_conj]
      have hcn := mul_le_mul hc hn (norm_nonneg (W.F (f n))) zero_le_one
      have hcm := mul_le_mul hc hm (norm_nonneg (W.F (-f m))) zero_le_one
      have hcc := mul_le_mul hc hc (norm_nonneg c) zero_le_one
      nlinarith

private theorem shifted_sum_le_tsum (e : ℕ → ℝ) (he : Summable e)
    (hepos : ∀ n, 0 ≤ e n) (N : ℕ) :
    ∑ j ∈ Finset.range N, e (j + 1) ≤ ∑' j, e j := by
  have hh := he.sum_le_tsum (Finset.range (N + 1)) (fun j _ => hepos j)
  rw [Finset.sum_range_succ'] at hh
  linarith [hepos 0]

private theorem reflected_sum_le_tsum (e : ℕ → ℝ) (he : Summable e)
    (hepos : ∀ n, 0 ≤ e n) (N : ℕ) :
    ∑ j ∈ Finset.range N, e (N - j) ≤ ∑' j, e j := by
  have hr : (∑ j ∈ Finset.range N, e (N - j)) =
      ∑ j ∈ Finset.range N, e (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => e (j + 1)) N]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [hr]
  exact shifted_sum_le_tsum e he hepos N

private def covarianceEnergy {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ) : ℕ → ℝ
  | 0 => 0
  | N + 1 => covarianceEnergy W f c a N +
      (a (N + 1) * conj (a (N + 1)) *
        fourierCovariance W f c (N + 1) (N + 1)).re +
      2 * ∑ j ∈ Finset.range N,
        (a (N + 1) * conj (a (j + 1)) *
          fourierCovariance W f c (N + 1) (j + 1)).re

private theorem weighted_covariance_bound {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (n m : ℕ) :
    (a n * conj (a m) * fourierCovariance W f c n m).re ≤
      ‖fourierCovariance W f c n m‖ := by
  calc
    _ ≤ ‖a n * conj (a m) * fourierCovariance W f c n m‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ _ := by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hprod : ‖a n‖ * ‖a m‖ ≤ 1 := by
        calc
          ‖a n‖ * ‖a m‖ ≤ 1 * 1 := mul_le_mul (ha n) (ha m) (norm_nonneg _) zero_le_one
          _ = 1 := by norm_num
      exact mul_le_of_le_one_left (norm_nonneg _) hprod

private theorem covarianceEnergy_bound {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ) (hc : ‖c‖ ≤ 1)
    (ha : ∀ n, ‖a n‖ ≤ 1) (e : ℕ → ℝ) (he : Summable e)
    (hepos : ∀ n, 0 ≤ e n)
    (hcov : ∀ m n : ℕ, 1 ≤ m → m < n →
      ‖fourierCovariance W f c n m‖ ≤ e m + e (n - m)) (N : ℕ) :
    covarianceEnergy W f c a N ≤ (4 + 4 * ∑' j, e j) * N := by
  induction N with
  | zero => simp [covarianceEnergy]
  | succ N ih =>
    have hdiag := (weighted_covariance_bound W f c a ha (N + 1) (N + 1)).trans
      (covariance_norm_le W f c hc (N + 1) (N + 1))
    have hrow : (∑ j ∈ Finset.range N,
        (a (N + 1) * conj (a (j + 1)) *
          fourierCovariance W f c (N + 1) (j + 1)).re) ≤ 2 * ∑' j, e j := by
      calc
        _ ≤ ∑ j ∈ Finset.range N, (e (j + 1) + e (N - j)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn := Finset.mem_range.mp hj
          have hh := (weighted_covariance_bound W f c a ha (N + 1) (j + 1)).trans
            (hcov (j + 1) (N + 1) (by omega) (by omega))
          simpa only [Nat.add_sub_add_right] using hh
        _ = (∑ j ∈ Finset.range N, e (j + 1)) +
            ∑ j ∈ Finset.range N, e (N - j) := Finset.sum_add_distrib
        _ ≤ _ := by linarith [shifted_sum_le_tsum e he hepos N,
          reflected_sum_le_tsum e he hepos N]
    simp only [covarianceEnergy, Nat.cast_add, Nat.cast_one]
    nlinarith

private def centeredEnergy (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ)
    (N : ℕ) (y : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range N, centeredCharacter f c a (j + 1) y‖ ^ 2

private theorem centeredCharacter_pair_integrable (ν : PMeasure) (f : ℕ → ℝ)
    (c : ℂ) (a : ℕ → ℂ) (hc : ‖c‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) (n m : ℕ) :
    Integrable (fun y => centeredCharacter f c a n y *
      conj (centeredCharacter f c a m y)) (ν : Measure ℝ) := by
  have hcont : Continuous (fun y => centeredCharacter f c a n y *
      conj (centeredCharacter f c a m y)) := by
    unfold centeredCharacter char
    fun_prop
  apply Integrable.mono' (integrable_const (4 : ℝ)) hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  rw [norm_mul, Complex.norm_conj]
  calc
    _ ≤ (2 : ℝ) * 2 := mul_le_mul
      (centeredCharacter_norm f c a hc ha n y)
      (centeredCharacter_norm f c a hc ha m y) (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private theorem centeredEnergy_integrable (ν : PMeasure) (f : ℕ → ℝ)
    (c : ℂ) (a : ℕ → ℂ) (hc : ‖c‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) (N : ℕ) :
    Integrable (centeredEnergy f c a N) (ν : Measure ℝ) := by
  have hcont : Continuous (centeredEnergy f c a N) := by
    unfold centeredEnergy centeredCharacter char
    fun_prop
  apply Integrable.mono' (integrable_const ((2 * (N : ℝ)) ^ 2))
    hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  unfold centeredEnergy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range N, ‖centeredCharacter f c a (j + 1) y‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, (2 : ℝ) :=
      Finset.sum_le_sum (fun j _ => centeredCharacter_norm f c a hc ha (j + 1) y)
    _ = _ := by simp; ring

private theorem centeredEnergy_succ (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ)
    (N : ℕ) (y : ℝ) :
    centeredEnergy f c a (N + 1) y = centeredEnergy f c a N y +
      (centeredCharacter f c a (N + 1) y *
        conj (centeredCharacter f c a (N + 1) y)).re +
      2 * ∑ j ∈ Finset.range N,
        (centeredCharacter f c a (N + 1) y *
          conj (centeredCharacter f c a (j + 1) y)).re := by
  have hcross :
      ((∑ j ∈ Finset.range N, centeredCharacter f c a (j + 1) y) *
          conj (centeredCharacter f c a (N + 1) y)).re =
        ∑ j ∈ Finset.range N, (centeredCharacter f c a (N + 1) y *
          conj (centeredCharacter f c a (j + 1) y)).re := by
    rw [Finset.sum_mul]
    change Complex.reCLM (∑ j ∈ Finset.range N, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold centeredEnergy
  rw [Finset.sum_range_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_eq_norm_sq, hcross, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem centeredEnergy_tendsto {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (c : ℂ) (a : ℕ → ℂ) (hc : ‖c‖ ≤ 1)
    (ha : ∀ n, ‖a n‖ ≤ 1) (N : ℕ) :
    Tendsto (fun k => ∫ y, centeredEnergy f c a N y ∂(W.μ k : Measure ℝ))
      atTop (nhds (covarianceEnergy W f c a N)) := by
  induction N with
  | zero => simp [centeredEnergy, covarianceEnergy]
  | succ N ih =>
    have hpair (n m : ℕ) := centeredCharacter_pair_tendsto W f c a n m
    have hre (n m : ℕ) := Complex.continuous_re.continuousAt.tendsto.comp (hpair n m)
    have hsum := tendsto_finsetSum (Finset.range N) (fun j _ => hre (N + 1) (j + 1))
    have hlim := (ih.add (hre (N + 1) (N + 1))).add (hsum.const_mul 2)
    convert hlim using 1
    funext k
    simp_rw [centeredEnergy_succ]
    have henergy := centeredEnergy_integrable (W.μ k) f c a hc ha N
    have hi (n m : ℕ) := centeredCharacter_pair_integrable (W.μ k) f c a hc ha n m
    have hire (n m : ℕ) := (hi n m).re
    erw [integral_add (henergy.add (hire (N + 1) (N + 1)))
      ((integrable_finsetSum _ (fun j _ => hire (N + 1) (j + 1))).const_mul 2),
      integral_add henergy (hire (N + 1) (N + 1)), integral_const_mul,
      integral_finsetSum _ (fun j _ => hire (N + 1) (j + 1)), integral_re (hi _ _)]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact integral_re (hi _ _)
    rfl

/-- A common point makes every centered Fourier average vanish when
the covariance has a summable envelope; arbitrary bounded phases are allowed. -/
theorem exists_fourier_sample {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℕ → ℝ) (c : ℕ → ℂ) (a : ℕ → ℕ → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) (ha : ∀ i n, ‖a i n‖ ≤ 1)
    (henv : ∀ i, FourierEnvelope W (f i) (c i)) :
    ∃ y ∈ K, ∀ i, Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range N, a i (j + 1) * (char (f i (j + 1)) y - c i)) /
        (N : ℂ)) atTop (nhds 0) := by
  choose e hepos he hcov using henv
  have hlinear (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, covarianceEnergy W (f i) (c i) (a i) N ≤ C * N := by
    refine ⟨4 + 4 * ∑' j, e i j, ?_, ?_⟩
    · have hsumpos : 0 ≤ ∑' j, e i j := tsum_nonneg (hepos i)
      positivity
    · exact covarianceEnergy_bound W (f i) (c i) (a i) (hc i) (ha i)
        (e i) (he i) (hepos i) (hcov i)
  obtain ⟨y, hy, havg⟩ := exists_common_centered_sample K isCompact_Icc W.μ W.supported
    (fun i => centeredCharacter (f i) (c i) (a i)) (fun _ _ => 0)
    (by intro i j; unfold centeredCharacter char; fun_prop)
    (by intro i; refine ⟨2, ?_⟩; intro j y _; simpa only [sub_zero] using
      centeredCharacter_norm (f i) (c i) (a i) (hc i) (ha i) j y)
    (fun i => covarianceEnergy W (f i) (c i) (a i)) hlinear
    (by intro i N; simpa only [sub_zero, centeredEnergy] using
      centeredEnergy_tendsto W (f i) (c i) (a i) (hc i) (ha i) N)
  exact ⟨y, hy, by simpa only [centeredCharacter, sub_zero] using havg⟩

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.exists_fourier_sample
