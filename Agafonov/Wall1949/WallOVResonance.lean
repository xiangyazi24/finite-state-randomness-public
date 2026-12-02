import Agafonov.Wall1949.WallOVProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Resonant coefficients of the Wall products

The low signed digits cancel out of the leading approximation. For every
higher exponent the residual-zero digit has a unique choice; each of the
other two choices has a dominating leading residual and a small Fourier
coefficient. We peel the finite product in reverse order before passing to
the scalar Fourier limit.

Written proofs: geometric leading domination, finite-shell estimate,
finite peeling and passage to the normalized limit.
Draft for the pinned downstream compiler; no build is claimed here.
-/

open scoped BigOperators ENNReal
open Filter Set MeasureTheory

namespace Agafonov.Wall1949

private noncomputable def rate : ℝ := 3 / 10

private theorem geom_le (b : ℝ) (hb : 5 ≤ b) (j : ℕ) :
    4 * (∑ i ∈ Finset.range j, b ^ i) + 1 ≤ b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : 0 ≤ b ^ j := pow_nonneg (by linarith) _
    have ht : 5 * b ^ j ≤ b ^ j * b := by nlinarith
    linarith

/-- A nonzero integral leading digit is not canceled by the lower residual
digits, which may have magnitude two (not just one). -/
theorem wallLeadingDigitBound (b : ℝ) (hb : 5 ≤ b) (j : ℕ) (d : ℤ)
    (hd : d ≠ 0) (x : ℝ)
    (hx : |x| ≤ 2 * ∑ i ∈ Finset.range j, b ^ i) :
    b ^ j / 2 ≤ |x + (d : ℝ) * b ^ j| := by
  have hp : 0 ≤ b ^ j := pow_nonneg (by linarith) _
  have hd' : (1 : ℝ) ≤ |(d : ℝ)| := by
    by_cases h : 0 ≤ d
    · have hd1 : (1 : ℤ) ≤ d := by omega
      rw [abs_of_nonneg (by exact_mod_cast h)]
      exact_mod_cast hd1
    · have hd1 : (d : ℤ) ≤ -1 := by omega
      have hneg : (d : ℝ) ≤ 0 := by exact_mod_cast (show d ≤ 0 by omega)
      rw [abs_of_nonpos hneg]
      have hd2 : (d : ℝ) ≤ -1 := by exact_mod_cast hd1
      linarith
  have hdPow : b ^ j ≤ |(d : ℝ) * b ^ j| := by
    rw [abs_mul, abs_of_nonneg hp]
    exact le_mul_of_one_le_left hp hd'
  have habs := abs_sub ((x + (d : ℝ) * b ^ j)) x
  rw [add_sub_cancel_left] at habs
  have hg := geom_le b hb j
  linarith

private def signedPrefix (b : ℝ) (s : ℕ → ℤ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (s i : ℝ) * b ^ i

private theorem prefix_le (b : ℝ) (hb : 0 ≤ b) (s : ℕ → ℤ)
    (hs : ∀ i, |s i| ≤ 1) (j : ℕ) :
    |signedPrefix b s j| ≤ ∑ i ∈ Finset.range j, b ^ i := by
  induction j with
  | zero => simp [signedPrefix]
  | succ j ih =>
    have he : signedPrefix b s (j+1) = signedPrefix b s j + (s j : ℝ) * b ^ j :=
      Finset.sum_range_succ _ _
    rw [he, Finset.sum_range_succ]
    have hcast : |(s j : ℝ)| ≤ 1 := by exact_mod_cast hs j
    have ht : |(s j : ℝ) * b ^ j| ≤ b ^ j := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb _)]
      simpa using mul_le_mul_of_nonneg_right hcast (pow_nonneg hb j)
    exact (abs_add_le _ _).trans (add_le_add ih ht)

private theorem digitInt_abs_le (d : Digit) : |digitInt d| ≤ 1 := by
  fin_cases d <;> decide

private theorem weight_le (N : ℕ) (s : Fin (N + 1) → Digit) :
    patternWeight s ≤ 1 := by
  classical
  unfold patternWeight
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem weight_nonneg (N : ℕ) (s : Fin (N + 1) → Digit) :
    0 ≤ patternWeight s := by
  classical
  unfold patternWeight
  positivity

private theorem patternFreq_le (b : ℝ) (hb : 0 ≤ b) (N : ℕ)
    (s : Fin (N + 1) → Digit) :
    |patternFreq b s| ≤ ∑ i ∈ Finset.range (N + 1), b ^ i := by
  let f : ℕ → ℤ := fun i : ℕ => if h : i < N + 1 then digitInt (s ⟨i, h⟩) else 0
  have he : patternFreq b s = signedPrefix b f (N + 1) := by
    unfold patternFreq signedPrefix
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (f i : ℝ) * b^i)]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < N + 1 := i.isLt
    have hfi : f (i : ℕ) = digitInt (s i) := by
      simp only [f, dif_pos hi]
    rw [hfi]
  rw [he]
  apply prefix_le b hb
  intro i
  by_cases h : i < N + 1
  · have := digitInt_abs_le (s ⟨i,h⟩)
    simp only [f, dif_pos h]
    exact this
  · simp only [f, dif_neg h]
    simp

/-- Each nonzero leading-residual branch costs at most a geometric term.
This uses a conservative count of all ternary words, not a count depending
on the larger target exponent. -/
private theorem shifted_branch_bound (b B : ℝ) (hb : 10 ≤ b) (hB : 0 ≤ B)
    (hDecay : ∀ t : ℝ, t ≠ 0 → ‖baseHat t‖ ≤ B / |t|)
    (J0 N : ℕ) (s : ℕ → ℤ) (hs : ∀ i, |s i| ≤ 1)
    (d : ℤ) (hd : d ≠ 0) :
    ‖rawChar b J0 N (signedPrefix b s (N+1) + (d : ℝ) * b ^ (N+1))‖
      ≤ 2 * B * rate ^ (N+1) := by
  classical
  have hb0 : 0 < b := by linarith
  have hj : 0 < b ^ (N+1) := pow_pos hb0 _
  have hsmall (σ : Fin (N+1) → Digit) :
      ‖digitProbe b (signedPrefix b s (N+1) + (d : ℝ) * b ^ (N+1)) σ‖
        ≤ (2*B) / b ^ (N+1) := by
    let x := signedPrefix b s (N+1) + patternFreq b σ
    have hx : |x| ≤ 2 * ∑ i ∈ Finset.range (N+1), b ^ i := by
      have h₁ := prefix_le b hb0.le s hs (N+1)
      have h₂ := patternFreq_le b hb0.le N σ
      exact (abs_add_le _ _).trans (by linarith)
    have harg := wallLeadingDigitBound b (by linarith) (N+1) d hd x hx
    have he : signedPrefix b s (N+1) + (d : ℝ) * b ^ (N+1) + patternFreq b σ =
        x + (d : ℝ) * b ^ (N+1) := by dsimp [x]; ring
    have hpos : 0 < |x + (d : ℝ) * b ^ (N+1)| := lt_of_lt_of_le (by positivity) harg
    have hne : x + (d : ℝ) * b ^ (N+1) ≠ 0 := by
      intro hz
      simp [hz] at hpos
    have hhat := hDecay _ hne
    have hscale : B / |x + (d : ℝ) * b ^ (N+1)| ≤ (2*B) / b ^ (N+1) := by
      apply (div_le_div_iff₀ hpos hj).2
      nlinarith [mul_le_mul_of_nonneg_left harg hB]
    rw [digitProbe, norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg N σ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le N σ)).trans
      (hhat.trans hscale)
  have hcard : ((patterns J0 N).card : ℝ) ≤ 3 ^ (N+1) := by
    have h₁ : (patterns J0 N).card ≤ (Finset.univ : Finset (Fin (N+1) → Digit)).card :=
      Finset.card_le_card (by simp [patterns])
    have h₂ : (patterns J0 N).card ≤ 3 ^ (N+1) := by
      simpa [Fintype.card_fun] using h₁
    exact_mod_cast h₂
  have hden : (10 : ℝ) ^ (N+1) ≤ b ^ (N+1) :=
    pow_le_pow_left₀ (by norm_num) hb _
  calc
    _ ≤ ∑ σ ∈ patterns J0 N,
        ‖digitProbe b (signedPrefix b s (N+1) + (d : ℝ) * b ^ (N+1)) σ‖ := by
      unfold rawChar
      exact norm_sum_le _ _
    _ ≤ ∑ _σ ∈ patterns J0 N, (2*B) / b ^ (N+1) := by
      exact Finset.sum_le_sum (fun σ _ => hsmall σ)
    _ = ((patterns J0 N).card : ℝ) * ((2*B) / b ^ (N+1)) := by simp
    _ ≤ 3 ^ (N+1) * ((2*B) / b ^ (N+1)) := by
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 3 ^ (N+1) * ((2*B) / (10 : ℝ) ^ (N+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by unfold rate; rw [div_pow]; ring

theorem baseHat_decay : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≠ 0 → ‖baseHat t‖ ≤ B / |t| := by
  refine ⟨1, by norm_num, fun t ht => ?_⟩
  have hbase : baseHat t = 2 * ∫ y in (5/4 : ℝ)..(7/4), char t y := by
    unfold baseHat probChar baseProb
    change ∫ y, char t y ∂((2 : ℝ≥0∞) • volume.restrict K) = _
    rw [integral_smul_measure]
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    simp
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (by exact_mod_cast ht)
  have hchar : ∀ y : ℝ, char t y = Complex.exp (c * (y : ℂ)) := by
    intro y
    unfold char
    rw [hc]
    push_cast
    ring_nf
  have hint : ∫ y in (5/4 : ℝ)..(7/4), char t y =
      (Complex.exp (c * ((7/4 : ℝ) : ℂ)) - Complex.exp (c * ((5/4 : ℝ) : ℂ))) / c := by
    simp_rw [hchar]
    exact integral_exp_mul_complex hc0
  have hnc : ‖c‖ = 2 * Real.pi * |t| := by
    rw [hc]
    simp [abs_of_pos Real.pi_pos]
  have he (u : ℝ) : ‖Complex.exp (c * (u : ℂ))‖ = 1 := by
    rw [show c * (u : ℂ) = ((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I by
      rw [hc]; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have habs : 0 < |t| := abs_pos.mpr ht
  rw [hbase, hint, norm_mul, norm_div, hnc]
  have hnum : ‖Complex.exp (c * ((7/4 : ℝ) : ℂ)) - Complex.exp (c * ((5/4 : ℝ) : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (c * ((7/4 : ℝ) : ℂ))‖ + ‖Complex.exp (c * ((5/4 : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [he, he]; norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hden : 0 < 2 * Real.pi * |t| := by positivity
  calc 2 * (‖Complex.exp (c * ((7/4 : ℝ) : ℂ)) - Complex.exp (c * ((5/4 : ℝ) : ℂ))‖ /
        (2 * Real.pi * |t|)) ≤ 2 * (2 / (2 * Real.pi * |t|)) := by gcongr
    _ = 2 / (Real.pi * |t|) := by field_simp
    _ ≤ 1 / |t| := by
      rw [div_le_div_iff₀ (by positivity) habs]
      nlinarith [mul_pos hpi habs]

private noncomputable def coeff (s : ℕ → ℤ) (j : ℕ) : ℂ :=
  ∏ i ∈ Finset.range j, if s i = 0 then 1 else (1/4 : ℂ)

private theorem mul_quarter_bound {x : ℂ} {D : ℝ} (hx : ‖x‖ ≤ D) :
    ‖(1/4 : ℂ) * x‖ ≤ D := by
  have hq : ‖(1/4 : ℂ)‖ = 1/4 := by norm_num [norm_div]
  rw [norm_mul,hq]
  nlinarith [norm_nonneg x]

/-- Uniform finite peeling.  The error budget is geometric in the lowest
retained exponent, even when a second prescribed exponent is very large. -/
private theorem peel (b B : ℝ) (hb : 10 ≤ b) (hB : 0 ≤ B)
    (hDecay : ∀ t : ℝ, t ≠ 0 → ‖baseHat t‖ ≤ B / |t|)
    (J0 m : ℕ) (hm : 1 ≤ m) (hJ : J0 ≤ m)
    (s : ℕ → ℤ) (hs : ∀ i, |s i| ≤ 1)
    (hz : ∀ i < m, s i = 0) (j : ℕ) (hj : m ≤ j) :
    ‖rawChar b J0 (j-1) (signedPrefix b s j) - coeff s j * rawChar b J0 (m-1) 0‖
      ≤ 6 * B * (rate^m - rate^j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hp : signedPrefix b s m = 0 := by
      unfold signedPrefix
      apply Finset.sum_eq_zero
      intro i hi
      rw [hz i (Finset.mem_range.mp hi)]
      simp
    have hq : coeff s m = 1 := by
      unfold coeff
      apply Finset.prod_eq_one
      intro i hi
      rw [hz i (Finset.mem_range.mp hi)]
      simp
    simp [hp,hq]
  | succ j hj ih =>
    have hpos : 1 ≤ j := hm.trans hj
    have heq : j - 1 + 1 = j := by omega
    have hr : j+1-1 = j := by omega
    have hrec := rawChar_succ_of_le b (signedPrefix b s (j+1)) J0 (j-1) (by omega)
    rw [heq] at hrec
    rw [hr,hrec]
    have hp : signedPrefix b s (j+1) = signedPrefix b s j + (s j : ℝ) * b^j := by
      exact Finset.sum_range_succ _ _
    have hq : coeff s (j+1) = coeff s j * (if s j = 0 then 1 else (1/4 : ℂ)) := by
      exact Finset.prod_range_succ _ _
    let x := signedPrefix b s j
    let U := rawChar b J0 (m-1) 0
    let f := rawChar b J0 (j-1)
    let c := coeff s j
    let Y := 2 * B * rate^j
    have hI : ‖f x - c*U‖ ≤ 6 * B * (rate^m-rate^j) := ih
    have hbound (d : ℤ) (hd : d ≠ 0) :
        ‖f (x + (d : ℝ)*b^j)‖ ≤ Y := by
      simpa only [x,f,Y,heq] using shifted_branch_bound b B hb hB hDecay J0 (j-1) s hs d hd
    have hcost (z u v : ℂ) (hz : ‖z‖ ≤ 6 * B * (rate^m-rate^j))
        (hu : ‖u‖ ≤ Y) (hv : ‖v‖ ≤ Y) :
        ‖z+u+v‖ ≤ 6 * B * (rate^m-rate^(j+1)) := by
      calc
        _ ≤ ‖z‖ + ‖u‖ + ‖v‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 6 * B * (rate^m-rate^j) + Y + Y := add_le_add (add_le_add hz hu) hv
        _ ≤ _ := by
          rw [pow_succ]
          dsimp [Y]
          have hn : 0 ≤ B * rate^j := mul_nonneg hB (pow_nonneg (by norm_num [rate]) _)
          unfold rate at *
          nlinarith
    have hs' : s j = -1 ∨ s j = 0 ∨ s j = 1 := by
      have hh := abs_le.mp (hs j)
      omega
    rw [hp,hq]
    change ‖f (x+(s j : ℝ)*b^j)+(1/4 : ℂ)*f (x+(s j : ℝ)*b^j-b^j)+
       (1/4 : ℂ)*f (x+(s j : ℝ)*b^j+b^j) -
       (c*(if s j=0 then 1 else (1/4 : ℂ)))*U‖ ≤ _
    rcases hs' with hh | hh | hh
    · have h₁ := hbound (-1) (by decide)
      have h₂ := hbound (-2) (by decide)
      have e₁ : x+((-1 : ℤ) : ℝ)*b^j-b^j = x+((-2 : ℤ) : ℝ)*b^j := by push_cast; ring
      have e₂ : x+((-1 : ℤ) : ℝ)*b^j+b^j = x := by push_cast; ring
      rw [hh,e₁,e₂]
      simp only [if_neg (by decide : (-1 : ℤ) ≠ 0)]
      convert hcost _ _ _ (mul_quarter_bound hI) h₁ (mul_quarter_bound h₂) using 1; ring
    · have h₁ := hbound (-1) (by decide)
      have h₂ := hbound 1 (by decide)
      rw [hh]
      simp only [Int.cast_zero, zero_mul, add_zero, if_true, mul_one]
      have e₁ : x-b^j = x+((-1 : ℤ) : ℝ)*b^j := by push_cast; ring
      have e₂ : x+b^j = x+((1 : ℤ) : ℝ)*b^j := by push_cast; ring
      rw [e₁,e₂]
      convert hcost _ _ _ hI (mul_quarter_bound h₁) (mul_quarter_bound h₂) using 1; ring
    · have h₁ := hbound 1 (by decide)
      have h₂ := hbound 2 (by decide)
      have e₁ : x+((1 : ℤ) : ℝ)*b^j-b^j = x := by push_cast; ring
      have e₂ : x+((1 : ℤ) : ℝ)*b^j+b^j = x+((2 : ℤ) : ℝ)*b^j := by push_cast; ring
      rw [hh,e₁,e₂]
      simp only [if_neg (by decide : (1 : ℤ) ≠ 0)]
      convert hcost _ _ _ (mul_quarter_bound hI) h₁ (mul_quarter_bound h₂) using 1; ring

private theorem finite_ratio_error (b B : ℝ) (hb : 10 ≤ b) (hB : 0 ≤ B)
    (hDecay : ∀ t : ℝ, t ≠ 0 → ‖baseHat t‖ ≤ B / |t|)
    (J0 m N : ℕ) (hm : 1 ≤ m) (hJ : J0 ≤ m) (hN : m ≤ N+1)
    (s : ℕ → ℤ) (hs : ∀ i, |s i| ≤ 1) (hz : ∀ i < m, s i = 0)
    (t : ℝ) (c : ℂ) (ht : signedPrefix b s (N+1) = t)
    (hc : coeff s (N+1) = c) (hcn : ‖c‖ ≤ 1) :
    ‖rawChar b J0 N t - c * rawChar b J0 N 0‖ ≤ 12 * B * rate^m := by
  have h₁ := peel b B hb hB hDecay J0 m hm hJ s hs hz (N+1) hN
  rw [ht,hc,show N+1-1=N by omega] at h₁
  have h₂ := peel b B hb hB hDecay J0 m hm hJ (fun _ => 0)
    (by simp) (by simp) (N+1) hN
  have hz₀ : signedPrefix b (fun _ => 0) (N+1) = 0 := by simp [signedPrefix]
  have hc₀ : coeff (fun _ => 0) (N+1) = 1 := by simp [coeff]
  rw [hz₀,hc₀,one_mul,show N+1-1=N by omega] at h₂
  let U := rawChar b J0 (m-1) 0
  let V := rawChar b J0 N 0
  let R := rawChar b J0 N t
  have he : R - c*V = (R-c*U) - c*(V-U) := by ring
  change ‖R - c*V‖ ≤ _
  rw [he]
  have hc₂ : ‖c*(V-U)‖ ≤ 6 * B * (rate^m-rate^(N+1)) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcn).trans h₂
  calc
    _ ≤ ‖R-c*U‖ + ‖c*(V-U)‖ := norm_sub_le _ _
    _ ≤ _ := by
      have hn : 0 ≤ B * rate^(N+1) := mul_nonneg hB (pow_nonneg (by norm_num [rate]) _)
      nlinarith

private def spike (n : ℕ) (i : ℕ) : ℤ := if i = n then 1 else 0

private theorem prefix_spike (b : ℝ) (n N : ℕ) (h : n < N) :
    signedPrefix b (spike n) N = b ^ n := by
  unfold signedPrefix
  rw [Finset.sum_eq_single n]
  · simp [spike]
  · intro i hi hi'
    simp [spike,hi']
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr h))

private theorem coeff_spike (n N : ℕ) (h : n < N) :
    coeff (spike n) N = (1/4 : ℂ) := by
  unfold coeff
  rw [Finset.prod_eq_single n]
  · simp [spike]
  · intro i hi hi'
    simp [spike,hi']
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr h))

private theorem prefix_difference (b : ℝ) (s t : ℕ → ℤ) (N : ℕ) :
    signedPrefix b (fun i => s i - t i) N = signedPrefix b s N - signedPrefix b t N := by
  simp [signedPrefix,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

private theorem coeff_difference (n m N : ℕ) (h : m ≠ n) :
    coeff (fun i => spike n i - spike m i) N =
      coeff (spike n) N * coeff (spike m) N := by
  unfold coeff
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hin : i = n <;> by_cases him : i = m
  · exact False.elim (h (him.symm.trans hin))
  · simp [spike,hin,h.symm]
  · simp [spike,him,h]
  · simp [spike,hin,him]

private theorem limit_ratio_error {b : ℝ} {J0 : ℕ} {W : FourierWitness b}
    (hW : ProductExpansion b J0 W) (t : ℝ) (c : ℂ) (D : ℝ)
    (hfin : ∀ᶠ N : ℕ in atTop, ‖rawChar b J0 N t - c * rawChar b J0 N 0‖ ≤ D) :
    ‖W.F t - c‖ ≤ 2*D := by
  obtain ⟨Z,hZ,_,_,hmass,hproduct,_,_⟩ := hW
  have hmass' : Tendsto
      (fun N : ℕ => ((rawChar b J0 N 0).re : ℂ)) atTop (nhds (Z : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hmass
  have hlim := (hmass'.mul ((W.tends t).sub_const c)).norm
  have hle : ‖(Z : ℂ) * (W.F t-c)‖ ≤ D := by
    apply le_of_tendsto hlim
    filter_upwards [hfin] with N hN
    have hz : ((rawChar b J0 N 0).re : ℂ) = rawChar b J0 N 0 := by
      calc
        _ = ((rawChar b J0 N 0).re : ℂ) * probChar (W.μ N) 0 := by
          rw [probChar_zero,mul_one]
        _ = _ := hproduct N 0
    have he : ((rawChar b J0 N 0).re : ℂ) * (probChar (W.μ N) t-c) =
        rawChar b J0 N t - c * rawChar b J0 N 0 := by
      calc
        _ = rawChar b J0 N t - ((rawChar b J0 N 0).re : ℂ) * c := by
          rw [mul_sub,hproduct]
        _ = _ := by rw [hz,mul_comm _ c]
    simpa only [he] using hN
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Z)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hZ (norm_nonneg (W.F t-c))]

/-- The first harmonic and two-point correlation have limits 1/4 and 1/16
up to exponentially small errors at the lower exponent. -/
theorem resonant_estimates {β : ℝ} {W : FourierWitness β} {J0 : ℕ}
    (hβ : β ∈ G) (hW : ProductExpansion β J0 W) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      (∀ n : ℕ, J0 ≤ n → ‖W.F (β^n) - (1/4 : ℂ)‖ ≤ C*η^n) ∧
      (∀ m n : ℕ, J0 ≤ m → m < n →
        ‖W.F (β^n-β^m) - (1/16 : ℂ)‖ ≤ C*η^m) := by
  obtain ⟨B,hB,hDecay⟩ := baseHat_decay
  have hb : 10 ≤ β := (show 10 < β from hβ.1).le
  have hn (t : ℝ) : ‖W.F t‖ ≤ 1 :=
    le_of_tendsto (W.tends t).norm (Filter.Eventually.of_forall (fun j => norm_probChar_le_one (W.μ j) t))
  refine ⟨24*B+2,rate,by linarith,by norm_num [rate],by norm_num [rate],?_,?_⟩
  · intro n hJ
    by_cases hz : n = 0
    · subst n
      simp only [pow_zero,mul_one]
      have hh := norm_sub_le (W.F 1) (1/4 : ℂ)
      have hq : ‖(1/4 : ℂ)‖ = 1/4 := by norm_num [norm_div]
      rw [hq] at hh
      linarith [hn 1]
    · have hr : ‖W.F (β^n) - (1/4 : ℂ)‖ ≤ 2*(12*B*rate^n) := by
        apply limit_ratio_error hW
        filter_upwards [eventually_ge_atTop n] with N hN
        exact finite_ratio_error β B hb hB hDecay J0 n N (by omega) hJ (by omega)
          (spike n) (by intro i; by_cases hh : i = n <;> simp [spike,hh])
          (by intro i hi; simp [spike,show i ≠ n by omega]) (β^n) (1/4)
          (prefix_spike β n (N+1) (by omega))
          (coeff_spike n (N+1) (by omega)) (by norm_num [norm_div])
      nlinarith [pow_nonneg (show 0 ≤ rate by norm_num [rate]) n]
  · intro m n hJ hmn
    by_cases hz : m = 0
    · subst m
      simp only [pow_zero,mul_one]
      have hh := norm_sub_le (W.F (β^n-1)) (1/16 : ℂ)
      have hq : ‖(1/16 : ℂ)‖ = 1/16 := by norm_num [norm_div]
      rw [hq] at hh
      linarith [hn (β^n-1)]
    · have hr : ‖W.F (β^n-β^m) - (1/16 : ℂ)‖ ≤ 2*(12*B*rate^m) := by
        apply limit_ratio_error hW
        filter_upwards [eventually_ge_atTop n] with N hN
        apply finite_ratio_error β B hb hB hDecay J0 m N (by omega) hJ (by omega)
          (fun i => spike n i - spike m i)
        · intro i
          have hmn' : m ≠ n := by omega
          by_cases hi : i = n <;> by_cases hj : i = m <;> simp [spike,hi,hj,hmn',hmn'.symm]
        · intro i hi
          simp [spike,show i ≠ n by omega,show i ≠ m by omega]
        · rw [prefix_difference, prefix_spike β n (N+1) (by omega),
            prefix_spike β m (N+1) (by omega)]
        · rw [coeff_difference n m (N+1) (by omega), coeff_spike n (N+1) (by omega),
            coeff_spike m (N+1) (by omega)]
          norm_num
        · norm_num [norm_div]
      nlinarith [pow_nonneg (show 0 ≤ rate by norm_num [rate]) m]

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallLeadingDigitBound
#print axioms Agafonov.Wall1949.baseHat_decay
#print axioms Agafonov.Wall1949.resonant_estimates
