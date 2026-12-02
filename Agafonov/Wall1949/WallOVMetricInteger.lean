import Agafonov.Wall1949.WallOVFiniteSigned
import Agafonov.Wall1949.WallOVTransversality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BorelCantelli

/-!
# Metric integer-difference separation

Wall (1949), Part Two, item A3. Signed polynomials are grouped by their
actual leading exponent. Transversality bounds each sublevel measure
independently of the constant coefficient.
-/

noncomputable section

namespace Agafonov.Wall1949

open MeasureTheory Set Filter
open scoped BigOperators

/-- The sublevel diameter estimate in Wall's item A3. -/
theorem finiteSignedTruncation_sublevel_distance
    (B J : ℕ) (σ : ℕ → ℤ) (ε : ℝ)
    (hJ : 1 ≤ J) (hσ : IsSigned σ) (htop : σ 0 ≠ 0)
    {x y : ℝ} (hx : 10 < x) (hy : 10 < y)
    (hfx : |signedTruncationFunction B J (J - 1) σ x| ≤ ε)
    (hfy : |signedTruncationFunction B J (J - 1) σ y| ≤ ε) :
    |y - x| ≤ 4 * ε / (10 : ℝ) ^ (J - 1) := by
  have ordered {u v : ℝ} (hu : 10 < u) (huv : u ≤ v)
      (hfu : |signedTruncationFunction B J (J - 1) σ u| ≤ ε)
      (hfv : |signedTruncationFunction B J (J - 1) σ v| ≤ ε) :
      v - u ≤ 4 * ε / (10 : ℝ) ^ (J - 1) := by
    have hd := signedTruncation_sub_le B J (J - 1) σ hu huv hJ hσ htop
    have hpow : (10 : ℝ) ^ (J - 1) ≤ u ^ (J - 1) := by gcongr
    have hJreal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hpowpos : 0 ≤ u ^ (J - 1) := by positivity
    have hscale : (10 : ℝ) ^ (J - 1) ≤ (J : ℝ) * u ^ (J - 1) := by
      calc
        _ ≤ u ^ (J - 1) := hpow
        _ ≤ (J : ℝ) * u ^ (J - 1) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr huv)
    have hupper :
        |signedTruncationFunction B J (J - 1) σ v -
          signedTruncationFunction B J (J - 1) σ u| ≤ 2 * ε := by
      calc
        _ ≤ |signedTruncationFunction B J (J - 1) σ v| +
          |signedTruncationFunction B J (J - 1) σ u| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ (J - 1))).2
    nlinarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact ordered hx hxy hfx hfy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
    exact ordered hy hyx hfy hfx

/-- The sublevel measure estimate for one signed polynomial in Wall's A3. -/
theorem finiteSignedTruncation_sublevel_measure
    (B J : ℕ) (σ : ℕ → ℤ) (ε : ℝ)
    (hJ : 1 ≤ J) (hσ : IsSigned σ) (htop : σ 0 ≠ 0) :
    volume {x : ℝ | x ∈ G ∧
      |signedTruncationFunction B J (J - 1) σ x| ≤ ε} ≤
      ENNReal.ofReal (4 * ε / (10 : ℝ) ^ (J - 1)) := by
  apply (Real.volume_le_diam _).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  rw [Real.dist_eq]
  simpa only [abs_sub_comm] using
    finiteSignedTruncation_sublevel_distance B J σ ε hJ hσ htop
      hx.1.1 hy.1.1 hx.2 hy.2

/-- Finite ternary coding of the signed coefficients in descending order. -/
def integerPatternDigits {J : ℕ} (p : Fin J → Fin 3) (j : ℕ) : ℤ :=
  if hj : j < J then (p ⟨j, hj⟩ : ℕ) - (1 : ℤ) else 0

/-- Every ternary pattern decodes to signed digits. -/
theorem integerPatternDigits_signed {J : ℕ} (p : Fin J → Fin 3) :
    IsSigned (integerPatternDigits p) := by
  intro j
  unfold integerPatternDigits
  split_ifs with hj
  · have hp := (p ⟨j, hj⟩).isLt
    omega
  · exact Or.inr (Or.inl rfl)

/-- A finite polynomial with a nonzero top coefficient is represented by
one of the ternary patterns at its actual degree. -/
theorem exists_integerPattern_of_top (J : ℕ) (σ : ℕ → ℤ)
    (hJ : 1 ≤ J) (hσ : IsSigned σ) (htop : σ (J - 1) ≠ 0) :
    ∃ p : Fin J → Fin 3, integerPatternDigits p 0 ≠ 0 ∧
      ∀ x : ℝ, (∑ j ∈ Finset.range J, (σ j : ℝ) * x ^ (j + 1)) =
        signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x := by
  let p : Fin J → Fin 3 := fun j =>
    if σ (J - 1 - j.val) = -1 then 0 else
      if σ (J - 1 - j.val) = 0 then 1 else 2
  have hdecode (j : ℕ) (hj : j < J) :
      integerPatternDigits p j = σ (J - 1 - j) := by
    simp only [integerPatternDigits, dif_pos hj]
    dsimp [p]
    rcases hσ (J - 1 - j) with h | h | h <;> simp [h]
  refine ⟨p, ?_, ?_⟩
  · simpa only [hdecode 0 (by omega), Nat.sub_zero] using htop
  · intro x
    unfold signedTruncationFunction
    simp only [Nat.cast_zero, zero_add, Nat.sub_add_cancel hJ]
    rw [← Finset.sum_range_reflect
      (fun j => (σ j : ℝ) * x ^ (j + 1)) J]
    apply Finset.sum_congr rfl
    intro j hj
    have hjJ := Finset.mem_range.mp hj
    rw [hdecode j hjJ]
    have he : (J : ℤ) - (j : ℤ) = ((J - 1 - j + 1 : ℕ) : ℤ) := by omega
    rw [he, zpow_natCast]

/-- Leading zero coefficients can be removed before the metric count. -/
theorem finiteSignedPolynomial_zero_or_pattern (L : ℕ) (σ : ℕ → ℤ)
    (hσ : IsSigned σ) :
    (∀ x : ℝ, (∑ j ∈ Finset.range L, (σ j : ℝ) * x ^ (j + 1)) = 0) ∨
      ∃ (J : ℕ) (p : Fin J → Fin 3), 1 ≤ J ∧ integerPatternDigits p 0 ≠ 0 ∧
        ∀ x : ℝ, (∑ j ∈ Finset.range L, (σ j : ℝ) * x ^ (j + 1)) =
          signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x := by
  induction L with
  | zero => exact Or.inl (by simp)
  | succ L ih =>
    by_cases ht : σ L = 0
    · have he (x : ℝ) :
          (∑ j ∈ Finset.range (L + 1), (σ j : ℝ) * x ^ (j + 1)) =
            ∑ j ∈ Finset.range L, (σ j : ℝ) * x ^ (j + 1) := by
        rw [Finset.sum_range_succ, ht]
        simp
      rcases ih with hz | ⟨J, p, hJ, hp, heq⟩
      · exact Or.inl (fun x => (he x).trans (hz x))
      · exact Or.inr ⟨J, p, hJ, hp, fun x => (he x).trans (heq x)⟩
    · obtain ⟨p, hp, heq⟩ := exists_integerPattern_of_top (L + 1) σ
        (by omega) hσ (by simpa only [Nat.add_sub_cancel] using ht)
      exact Or.inr ⟨L + 1, p, by omega, hp, heq⟩

private abbrev integerPatternIndex (J : ℕ) :=
  Fin (4 * J + 4) × Fin (4 * J + 4) × (Fin J → Fin 3)

private def integerPatternEvent (b h J : ℕ) (i : integerPatternIndex J) : Set ℝ :=
  {x | x ∈ G ∧ 1 ≤ J ∧ integerPatternDigits i.2.2 0 ≠ 0 ∧
    |signedTruncationFunction (h * (b ^ i.1.val - b ^ i.2.1.val))
      J (J - 1) (integerPatternDigits i.2.2) x| ≤ 2 * (2 : ℝ) ^ J}

/-- Exceptional bases at a specified actual leading degree. -/
def integerLeadingBad (b h J : ℕ) : Set ℝ :=
  ⋃ i : integerPatternIndex J, integerPatternEvent b h J i

private theorem integerPatternEvent_measure (b h J : ℕ)
    (i : integerPatternIndex J) :
    volume (integerPatternEvent b h J i) ≤
      ENNReal.ofReal (80 * (1 / 5 : ℝ) ^ J) := by
  by_cases hJ : 1 ≤ J
  · by_cases htop : integerPatternDigits i.2.2 0 ≠ 0
    · have hsub : integerPatternEvent b h J i ⊆
          {x : ℝ | x ∈ G ∧
            |signedTruncationFunction (h * (b ^ i.1.val - b ^ i.2.1.val))
              J (J - 1) (integerPatternDigits i.2.2) x| ≤ 2 * (2 : ℝ) ^ J} :=
        fun _ hx => ⟨hx.1, hx.2.2.2⟩
      apply (measure_mono hsub).trans
      have hm := finiteSignedTruncation_sublevel_measure
        (h * (b ^ i.1.val - b ^ i.2.1.val)) J (integerPatternDigits i.2.2)
        (2 * (2 : ℝ) ^ J) hJ (integerPatternDigits_signed _) htop
      convert hm using 1
      congr 1
      have hp : (10 : ℝ) ^ J = 10 ^ (J - 1) * 10 := by
        nth_rw 1 [show J = (J - 1) + 1 by omega]
        rw [pow_succ]
      rw [show (1 / 5 : ℝ) = 2 / 10 by norm_num, div_pow]
      rw [hp]
      field_simp
      ring
    · have he : integerPatternEvent b h J i = ∅ := by
        ext x
        simp [integerPatternEvent, htop]
      rw [he, measure_empty]
      exact bot_le
  · have he : integerPatternEvent b h J i = ∅ := by
      ext x
      simp [integerPatternEvent, hJ]
    rw [he, measure_empty]
    exact bot_le

/-- The total exceptional measure at degree J is a polynomial times
(3/5)^J; the factor three counts the signed digits. -/
theorem integerLeadingBad_measure (b h J : ℕ) :
    volume (integerLeadingBad b h J) ≤
      ENNReal.ofReal (80 * ((4 * (J : ℝ) + 4) ^ 2) * (3 / 5 : ℝ) ^ J) := by
  calc
    volume (integerLeadingBad b h J) ≤
        ∑ i : integerPatternIndex J, volume (integerPatternEvent b h J i) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : integerPatternIndex J, ENNReal.ofReal (80 * (1 / 5 : ℝ) ^ J) :=
      Finset.sum_le_sum fun i _hi => integerPatternEvent_measure b h J i
    _ = ENNReal.ofReal (80 * ((4 * (J : ℝ) + 4) ^ 2) * (3 / 5 : ℝ) ^ J) := by
      rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul]
      congr 1
      simp only [integerPatternIndex, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [show (3 / 5 : ℝ) = 3 * (1 / 5) by ring, mul_pow]
      ring

/-- Borel--Cantelli excludes all exceptional leading degrees eventually. -/
theorem ae_eventually_integerLeadingBad (b h : ℕ) :
    ∀ᵐ x ∂volume, ∀ᶠ J : ℕ in atTop, x ∉ integerLeadingBad b h J := by
  have hs : Summable (fun J : ℕ =>
      80 * (4 * (J : ℝ) + 4) ^ 2 * (3 / 5 : ℝ) ^ J) := by
    have hgeo : Summable (fun J : ℕ => (3 / 5 : ℝ) ^ J) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hlinear : Summable (fun J : ℕ => (J : ℝ) * (3 / 5 : ℝ) ^ J) := by
      simpa only [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1
          (by norm_num : ‖(3 / 5 : ℝ)‖ < 1))
    have hquadratic : Summable (fun J : ℕ => (J : ℝ) ^ 2 * (3 / 5 : ℝ) ^ J) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
    have he : (fun J : ℕ => 80 * (4 * (J : ℝ) + 4) ^ 2 * (3 / 5 : ℝ) ^ J) =
        (fun J : ℕ => (1280 * ((J : ℝ) ^ 2 * (3 / 5 : ℝ) ^ J) +
          2560 * ((J : ℝ) * (3 / 5 : ℝ) ^ J)) + 1280 * (3 / 5 : ℝ) ^ J) := by
      funext J
      ring
    rw [he]
    exact ((hquadratic.mul_left 1280).add (hlinear.mul_left 2560)).add
      (hgeo.mul_left 1280)
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
  apply ENNReal.tsum_le_tsum
  exact integerLeadingBad_measure b h

private theorem quarterPower_le_half {B : ℝ} (hB : 4 ≤ B) :
    B ^ (1 / 4 : ℝ) ≤ B / 2 := by
  calc
    B ^ (1 / 4 : ℝ) ≤ B ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = Real.sqrt B := (Real.sqrt_eq_rpow B).symm
    _ ≤ B / 2 := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)

private theorem integerDifference_lower (b h n m : ℕ)
    (hb : 2 ≤ b) (hh : 1 ≤ h) (hmn : m < n) :
    (2 : ℝ) ^ (n - 1) ≤ (h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hpow : (b : ℝ) ^ m ≤ (b : ℝ) ^ (n - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hstep : (b : ℝ) ^ n = (b : ℝ) ^ (n - 1) * b := by
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  have hsmall : (2 : ℝ) ^ (n - 1) ≤ (b : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) hbR _
  have hp : 0 ≤ (b : ℝ) ^ (n - 1) := by positivity
  have hdiff : (b : ℝ) ^ (n - 1) ≤ (b : ℝ) ^ n - (b : ℝ) ^ m := by nlinarith
  calc
    _ ≤ (b : ℝ) ^ (n - 1) := hsmall
    _ ≤ (b : ℝ) ^ n - (b : ℝ) ^ m := hdiff
    _ ≤ (h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m) := by
      have hdnonneg : 0 ≤ (b : ℝ) ^ n - (b : ℝ) ^ m := hp.trans hdiff
      nlinarith

/-- A sublevel coincidence forces both its time index and its quarter
power threshold into bounds depending only on the actual leading degree. -/
theorem integerPattern_coincidence_bounds
    (b h n m J : ℕ) (p : Fin J → Fin 3) {x : ℝ}
    (hb : 2 ≤ b) (hh : 1 ≤ h) (hn : 4 ≤ n) (hmn : m < n)
    (hx : x ∈ G) (hJ : 1 ≤ J) (hp : integerPatternDigits p 0 ≠ 0)
    (hbad : ((h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)) ^ (1 / 4 : ℝ) ≥
      |(h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m) +
        signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x|) :
    n < 4 * J + 4 ∧
      ((h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)) ^ (1 / 4 : ℝ) ≤
        2 * (2 : ℝ) ^ J := by
  let B : ℝ := (h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)
  have hlower : (2 : ℝ) ^ (n - 1) ≤ B :=
    integerDifference_lower b h n m hb hh hmn
  have hB : 4 ≤ B := by
    have hpower : (2 : ℝ) ^ 2 ≤ 2 ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hpower
    linarith
  have hhalf := quarterPower_le_half hB
  have hzero (j : ℕ) (hj : J ≤ j) : integerPatternDigits p j = 0 := by
    simp [integerPatternDigits, not_lt.mpr hj]
  have htop := (finiteSignedTruncation_top_bounds x J (integerPatternDigits p)
    hx.1 (by omega) (integerPatternDigits_signed p) hp hzero).2
  have hxpow : x ^ J ≤ (11 : ℝ) ^ J :=
    pow_le_pow_left₀ (by linarith [hx.1]) hx.2.le _
  have htriangle : B ≤
      |B + signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x| +
        |signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x| := by
    calc
      B = |B| := (abs_of_nonneg (by linarith)).symm
      _ = |(B + signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x) -
          signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hupper : B ≤ 3 * (11 : ℝ) ^ J := by
    change |B + _| ≤ B ^ (1 / 4 : ℝ) at hbad
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 11) J]
  have hbase : (11 : ℝ) ^ J ≤ 16 ^ J :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hrewrite : (2 : ℝ) ^ (4 * J) = (16 : ℝ) ^ J := by
    rw [pow_mul]; norm_num
  have hindex : (2 : ℝ) ^ (n - 1) ≤ 2 ^ (4 * J + 2) := by
    rw [pow_add, hrewrite]
    norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) J]
  have hnat := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hindex
  refine ⟨by omega, ?_⟩
  calc
    B ^ (1 / 4 : ℝ) ≤ ((2 * (2 : ℝ) ^ J) ^ 4) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_le_rpow (by linarith) _ (by norm_num)
      rw [mul_pow, ← pow_mul, Nat.mul_comm J 4, pow_mul]
      norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) J]
    _ = 2 * (2 : ℝ) ^ J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

/-- Almost every base in (10,11) satisfies the integer-difference
separation property of Wall's item A3. -/
theorem metric_integer_separation : MetricIntegerSeparation := by
  have hgood : ∀ᵐ x ∂volume.restrict G, ∀ b h : ℕ,
      ∀ᶠ J : ℕ in atTop, x ∉ integerLeadingBad b h J := by
    apply ae_restrict_of_ae
    exact ae_all_iff.2 fun b => ae_all_iff.2 fun h => ae_eventually_integerLeadingBad b h
  filter_upwards [hgood, ae_restrict_mem (show MeasurableSet G from measurableSet_Ioo)] with x hx hxG
  intro b hb h hh
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hx b h)
  refine ⟨4 * J₀ + 4, ?_⟩
  intro n m hn hm hmn σ L hσ
  have hnlarge : 4 ≤ n := by omega
  let B : ℝ := (h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)
  have hlower : (2 : ℝ) ^ (n - 1) ≤ B := integerDifference_lower b h n m hb hh hmn
  have hB : 4 ≤ B := by
    have hp : (2 : ℝ) ^ 2 ≤ 2 ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hp
    linarith
  by_contra hfail
  have hbad : |B + ∑ j ∈ Finset.range L, (σ j : ℝ) * x ^ (j + 1)| ≤
      B ^ (1 / 4 : ℝ) := le_of_not_gt hfail
  rcases finiteSignedPolynomial_zero_or_pattern L σ hσ with hz | ⟨J, p, hJ, hp, heq⟩
  · rw [hz x, add_zero, abs_of_nonneg (by linarith)] at hbad
    have hhalf := quarterPower_le_half hB
    linarith
  · rw [heq x] at hbad
    obtain ⟨hnJ, hthreshold⟩ := integerPattern_coincidence_bounds b h n m J p
      hb hh hnlarge hmn hxG hJ hp hbad
    have hJJ₀ : J₀ ≤ J := by omega
    have hexcluded := hJ₀ J hJJ₀
    apply hexcluded
    let i : integerPatternIndex J :=
      (⟨n, hnJ⟩, ⟨m, by omega⟩, p)
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    refine ⟨hxG, hJ, hp, ?_⟩
    have hpow : b ^ m ≤ b ^ n := by gcongr; omega
    have hcast : ((h * (b ^ n - b ^ m) : ℕ) : ℝ) = B := by
      simp only [Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_pow, B]
    have hevent : signedTruncationFunction (h * (b ^ n - b ^ m))
        J (J - 1) (integerPatternDigits p) x =
        B + signedTruncationFunction 0 J (J - 1) (integerPatternDigits p) x := by
      simp only [signedTruncationFunction, Nat.cast_zero, zero_add, hcast]
    change |signedTruncationFunction (h * (b ^ n - b ^ m))
      J (J - 1) (integerPatternDigits p) x| ≤ _
    rw [hevent]
    exact hbad.trans hthreshold

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.finiteSignedTruncation_sublevel_distance
#print axioms Agafonov.Wall1949.finiteSignedTruncation_sublevel_measure

#print axioms Agafonov.Wall1949.metric_integer_separation

#print axioms Agafonov.Wall1949.integerPatternDigits_signed
#print axioms Agafonov.Wall1949.exists_integerPattern_of_top
#print axioms Agafonov.Wall1949.finiteSignedPolynomial_zero_or_pattern
#print axioms Agafonov.Wall1949.integerLeadingBad_measure
#print axioms Agafonov.Wall1949.ae_eventually_integerLeadingBad
#print axioms Agafonov.Wall1949.integerPattern_coincidence_bounds
