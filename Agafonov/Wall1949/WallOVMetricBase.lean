module
public import Agafonov.Wall1949.WallOVMetricStatements
public import Agafonov.Wall1949.WallOVMetricBasePhase
public import Agafonov.Wall1949.WallOVSquare
public import Agafonov.Wall1949.WallFourierConverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Metric distribution of powers in Wall's interval

The oscillatory integral estimate from Wall (1949), Section 2, item A1,
bounds every off-diagonal correlation. The uncentered second moment is
linear in the prefix length, and the square-subsequence concentration
theorem together with the Weyl converse gives the almost-everywhere result.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate Interval

namespace Agafonov.Wall1949

private def metricObservable (h : ℤ) (j : ℕ) (β : ℝ) : ℂ :=
  char ((h : ℝ) * β ^ j) 1

private def metricCrossBlock (h : ℤ) (j : ℕ) (β : ℝ) : ℝ :=
  (∑ i ∈ Finset.range j,
    metricObservable h (i + 1) β * conj (metricObservable h (j + 1) β)).re

private theorem char_conj (t y : ℝ) :
    conj (char t y) = char (-t) y := by
  have hunit : conj (char t y) * char t y = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_char_eq_one]
    norm_num
  have hprod : char t y * char (-t) y = 1 := by
    rw [← char_add, add_neg_cancel, char_zero]
  calc
    conj (char t y) = conj (char t y) * (char t y * char (-t) y) := by
      rw [hprod]
      ring
    _ = (conj (char t y) * char t y) * char (-t) y := by ring
    _ = char (-t) y := by rw [hunit]; simp

private theorem metricPair_eq_osc
    (h : ℤ) (i j : ℕ) (β : ℝ) :
    metricObservable h (i + 1) β *
        conj (metricObservable h (j + 1) β) =
      metricOsc (-h) (j + 1) (i + 1) β := by
  calc
    metricObservable h (i + 1) β *
        conj (metricObservable h (j + 1) β) =
        char ((h : ℝ) * β ^ (i + 1)) 1 *
          conj (char ((h : ℝ) * β ^ (j + 1)) 1) := by rfl
    _ = char ((h : ℝ) * β ^ (i + 1)) 1 *
          char (-((h : ℝ) * β ^ (j + 1))) 1 := by rw [char_conj]
    _ = char ((h : ℝ) * β ^ (i + 1) +
          -((h : ℝ) * β ^ (j + 1))) 1 := by rw [← char_add]
    _ = metricOsc (-h) (j + 1) (i + 1) β := by
      rw [metricOsc_eq_char]
      congr 1
      push_cast
      ring

private theorem metricPair_interval_bound
    (h : ℤ) (hh : h ≠ 0) (i j : ℕ) (hij : i < j) :
    ‖∫ t in (10 : ℝ)..11,
        metricObservable h (i + 1) t *
          conj (metricObservable h (j + 1) t)‖ ≤
      1 / (10 : ℝ) ^ j := by
  have hfun :
      (fun t => metricObservable h (i + 1) t *
        conj (metricObservable h (j + 1) t)) =
      (fun t => metricOsc (-h) (j + 1) (i + 1) t) := by
    funext t
    exact metricPair_eq_osc h i j t
  rw [hfun]
  simpa using
    metricOsc_integral_bound (-h) (by omega)
      (n := j + 1) (m := i + 1) (by omega) (by omega)

@[fun_prop] private theorem metricObservable_continuous (h : ℤ) (j : ℕ) :
    Continuous (metricObservable h j) := by
  unfold metricObservable char
  fun_prop

private theorem metricCrossBlock_continuous (h : ℤ) (j : ℕ) :
    Continuous (metricCrossBlock h j) := by
  unfold metricCrossBlock metricObservable char
  fun_prop

private theorem metricNat_le_ten_pow (j : ℕ) :
    (j : ℝ) ≤ (10 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hone : (1 : ℝ) ≤ (10 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc
      ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by simp
      _ ≤ (10 : ℝ) ^ j + (10 : ℝ) ^ j := by nlinarith
      _ ≤ 10 * (10 : ℝ) ^ j := by nlinarith
      _ = (10 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

private theorem metricCrossBlock_integral_le_one
    (h : ℤ) (hh : h ≠ 0) (j : ℕ) :
    ∫ t in (10 : ℝ)..11, metricCrossBlock h j t ≤ 1 := by
  let p : ℕ → ℝ → ℂ := fun i t =>
    metricObservable h (i + 1) t * conj (metricObservable h (j + 1) t)
  have hpCont (i : ℕ) : Continuous (p i) := by
    dsimp [p]
    fun_prop
  have hpInt (i : ℕ) : IntervalIntegrable (p i) volume 10 11 :=
    (hpCont i).intervalIntegrable 10 11
  have hpSumCont :
      Continuous (fun t => ∑ i ∈ Finset.range j, p i t) := by
    unfold p
    fun_prop
  have hpSumInt :
      IntervalIntegrable
        (fun t => ∑ i ∈ Finset.range j, p i t) volume 10 11 :=
    hpSumCont.intervalIntegrable 10 11
  have hrepr :
      ∫ t in (10 : ℝ)..11, metricCrossBlock h j t =
        ∑ i ∈ Finset.range j,
          (∫ t in (10 : ℝ)..11, p i t).re := by
    change ∫ t in (10 : ℝ)..11,
        (∑ i ∈ Finset.range j, p i t).re = _
    calc
      _ = (∫ t in (10 : ℝ)..11,
          ∑ i ∈ Finset.range j, p i t).re :=
        Complex.reCLM.intervalIntegral_comp_comm hpSumInt
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun i hi => hpInt i)]
        change Complex.reCLM
          (∑ i ∈ Finset.range j, ∫ t in (10 : ℝ)..11, p i t) = _
        rw [map_sum]
        simp only [Complex.reCLM_apply]
  rw [hrepr]
  have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
      (∫ t in (10 : ℝ)..11, p i t).re ≤
        1 / (10 : ℝ) ^ j := by
    have hpair := metricPair_interval_bound h hh i j (Finset.mem_range.mp hi)
    exact le_trans (le_abs_self _)
      (le_trans (Complex.abs_re_le_norm _) hpair)
  calc
    _ ≤ ∑ _i ∈ Finset.range j, 1 / (10 : ℝ) ^ j :=
      Finset.sum_le_sum (fun i hi => hterm i hi)
    _ = (j : ℝ) / (10 : ℝ) ^ j := by simp [div_eq_mul_inv]
    _ ≤ 1 := by
      apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 10) j)).2
      simpa only [one_mul] using metricNat_le_ten_pow j

private theorem metricEnergy_identity
    (h : ℤ) (N : ℕ) (β : ℝ) :
    ‖∑ j ∈ Finset.range N, metricObservable h (j + 1) β‖ ^ 2 =
      (N : ℝ) + 2 * ∑ j ∈ Finset.range N, metricCrossBlock h j β := by
  induction N with
  | zero => simp [metricCrossBlock]
  | succ N ih =>
    let S : ℂ := ∑ j ∈ Finset.range N, metricObservable h (j + 1) β
    let z : ℂ := metricObservable h (N + 1) β
    have hsum :
        (∑ j ∈ Finset.range (N + 1), metricObservable h (j + 1) β) =
          S + z := by
      simp [S, z, Finset.sum_range_succ]
    have ih' :
        Complex.normSq (∑ j ∈ Finset.range N, metricObservable h (j + 1) β) =
          (N : ℝ) + 2 * ∑ j ∈ Finset.range N, metricCrossBlock h j β := by
      rw [Complex.normSq_eq_norm_sq]
      exact ih
    have hz : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      simp [z, metricObservable, norm_char_eq_one]
    have hcross :
        S * conj z =
          ∑ i ∈ Finset.range N,
            metricObservable h (i + 1) β * conj z := by
      dsimp [S]
      rw [Finset.sum_mul]
    rw [hsum]
    calc
      ‖S + z‖ ^ 2 = Complex.normSq (S + z) :=
        (Complex.normSq_eq_norm_sq _).symm
      _ = Complex.normSq S + Complex.normSq z + 2 * (S * conj z).re :=
        RCLike.normSq_add S z
      _ = (N : ℝ) + 1 +
          2 * (∑ j ∈ Finset.range N, metricCrossBlock h j β +
            metricCrossBlock h N β) := by
        rw [ih', hz, hcross]
        simp only [metricCrossBlock, z]
        ring
      _ = (N + 1 : ℕ) + 2 *
          ∑ j ∈ Finset.range (N + 1), metricCrossBlock h j β := by
        rw [Finset.sum_range_succ]
        push_cast
        ring

private theorem metricEnergy_integral_bound
    (h : ℤ) (hh : h ≠ 0) (N : ℕ) :
    ∫ t in (10 : ℝ)..11,
      ‖∑ j ∈ Finset.range N, metricObservable h (j + 1) t‖ ^ 2 ≤
        3 * (N : ℝ) := by
  have hpoint :
      EqOn
        (fun t => ‖∑ j ∈ Finset.range N, metricObservable h (j + 1) t‖ ^ 2)
        (fun t => (N : ℝ) +
          2 * ∑ j ∈ Finset.range N, metricCrossBlock h j t)
        (uIcc (10 : ℝ) 11) := by
    intro t _ht
    exact metricEnergy_identity h N t
  have hconstInt : IntervalIntegrable (fun _ : ℝ => (N : ℝ)) volume 10 11 :=
    intervalIntegrable_const
  have hscaledCont :
      Continuous (fun t => (2 : ℝ) *
        ∑ j ∈ Finset.range N, metricCrossBlock h j t) := by
    unfold metricCrossBlock metricObservable char
    fun_prop
  have hscaledInt : IntervalIntegrable
      (fun t => (2 : ℝ) * ∑ j ∈ Finset.range N, metricCrossBlock h j t)
      volume 10 11 := hscaledCont.intervalIntegrable 10 11
  have hblockInt (j : ℕ) :
      IntervalIntegrable (metricCrossBlock h j) volume 10 11 :=
    (metricCrossBlock_continuous h j).intervalIntegrable 10 11
  have hcalc :
      ∫ t in (10 : ℝ)..11,
        ‖∑ j ∈ Finset.range N, metricObservable h (j + 1) t‖ ^ 2 =
        (N : ℝ) + 2 * ∑ j ∈ Finset.range N,
          ∫ t in (10 : ℝ)..11, metricCrossBlock h j t := by
    rw [intervalIntegral.integral_congr hpoint,
      intervalIntegral.integral_add hconstInt hscaledInt,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j hj => hblockInt j)]
    norm_num
  have hsum :
      ∑ j ∈ Finset.range N,
        ∫ t in (10 : ℝ)..11, metricCrossBlock h j t ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _hj => metricCrossBlock_integral_le_one h hh j)
      _ = (N : ℝ) := by simp
  rw [hcalc]
  nlinarith

private theorem metric_integral_restrict_G_eq_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂(volume.restrict G) =
      ∫ t in (10 : ℝ)..11, f t ∂volume := by
  calc
    ∫ t, f t ∂(volume.restrict G) =
        ∫ t in Ioo (10 : ℝ) 11, f t ∂volume := rfl
    _ = ∫ t in Ioc (10 : ℝ) 11, f t ∂volume :=
      (integral_Ioc_eq_integral_Ioo (μ := volume) (f := f) (x := 10) (y := 11)).symm
    _ = ∫ t in (10 : ℝ)..11, f t ∂volume := by
      symm
      exact intervalIntegral.integral_of_le
        (μ := volume) (f := f) (a := 10) (b := 11) (by norm_num)

private theorem metric_second_moment_bound
    (h : ℤ) (hh : h ≠ 0) (N : ℕ) :
    ∫ β, ‖∑ j ∈ Finset.range N, metricObservable h (j + 1) β‖ ^ 2
      ∂(volume.restrict G) ≤ 3 * (N : ℝ) := by
  rw [metric_integral_restrict_G_eq_interval]
  exact metricEnergy_integral_bound h hh N

private theorem metricBase_isProbability :
    IsProbabilityMeasure (volume.restrict G) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num [G]

/-- The powers of beta are uniformly distributed modulo one for almost
every beta in (10, 11). Wall (1949), Section 2, item A1. -/
theorem metric_base_powers : MetricBasePowers := by
  let μ : Measure ℝ := volume.restrict G
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact metricBase_isProbability
  let : IsProbabilityMeasure μ := hμ
  have hEach (h : ℤ) :
      ∀ᵐ β ∂μ, h ≠ 0 →
        Tendsto
          (fun N : ℕ =>
            wallWeylSum (fun n : ℕ => β ^ n) h N / (N : ℂ))
          atTop (nhds 0) := by
    by_cases hh : h = 0
    · filter_upwards with β
      intro hne
      exact (hne hh).elim
    · have hX : ∀ j, Measurable (metricObservable h j) := by
        intro j
        exact (metricObservable_continuous h j).measurable
      have hM : ∀ᵐ β ∂μ, ∀ j, ‖metricObservable h j β‖ ≤ 1 := by
        filter_upwards with β
        intro j
        simp [metricObservable, norm_char_eq_one]
      have hC :
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ N : ℕ,
              ∫ β, ‖∑ j ∈ Finset.range N,
                metricObservable h (j + 1) β‖ ^ 2 ∂μ ≤ C * N := by
        refine ⟨3, by norm_num, ?_⟩
        intro N
        simpa [μ] using metric_second_moment_bound h hh N
      have hAvg :=
        ae_tendsto_average_of_uncentered_second_moment μ
          (metricObservable h) hX 1 hM hC
      filter_upwards [hAvg] with β hAvg
      intro _hh
      have hsumEq (N : ℕ) :
          (∑ j ∈ Finset.range N, metricObservable h (j + 1) β) =
            wallWeylSum (fun n : ℕ => β ^ n) h N := by
        unfold metricObservable wallWeylSum
        apply Finset.sum_congr rfl
        intro j _hj
        simp [char]
        ring_nf
      have hfun :
          (fun N : ℕ =>
            (∑ j ∈ Finset.range N, metricObservable h (j + 1) β) /
              (N : ℂ)) =
          (fun N : ℕ =>
            wallWeylSum (fun n : ℕ => β ^ n) h N / (N : ℂ)) := by
        funext N
        rw [hsumEq N]
      rw [hfun] at hAvg
      exact hAvg
  have hAll :
      ∀ᵐ β ∂μ, ∀ h : ℤ, h ≠ 0 →
        Tendsto
          (fun N : ℕ =>
            wallWeylSum (fun n : ℕ => β ^ n) h N / (N : ℂ))
          atTop (nhds 0) :=
    ae_all_iff.2 hEach
  have hUD : ∀ᵐ β ∂μ, WallUD (fun n : ℕ => β ^ n) := by
    filter_upwards [hAll] with β hβ
    exact wallUD_of_weyl (fun n : ℕ => β ^ n) hβ
  change ∀ᵐ β ∂(volume.restrict G), WallUD (fun n : ℕ => β ^ n)
  exact hUD

end Agafonov.Wall1949
