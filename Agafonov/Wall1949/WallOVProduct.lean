import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Finite Riesz products for Wall's Class V counterexample

The finite product density, its signed digit expansion, and the
normalized compactly supported probabilities are developed here.
This is the finite-product part of the Wall 1949 construction,
following sections B and C of the signed Riesz-product analysis.
-/
noncomputable section
namespace Agafonov.Wall1949
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Interval
abbrev PMeasure := ProbabilityMeasure ℝ
abbrev G : Set ℝ := Ioo (10 : ℝ) 11
abbrev K : Set ℝ := Icc (5 / 4 : ℝ) (7 / 4)
def char (t y : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t * y : ℝ) : ℂ))
theorem continuous_char (t : ℝ) : Continuous (char t) := by
  unfold char
  exact Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
theorem char_zero (y : ℝ) : char 0 y = 1 := by
  simp [char]
theorem char_add (s t y : ℝ) : char (s + t) y = char s y * char t y := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem norm_char_eq_one (t y : ℝ) : ‖char t y‖ = 1 := by
  unfold char
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((t * y : ℝ) : ℂ)) =
      ((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
theorem norm_char (t y : ℝ) : ‖char t y‖ = 1 := norm_char_eq_one t y
def probChar (ν : PMeasure) (t : ℝ) : ℂ :=
  ∫ y, char t y ∂(ν : Measure ℝ)
theorem norm_probChar_le_one (ν : PMeasure) (t : ℝ) : ‖probChar ν t‖ ≤ 1 := by
  unfold probChar
  calc
    ‖∫ y, char t y ∂(ν : Measure ℝ)‖ ≤ ∫ y, ‖char t y‖ ∂(ν : Measure ℝ) :=
      norm_integral_le_integral_norm _
    _ = 1 := by simp [norm_char]
theorem integrable_char (ν : PMeasure) (t : ℝ) :
    Integrable (char t) (ν : Measure ℝ) := by
  apply Integrable.of_bound (continuous_char t).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun y => by simp [norm_char])
@[simp] theorem probChar_zero (ν : PMeasure) : probChar ν 0 = 1 := by
  simp [probChar, char_zero]
def baseProb : PMeasure :=
  ⟨(2 : ℝ≥0∞) • volume.restrict K, ⟨by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Icc]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  ⟩⟩
theorem baseProb_supported : (baseProb : Measure ℝ) K = 1 := by
  change ((2 : ℝ≥0∞) • volume.restrict K) K = 1
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_self, Real.volume_Icc]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
def baseHat (t : ℝ) : ℂ := probChar baseProb t
theorem baseHat_zero : baseHat 0 = 1 := probChar_zero baseProb
theorem norm_baseHat_le_one (t : ℝ) : ‖baseHat t‖ ≤ 1 :=
  norm_probChar_le_one baseProb t
abbrev Digit := Fin 3
def digitInt (d : Digit) : ℤ := (d.val : ℤ) - 1
def isZero (d : Digit) : Prop := d.val = 1
theorem isZero_iff_eq (d : Digit) : isZero d ↔ d = (1 : Digit) := by
  constructor
  · intro h
    exact Fin.ext h
  · rintro rfl
    rfl
/-- Signed patterns, with all positions below the start exponent forced zero. -/
def patterns (J0 N : ℕ) : Finset (Fin (N+1) → Digit) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ j : Fin (N+1), j.val < J0 → isZero (σ j))
def patternFreq (β : ℝ) {N : ℕ} (σ : Fin (N+1) → Digit) : ℝ :=
  ∑ j : Fin (N+1), (digitInt (σ j) : ℝ) * β ^ j.val
def patternWeight {N : ℕ} (σ : Fin (N+1) → Digit) : ℝ := by
  classical
  exact (1/4 : ℝ) ^ (Finset.univ.filter (fun j => ¬ isZero (σ j))).card
def digitProbe (β t : ℝ) {N : ℕ} (σ : Fin (N+1) → Digit) : ℂ :=
  (patternWeight σ : ℂ) * baseHat (t + patternFreq β σ)
def topPatterns (J0 J : ℕ) : Finset (Fin (J+1) → Digit) := by
  classical
  exact (patterns J0 J).filter (fun σ => ¬ isZero (σ (Fin.last J)))
def topBlock (β : ℝ) (J0 J : ℕ) (t : ℝ) : ℂ :=
  ∑ σ ∈ topPatterns J0 J, digitProbe β t σ
def rawChar (β : ℝ) (J0 N : ℕ) (t : ℝ) : ℂ :=
  ∑ σ ∈ patterns J0 N, digitProbe β t σ
/-- Scalar Fourier limits of the finite probabilities; the limit is not
asserted to be a measure. -/
structure FourierWitness (β : ℝ) where
  μ : ℕ → PMeasure
  supported : ∀ k, (μ k : Measure ℝ) K = 1
  F : ℝ → ℂ
  tends : ∀ t, Tendsto (fun k : ℕ => probChar (μ k) t) atTop (𝓝 (F t))
/-- The individual digit-probe norms are summable, not just the grouped norms. -/
def ProductExpansion (β : ℝ) (J0 : ℕ) (W : FourierWitness β) : Prop :=
  ∃ Z : ℝ, (1/2 : ℝ) ≤ Z ∧ Z ≤ 3/2 ∧
    (∀ N : ℕ, (1/2 : ℝ) ≤ (rawChar β J0 N 0).re) ∧
    Tendsto (fun N : ℕ => (rawChar β J0 N 0).re) atTop (𝓝 Z) ∧
    (∀ N t, ((rawChar β J0 N 0).re : ℂ) * probChar (W.μ N) t =
      rawChar β J0 N t) ∧
    (∀ t : ℝ, Summable (fun J : ℕ =>
      ∑ σ ∈ topPatterns J0 J, ‖digitProbe β t σ‖)) ∧
    (∀ t : ℝ, (Z : ℂ) * W.F t =
      baseHat t + ∑' J : ℕ, topBlock β J0 J t)
private def allowedDigits {N : ℕ} (J0 : ℕ) (j : Fin (N+1)) : Finset Digit :=
  if j.val < J0 then {1} else Finset.univ
private theorem patterns_eq_pi (J0 N : ℕ) :
    patterns J0 N = Fintype.piFinset (allowedDigits J0) := by
  classical
  ext σ
  simp only [patterns, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h j
    by_cases hj : j.val < J0
    · simp [allowedDigits, hj, (isZero_iff_eq _).mp (h j hj)]
    · simp [allowedDigits, hj]
  · intro h j hj
    exact (isZero_iff_eq _).mpr (by simpa [allowedDigits, hj] using h j)
private def digitCoeff (d : Digit) : ℂ :=
  if d = 1 then 1 else 1/4
private theorem product_digitCoeff {N : ℕ} (σ : Fin (N+1) → Digit) :
    (∏ j, digitCoeff (σ j)) = (patternWeight σ : ℂ) := by
  classical
  unfold patternWeight
  push_cast
  have he : (fun j : Fin (N+1) => digitCoeff (σ j)) =
      fun j : Fin (N+1) => if ¬ isZero (σ j) then (1/4 : ℂ) else 1 := by
    funext j
    by_cases h : σ j = 1 <;> simp [digitCoeff, isZero_iff_eq, h]
  rw [he, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
def productFactor (β : ℝ) (J0 j : ℕ) (y : ℝ) : ℝ :=
  if j < J0 then 1 else 1 + (1/2) * Real.cos (2 * Real.pi * β^j * y)
theorem productFactor_bounds (β : ℝ) (J0 j : ℕ) (y : ℝ) :
    (1/2 : ℝ) ≤ productFactor β J0 j y ∧ productFactor β J0 j y ≤ 3/2 := by
  by_cases h : j < J0
  · norm_num [productFactor, h]
  · have h₁ := Real.neg_one_le_cos (2 * Real.pi * β^j * y)
    have h₂ := Real.cos_le_one (2 * Real.pi * β^j * y)
    simp only [productFactor, if_neg h]
    constructor <;> linarith
def productDensity (β : ℝ) (J0 N : ℕ) (y : ℝ) : ℝ :=
  ∏ j : Fin (N+1), productFactor β J0 j.val y
theorem continuous_productDensity (β : ℝ) (J0 N : ℕ) :
    Continuous (productDensity β J0 N) := by
  unfold productDensity
  refine continuous_finsetProd Finset.univ ?_
  intro j _
  change Continuous (fun y : ℝ =>
    if j.val < J0 then 1 else
      1 + (1/2) * Real.cos (2 * Real.pi * β^j.val * y))
  by_cases h : j.val < J0
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    fun_prop
theorem productDensity_bounds (β : ℝ) (J0 N : ℕ) (y : ℝ) :
    (1/2 : ℝ)^(N+1) ≤ productDensity β J0 N y ∧
      productDensity β J0 N y ≤ (3/2 : ℝ)^(N+1) := by
  unfold productDensity
  constructor
  · calc
      _ = ∏ _j : Fin (N+1), (1/2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun j _ => (productFactor_bounds β J0 j.val y).1)
  · calc
      _ ≤ ∏ _j : Fin (N+1), (3/2 : ℝ) :=
        Finset.prod_le_prod (fun j _ => le_trans (by norm_num)
          (productFactor_bounds β J0 j.val y).1)
          (fun j _ => (productFactor_bounds β J0 j.val y).2)
      _ = (3 : ℝ) ^ (N+1) / 2 ^ (N+1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
      _ = (3/2 : ℝ)^(N+1) := by rw [div_pow]
private theorem active_factor (β y : ℝ) (J0 j : ℕ) (h : J0 ≤ j) :
    (productFactor β J0 j y : ℂ) =
      1 + (1/4 : ℂ) * char (-β^j) y + (1/4 : ℂ) * char (β^j) y := by
  let z : ℝ := 2 * Real.pi * β^j * y
  have hp : char (β^j) y = Complex.exp ((z : ℂ) * Complex.I) := by
    unfold char z
    congr 1
    push_cast
    ring
  have hn : char (-β^j) y = Complex.exp (-(z : ℂ) * Complex.I) := by
    unfold char z
    congr 1
    push_cast
    ring
  rw [hp, hn]
  have hf : productFactor β J0 j y = 1 + (1/2)*Real.cos z := by
    simp [productFactor, Nat.not_lt_of_ge h, z]
  rw [hf]
  push_cast
  rw [Complex.cos]
  ring
private theorem factor_eq_digit_sum (β y : ℝ) {N : ℕ} (J0 : ℕ) (j : Fin (N+1)) :
    (productFactor β J0 j.val y : ℂ) =
      ∑ d ∈ allowedDigits J0 j, digitCoeff d * char ((digitInt d : ℝ) * β^j.val) y := by
  classical
  by_cases h : j.val < J0
  · simp [productFactor, allowedDigits, h, digitCoeff, digitInt, char_zero]
  · rw [active_factor β y J0 j.val (Nat.le_of_not_gt h)]
    simp only [allowedDigits, if_neg h, Fin.sum_univ_three]
    have hneq : (2 : Digit) ≠ 1 := by decide
    simp [digitCoeff, digitInt, char_zero, hneq]
    exact add_comm _ _
private theorem prod_chars {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ) :
    (∏ j ∈ s, char (f j) y) = char (∑ j ∈ s, f j) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [char_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, char_add]
theorem productDensity_mul_char (β t y : ℝ) (J0 N : ℕ) :
    (productDensity β J0 N y : ℂ) * char t y =
      ∑ σ ∈ patterns J0 N, (patternWeight σ : ℂ) * char (t + patternFreq β σ) y := by
  classical
  unfold productDensity
  push_cast
  simp_rw [factor_eq_digit_sum]
  rw [Finset.prod_univ_sum, ← patterns_eq_pi, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.prod_mul_distrib, product_digitCoeff, prod_chars, mul_assoc]
  unfold patternFreq
  rw [add_comm t, char_add]
/-- The finite sign expansion is exact at the level of all Fourier probes. -/
theorem integral_productDensity_char (β t : ℝ) (J0 N : ℕ) :
    (∫ y, (productDensity β J0 N y : ℂ) * char t y ∂(baseProb : Measure ℝ)) =
      rawChar β J0 N t := by
  simp_rw [productDensity_mul_char]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, rawChar, digitProbe, baseHat, probChar]
  · intro σ _
    exact (integrable_char baseProb _).const_mul _
private theorem productDensity_succ (β : ℝ) (J0 N : ℕ) (y : ℝ) :
    productDensity β J0 (N+1) y =
      productDensity β J0 N y * productFactor β J0 (N+1) y := by
  unfold productDensity
  rw [Fin.prod_univ_castSucc]
  rfl
/-- Exact adding-the-last-digit recurrence. It may also be derived by
padding a pattern with its last digit. -/
theorem rawChar_succ_of_le (β t : ℝ) (J0 N : ℕ) (h : J0 ≤ N + 1) :
    rawChar β J0 (N + 1) t = rawChar β J0 N t +
      (1/4 : ℂ) * rawChar β J0 N (t - β ^ (N+1)) +
      (1/4 : ℂ) * rawChar β J0 N (t + β ^ (N+1)) := by
  let M := (baseProb : Measure ℝ)
  let f (s y : ℝ) := (productDensity β J0 N y : ℂ) * char s y
  have hInt (s : ℝ) : Integrable (f s) M := by
    have hcont : Continuous (f s) :=
      (Complex.continuous_ofReal.comp (continuous_productDensity β J0 N)).mul
        (continuous_char s)
    apply Integrable.of_bound hcont.aestronglyMeasurable ((3/2 : ℝ)^(N+1))
    refine Filter.Eventually.of_forall fun y => ?_
    have hh := productDensity_bounds β J0 N y
    have hn : 0 ≤ productDensity β J0 N y :=
      (by positivity : 0 ≤ (1/2 : ℝ)^(N+1)).trans hh.1
    have hnormD : ‖(productDensity β J0 N y : ℂ)‖ =
        productDensity β J0 N y := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      ‖f s y‖ = ‖(productDensity β J0 N y : ℂ)‖ * ‖char s y‖ := by
        simp [f]
      _ = productDensity β J0 N y := by rw [hnormD, norm_char, mul_one]
      _ ≤ (3/2 : ℝ)^(N+1) := hh.2
  have hprobe (s : ℝ) :
      (∫ y, f s y ∂M) = rawChar β J0 N s := by
    simpa [f, M] using integral_productDensity_char β s J0 N
  have hpoint (y : ℝ) :
      (productDensity β J0 (N+1) y : ℂ) * char t y =
        (f t y + (1/4 : ℂ) * f (t-β^(N+1)) y) +
          (1/4 : ℂ) * f (t+β^(N+1)) y := by
    rw [productDensity_succ, Complex.ofReal_mul]
    rw [active_factor β y J0 (N+1) h]
    unfold f
    rw [sub_eq_add_neg, char_add, char_add]
    ring
  have hsum :
      (∫ y, (f t y + (1/4 : ℂ) * f (t-β^(N+1)) y) +
        (1/4 : ℂ) * f (t+β^(N+1)) y ∂M) =
        (∫ y, f t y ∂M) +
          (1/4 : ℂ) * (∫ y, f (t-β^(N+1)) y ∂M) +
          (1/4 : ℂ) * (∫ y, f (t+β^(N+1)) y ∂M) := by
    let g₁ : ℝ → ℂ := f t
    let g₂ : ℝ → ℂ := fun y => (1/4 : ℂ) * f (t-β^(N+1)) y
    let g₃ : ℝ → ℂ := fun y => (1/4 : ℂ) * f (t+β^(N+1)) y
    have hg₁ : Integrable g₁ M := hInt t
    have hg₂ : Integrable g₂ M :=
      (hInt (t-β^(N+1))).const_mul (1/4 : ℂ)
    have hg₃ : Integrable g₃ M :=
      (hInt (t+β^(N+1))).const_mul (1/4 : ℂ)
    change (∫ y, (g₁ y + g₂ y) + g₃ y ∂M) = _
    calc
      _ = (∫ y, g₁ y + g₂ y ∂M) + ∫ y, g₃ y ∂M :=
        integral_add (hg₁.add hg₂) hg₃
      _ = (∫ y, g₁ y ∂M) + ∫ y, g₂ y ∂M + ∫ y, g₃ y ∂M := by
        rw [integral_add hg₁ hg₂]
      _ = (∫ y, f t y ∂M) +
          (1/4 : ℂ) * (∫ y, f (t-β^(N+1)) y ∂M) +
          (1/4 : ℂ) * (∫ y, f (t+β^(N+1)) y ∂M) := by
        change (∫ y, f t y ∂M) +
          (∫ y, (1/4 : ℂ) * f (t-β^(N+1)) y ∂M) +
          (∫ y, (1/4 : ℂ) * f (t+β^(N+1)) y ∂M) = _
        rw [integral_const_mul, integral_const_mul]
  calc
    rawChar β J0 (N+1) t =
        ∫ y, (productDensity β J0 (N+1) y : ℂ) * char t y ∂M :=
      (integral_productDensity_char β t J0 (N+1)).symm
    _ = ∫ y, (f t y + (1/4 : ℂ) * f (t-β^(N+1)) y) +
          (1/4 : ℂ) * f (t+β^(N+1)) y ∂M := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
    _ = _ := hsum
    _ = _ := by rw [hprobe t, hprobe (t-β^(N+1)), hprobe (t+β^(N+1))]
/-- Finite products as nonnormalized measures. Normalization uses their
own total mass, not the limiting mass. -/
def productMeasure (β : ℝ) (J0 N : ℕ) : Measure ℝ :=
  (baseProb : Measure ℝ).withDensity (fun y => ENNReal.ofReal (productDensity β J0 N y))
theorem productMeasure_supported (β : ℝ) (J0 N : ℕ) :
    productMeasure β J0 N K = productMeasure β J0 N Set.univ := by
  unfold productMeasure
  rw [withDensity_apply _ measurableSet_Icc, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have h : (baseProb : Measure ℝ).restrict K = (baseProb : Measure ℝ) := by
    change ((2 : ℝ≥0∞) • volume.restrict K).restrict K =
      (2 : ℝ≥0∞) • volume.restrict K
    rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  rw [h]
abbrev productMass (β : ℝ) (J0 N : ℕ) : ℝ≥0∞ :=
  productMeasure β J0 N Set.univ
theorem productMass_bounds (β : ℝ) (J0 N : ℕ) :
    ENNReal.ofReal ((1/2 : ℝ)^(N+1)) ≤ productMass β J0 N ∧
      productMass β J0 N ≤ ENNReal.ofReal ((3/2 : ℝ)^(N+1)) := by
  unfold productMass productMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  constructor
  · calc
      _ = ∫⁻ _y, ENNReal.ofReal ((1/2 : ℝ)^(N+1)) ∂(baseProb : Measure ℝ) := by simp
      _ ≤ _ := lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
        (productDensity_bounds β J0 N y).1)
  · calc
      _ ≤ ∫⁻ _y, ENNReal.ofReal ((3/2 : ℝ)^(N+1)) ∂(baseProb : Measure ℝ) :=
        lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (productDensity_bounds β J0 N y).2)
      _ = _ := by simp
theorem productMass_ne_zero (β : ℝ) (J0 N : ℕ) : productMass β J0 N ≠ 0 := by
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
    (productMass_bounds β J0 N).1)
theorem productMass_ne_top (β : ℝ) (J0 N : ℕ) : productMass β J0 N ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (productMass_bounds β J0 N).2 ENNReal.ofReal_lt_top)
def productProb (β : ℝ) (J0 N : ℕ) : PMeasure :=
  ⟨(productMass β J0 N)⁻¹ • productMeasure β J0 N,
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (productMass_ne_zero β J0 N) (productMass_ne_top β J0 N)
    ⟩⟩
theorem productProb_supported (β : ℝ) (J0 N : ℕ) :
    (productProb β J0 N : Measure ℝ) K = 1 := by
  change ((productMass β J0 N)⁻¹ • productMeasure β J0 N) K = _
  rw [Measure.smul_apply, smul_eq_mul, productMeasure_supported]
  exact ENNReal.inv_mul_cancel (productMass_ne_zero β J0 N) (productMass_ne_top β J0 N)
theorem integral_productMeasure_char (β t : ℝ) (J0 N : ℕ) :
    (∫ y, char t y ∂(productMeasure β J0 N)) = rawChar β J0 N t := by
  unfold productMeasure
  calc
    _ = ∫ y, (ENNReal.ofReal (productDensity β J0 N y)).toReal • char t y
        ∂(baseProb : Measure ℝ) :=
      integral_withDensity_eq_integral_toReal_smul
        (ENNReal.continuous_ofReal.comp (continuous_productDensity β J0 N)).measurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (char t)
    _ = rawChar β J0 N t := by
      rw [← integral_productDensity_char]
      congr 1
      funext y
      rw [ENNReal.toReal_ofReal ((by positivity : 0 ≤ (1/2 : ℝ)^(N+1)).trans
        (productDensity_bounds β J0 N y).1), Complex.real_smul]
theorem rawChar_mass (β : ℝ) (J0 N : ℕ) :
    (rawChar β J0 N 0).re = (productMass β J0 N).toReal := by
  rw [← integral_productMeasure_char, show char 0 = (fun _ : ℝ => (1 : ℂ)) from
    funext char_zero, integral_const, Measure.real, Complex.real_smul]
  simp
theorem productProb_char_normalization (β : ℝ) (J0 N : ℕ) (t : ℝ) :
    ((rawChar β J0 N 0).re : ℂ) * probChar (productProb β J0 N) t =
      rawChar β J0 N t := by
  rw [rawChar_mass, probChar]
  change _ * (∫ y, char t y ∂((productMass β J0 N)⁻¹ • productMeasure β J0 N)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, integral_productMeasure_char]
  have hm : (productMass β J0 N).toReal ≠ 0 :=
    (ENNReal.toReal_pos (productMass_ne_zero β J0 N) (productMass_ne_top β J0 N)).ne'
  push_cast
  field_simp [hm]
/-- Package the supplied positive masses, normalization identity and
summable Fourier estimates into the requested scalar-limit witness. -/
theorem productExpansion_of_limits (β : ℝ) (J0 : ℕ) (μ : ℕ → PMeasure)
    (hsupp : ∀ k, (μ k : Measure ℝ) K = 1) (Z : ℝ)
    (hZ : (1/2 : ℝ) ≤ Z) (hZ' : Z ≤ 3/2)
    (hlower : ∀ N : ℕ, (1/2 : ℝ) ≤ (rawChar β J0 N 0).re)
    (hmass : Tendsto (fun N : ℕ => (rawChar β J0 N 0).re) atTop (𝓝 Z))
    (hnorm : ∀ N t, ((rawChar β J0 N 0).re : ℂ) * probChar (μ N) t =
      rawChar β J0 N t)
    (habs : ∀ t : ℝ, Summable (fun J : ℕ =>
      ∑ σ ∈ topPatterns J0 J, ‖digitProbe β t σ‖))
    (hseries : ∀ t : ℝ, Tendsto (fun N : ℕ => rawChar β J0 N t) atTop
      (𝓝 (baseHat t + ∑' J : ℕ, topBlock β J0 J t))) :
    ∃ W : FourierWitness β, ProductExpansion β J0 W := by
  let f (t : ℝ) : ℂ := (baseHat t + ∑' J : ℕ, topBlock β J0 J t) / (Z : ℂ)
  have hZnz : (Z : ℂ) ≠ 0 := by exact_mod_cast (show Z ≠ 0 by linarith)
  have hlim (t : ℝ) : Tendsto (fun N : ℕ => probChar (μ N) t) atTop (𝓝 (f t)) := by
    have hmC : Tendsto (fun N : ℕ => ((rawChar β J0 N 0).re : ℂ)) atTop (𝓝 (Z : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hmass
    have hd := (hseries t).div hmC hZnz
    apply hd.congr'
    filter_upwards [] with N
    change rawChar β J0 N t / ((rawChar β J0 N 0).re : ℂ) =
      probChar (μ N) t
    have hn : ((rawChar β J0 N 0).re : ℂ) ≠ 0 := by
      exact_mod_cast (show (rawChar β J0 N 0).re ≠ 0 by have := hlower N; linarith)
    rw [← hnorm N t]
    field_simp [hn]
  refine ⟨⟨μ, hsupp, f, hlim⟩, Z, hZ, hZ', hlower, hmass, hnorm, habs, ?_⟩
  intro t
  dsimp [f]
  field_simp
end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.continuous_char
#print axioms Agafonov.Wall1949.char_zero
#print axioms Agafonov.Wall1949.char_add
#print axioms Agafonov.Wall1949.norm_char_eq_one
#print axioms Agafonov.Wall1949.norm_char
#print axioms Agafonov.Wall1949.norm_probChar_le_one
#print axioms Agafonov.Wall1949.integrable_char
#print axioms Agafonov.Wall1949.probChar_zero
#print axioms Agafonov.Wall1949.baseProb_supported
#print axioms Agafonov.Wall1949.baseHat_zero
#print axioms Agafonov.Wall1949.norm_baseHat_le_one
#print axioms Agafonov.Wall1949.isZero_iff_eq
#print axioms Agafonov.Wall1949.productFactor_bounds
#print axioms Agafonov.Wall1949.continuous_productDensity
#print axioms Agafonov.Wall1949.productDensity_bounds
#print axioms Agafonov.Wall1949.productDensity_mul_char
#print axioms Agafonov.Wall1949.integral_productDensity_char
#print axioms Agafonov.Wall1949.rawChar_succ_of_le
#print axioms Agafonov.Wall1949.productMeasure_supported
#print axioms Agafonov.Wall1949.productMass_bounds
#print axioms Agafonov.Wall1949.productMass_ne_zero
#print axioms Agafonov.Wall1949.productMass_ne_top
#print axioms Agafonov.Wall1949.productProb_supported
#print axioms Agafonov.Wall1949.integral_productMeasure_char
#print axioms Agafonov.Wall1949.rawChar_mass
#print axioms Agafonov.Wall1949.productProb_char_normalization
#print axioms Agafonov.Wall1949.productExpansion_of_limits
