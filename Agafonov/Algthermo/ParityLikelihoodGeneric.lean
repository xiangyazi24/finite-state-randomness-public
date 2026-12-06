module
public import Agafonov.Algthermo.ParityLikelihoodContraction
public import Agafonov.AlmostSureConcentration
public import Agafonov.StreamBlockCounts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

/-!
# Almost-sure sliding cylinder frequencies

Summable cylinder covariances bound the variance linearly.
Square cutoffs and monotonicity give convergence at all cutoffs.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

def parityLikelihoodIndicator (w : ParityLikelihoodWord)
    (x : ParityLikelihoodTape) : ℝ :=
  if prefixList x w.length = w then 1 else 0

def parityLikelihoodCentered (μ : Measure ParityLikelihoodTape)
    (w : ParityLikelihoodWord) (i : ℕ) (x : ParityLikelihoodTape) : ℝ :=
  parityLikelihoodIndicator w (tapeShift i x) - cylinderProbability μ w

def parityLikelihoodVariance (μ : Measure ParityLikelihoodTape)
    (w : ParityLikelihoodWord) (n : ℕ) : ℝ :=
  ∫ x, ((blockCount x w n : ℝ) - (n : ℝ)*cylinderProbability μ w)^2 ∂μ

def parityLikelihoodCovBound (ρ : ℝ) (r i j : ℕ) : ℝ :=
  if max i j - min i j < r then 1
  else 2 * ρ^(max i j - min i j - r)

def parityLikelihoodVarianceConstant (ρ : ℝ) (r : ℕ) : ℝ :=
  2*((r : ℝ)+1) + 4/(1-ρ)

theorem parityLikelihood_cylinder_bounds
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) :
    0 ≤ cylinderProbability μ w ∧ cylinderProbability μ w ≤ 1 := by
  change 0 ≤ μ.real (parityCylinder w) ∧ μ.real (parityCylinder w) ≤ 1
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem parityLikelihood_indicator_eq (w : ParityLikelihoodWord) :
    parityLikelihoodIndicator w =
      (parityCylinder w).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext x
  by_cases h : prefixList x w.length = w <;>
    simp [parityLikelihoodIndicator, parityCylinder, Set.indicator, h]

theorem parityLikelihood_indicator_measurable (w : ParityLikelihoodWord) :
    Measurable (parityLikelihoodIndicator w) := by
  rw [parityLikelihood_indicator_eq]
  exact measurable_const.indicator (measurableSet_parityCylinder w)

private theorem parityLikelihood_integral_shift
    (μ : Measure ParityLikelihoodTape)
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (i : ℕ) (f : ParityLikelihoodTape → ℝ) (hf : Measurable f) :
    (∫ x, f (tapeShift i x) ∂μ) = ∫ x, f x ∂μ := by
  have hs := parityLikelihood_shift_preserving μ hshift i
  have hm : AEStronglyMeasurable f (Measure.map (tapeShift i) μ) :=
    hf.stronglyMeasurable.aestronglyMeasurable
  have H := integral_map hs.measurable.aemeasurable hm
  rw [hs.map_eq] at H
  exact H.symm

theorem parityLikelihood_indicator_mean
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord)
    (hshift : MeasurePreserving (tapeShift 1) μ μ) (i : ℕ) :
    (∫ x, parityLikelihoodIndicator w (tapeShift i x) ∂μ) =
      cylinderProbability μ w := by
  rw [parityLikelihood_integral_shift μ hshift i _
    (parityLikelihood_indicator_measurable w), parityLikelihood_indicator_eq]
  exact integral_indicator_one (measurableSet_parityCylinder w)

theorem parityLikelihood_indicator_pair_mean
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord)
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (i j : ℕ) (hij : i ≤ j) :
    (∫ x, parityLikelihoodIndicator w (tapeShift i x) *
        parityLikelihoodIndicator w (tapeShift j x) ∂μ) =
      (μ (parityCylinder w ∩ tapeShift (j-i) ⁻¹' parityCylinder w)).toReal := by
  classical
  let E := parityCylinder w ∩ tapeShift (j-i) ⁻¹' parityCylinder w
  let f : ParityLikelihoodTape → ℝ := E.indicator (fun _ => 1)
  have hE : MeasurableSet E :=
    (measurableSet_parityCylinder w).inter
      ((parityLikelihood_shift_measurable (j-i)) (measurableSet_parityCylinder w))
  have hf : Measurable f := measurable_const.indicator hE
  have hcomp (x : ParityLikelihoodTape) :
      tapeShift (j-i) (tapeShift i x) = tapeShift j x := by
    funext a
    change x (i+(j-i+a)) = x (j+a)
    rw [← Nat.add_assoc, Nat.add_sub_of_le hij]
  calc
    _ = ∫ x, f (tapeShift i x) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all μ
      intro x
      by_cases ha : prefixList (tapeShift i x) w.length = w <;>
        by_cases hb : prefixList (tapeShift j x) w.length = w <;>
        simp [f, E, parityCylinder, parityLikelihoodIndicator,
          hcomp x, ha, hb]
    _ = ∫ x, f x ∂μ := parityLikelihood_integral_shift μ hshift i f hf
    _ = _ := integral_indicator_one hE

private theorem parityLikelihood_abs_integrable
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (f : ParityLikelihoodTape → ℝ) (hf : Measurable f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) : Integrable f μ := by
  apply (integrable_const (μ := μ) M).mono'
    hf.stronglyMeasurable.aestronglyMeasurable
  exact ae_of_all μ (fun x => by simpa only [Real.norm_eq_abs] using hM x)

private theorem parityLikelihood_indicator_abs (w : ParityLikelihoodWord)
    (x : ParityLikelihoodTape) : |parityLikelihoodIndicator w x| ≤ 1 := by
  unfold parityLikelihoodIndicator
  split <;> norm_num

private theorem parityLikelihood_centered_abs
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) (i : ℕ) (x : ParityLikelihoodTape) :
    |parityLikelihoodCentered μ w i x| ≤ 1 := by
  have hb := parityLikelihood_cylinder_bounds μ w
  unfold parityLikelihoodCentered parityLikelihoodIndicator
  split <;> apply abs_le.mpr <;> constructor <;> linarith only [hb.1, hb.2]

private theorem parityLikelihood_centered_measurable
    (μ : Measure ParityLikelihoodTape) (w : ParityLikelihoodWord) (i : ℕ) :
    Measurable (parityLikelihoodCentered μ w i) :=
  ((parityLikelihood_indicator_measurable w).comp
    (parityLikelihood_shift_measurable i)).sub measurable_const

private theorem parityLikelihood_abs_mul_le_one {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  calc
    _ ≤ 1*1 := mul_le_mul ha hb (abs_nonneg b) zero_le_one
    _ = _ := one_mul _

theorem parityLikelihood_centered_product_integrable
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) (i j : ℕ) :
    Integrable (fun x => parityLikelihoodCentered μ w i x *
      parityLikelihoodCentered μ w j x) μ := by
  apply parityLikelihood_abs_integrable μ _
    ((parityLikelihood_centered_measurable μ w i).mul
      (parityLikelihood_centered_measurable μ w j)) 1
  intro x
  exact parityLikelihood_abs_mul_le_one
    (parityLikelihood_centered_abs μ w i x)
    (parityLikelihood_centered_abs μ w j x)

-- Overlapping windows cost at most one; for separated windows
-- expand the centered product and apply the geometric joint bound.
private theorem parityLikelihood_covariance_value
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord)
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (i j : ℕ) (hij : i ≤ j) :
    (∫ x, parityLikelihoodCentered μ w i x *
        parityLikelihoodCentered μ w j x ∂μ) =
      (μ (parityCylinder w ∩ tapeShift (j-i) ⁻¹' parityCylinder w)).toReal -
        cylinderProbability μ w * cylinderProbability μ w := by
  let c := cylinderProbability μ w
  let F : ParityLikelihoodTape → ℝ := fun x =>
    parityLikelihoodIndicator w (tapeShift i x)
  let H : ParityLikelihoodTape → ℝ := fun x =>
    parityLikelihoodIndicator w (tapeShift j x)
  have hFm : Measurable F :=
    (parityLikelihood_indicator_measurable w).comp (parityLikelihood_shift_measurable i)
  have hHm : Measurable H :=
    (parityLikelihood_indicator_measurable w).comp (parityLikelihood_shift_measurable j)
  have hF : Integrable F μ := parityLikelihood_abs_integrable μ F hFm 1
    (fun x => parityLikelihood_indicator_abs w (tapeShift i x))
  have hH : Integrable H μ := parityLikelihood_abs_integrable μ H hHm 1
    (fun x => parityLikelihood_indicator_abs w (tapeShift j x))
  have hFH : Integrable (fun x => F x * H x) μ :=
    parityLikelihood_abs_integrable μ _ (hFm.mul hHm) 1
      (fun x => parityLikelihood_abs_mul_le_one
        (parityLikelihood_indicator_abs w (tapeShift i x))
        (parityLikelihood_indicator_abs w (tapeShift j x)))
  have hCF := hF.const_mul c
  have hCH := hH.const_mul c
  calc
    _ = ∫ x, F x * H x - c*F x - c*H x + c*c ∂μ := by
      apply integral_congr_ae
      apply ae_of_all μ
      intro x
      change (F x-c)*(H x-c) = _
      ring
    _ = (∫ x, F x * H x ∂μ) - c*(∫ x, F x ∂μ) -
        c*(∫ x, H x ∂μ) + c*c := by
      calc
        _ = (∫ x, (F x * H x - c * F x) - c * H x ∂μ) +
            ∫ x, c * c ∂μ := by
          change
            (∫ x,
              (((fun x => F x * H x) - (fun x => c * F x)) -
                (fun x => c * H x)) x +
                (fun _ : ParityLikelihoodTape => c * c) x ∂μ) = _
          exact integral_add ((hFH.sub hCF).sub hCH) (integrable_const _)
        _ = _ := by
          have hsub₁ :
              (∫ x, (F x * H x - c * F x) - c * H x ∂μ) =
                (∫ x, F x * H x - c * F x ∂μ) -
                  (∫ x, c * H x ∂μ) := by
            exact integral_sub (hFH.sub hCF) hCH
          have hsub₂ :
              (∫ x, F x * H x - c * F x ∂μ) =
                (∫ x, F x * H x ∂μ) - (∫ x, c * F x ∂μ) := by
            exact integral_sub hFH hCF
          have hcf : (∫ x, c * F x ∂μ) =
              c * (∫ x, F x ∂μ) := integral_const_mul c F
          have hch : (∫ x, c * H x ∂μ) =
              c * (∫ x, H x ∂μ) := integral_const_mul c H
          have hconst : (∫ x, c * c ∂μ) = c * c := by simp
          rw [hsub₁, hsub₂, hcf, hch, hconst]
    _ = _ := by
      dsimp only [F, H, c]
      rw [parityLikelihood_indicator_pair_mean μ w hshift i j hij,
        parityLikelihood_indicator_mean μ w hshift i,
        parityLikelihood_indicator_mean μ w hshift j]
      ring

private theorem parityLikelihood_covariance_ordered
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (w : ParityLikelihoodWord) (i j : ℕ) (hij : i ≤ j) :
    |∫ x, parityLikelihoodCentered μ w i x *
        parityLikelihoodCentered μ w j x ∂μ| ≤
      parityLikelihoodCovBound |1-p-q| w.length i j := by
  rw [parityLikelihood_covariance_value μ w hshift i j hij,
    parityLikelihoodCovBound, max_eq_right hij, min_eq_left hij]
  by_cases h : j-i < w.length
  · rw [ite_eq_left h]
    let A := parityCylinder w ∩ tapeShift (j-i) ⁻¹' parityCylinder w
    let c := cylinderProbability μ w
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    have hA1 : μ.real A ≤ 1 := measureReal_le_one
    have hc0 : 0 ≤ c := (parityLikelihood_cylinder_bounds μ w).1
    have hc1 : c ≤ 1 := (parityLikelihood_cylinder_bounds μ w).2
    have hc2 : 0 ≤ c*c := mul_nonneg hc0 hc0
    have hc3 : c*c ≤ 1 := by
      calc
        _ ≤ 1*1 := mul_le_mul hc1 hc1 hc0 zero_le_one
        _ = _ := one_mul _
    change |μ.real A-c*c| ≤ 1
    exact abs_le.mpr ⟨by linarith only [hA0, hc3],
      by linarith only [hA1, hc2]⟩
  · rw [ite_eq_right h]
    have he : w.length+(j-i-w.length) = j-i := by omega
    simpa only [he] using
      parityLikelihood_joint_cylinder_error p q hp hq μ hmass w w (j-i-w.length)

theorem parityLikelihood_covariance_bound
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (w : ParityLikelihoodWord) (i j : ℕ) :
    |∫ x, parityLikelihoodCentered μ w i x *
        parityLikelihoodCentered μ w j x ∂μ| ≤
      parityLikelihoodCovBound |1-p-q| w.length i j := by
  rcases le_total i j with hij | hji
  · exact parityLikelihood_covariance_ordered p q hp hq μ hmass hshift w i j hij
  · have he : (∫ x, parityLikelihoodCentered μ w i x *
          parityLikelihoodCentered μ w j x ∂μ) =
        ∫ x, parityLikelihoodCentered μ w j x *
          parityLikelihoodCentered μ w i x ∂μ :=
      integral_congr_ae (ae_of_all μ (fun x => mul_comm _ _))
    have hb : parityLikelihoodCovBound |1-p-q| w.length i j =
        parityLikelihoodCovBound |1-p-q| w.length j i := by
      unfold parityLikelihoodCovBound
      rw [max_comm i j, min_comm i j]
    rw [he, hb]
    exact parityLikelihood_covariance_ordered p q hp hq μ hmass hshift w j i hji

-- For each i the nearby indices cost at most 2*r+1;
-- the remaining two sides are bounded by geometric sums.
private theorem parityLikelihood_distance_sum (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (r m : ℕ) :
    (∑ d ∈ Finset.range m, if d < r then (1 : ℝ) else 2*ρ^(d-r)) ≤
      (r : ℝ)+2/(1-ρ) := by
  let f : ℕ → ℝ := fun d => if d < r then 1 else 2*ρ^(d-r)
  have hf (d : ℕ) : 0 ≤ f d := by
    dsimp only [f]
    split
    · exact zero_le_one
    · exact mul_nonneg (by norm_num) (pow_nonneg hρ _)
  have hbase : (∑ d ∈ Finset.range r, f d) = (r : ℝ) := by
    calc
      _ = ∑ _d ∈ Finset.range r, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact ite_eq_left (Finset.mem_range.mp hd)
      _ = _ := by simp
  have htail (k : ℕ) :
      (∑ d ∈ Finset.range k, f (r+d)) = 2*(∑ d ∈ Finset.range k, ρ^d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [f]
    rw [ite_eq_right (by omega : ¬ r+d < r), show r+d-r=d by omega]
  let M := max r m
  have hrM : r ≤ M := le_max_left _ _
  have hmM : m ≤ M := le_max_right _ _
  have hsplit := Finset.sum_range_add f r (M-r)
  rw [Nat.add_sub_of_le hrM, hbase, htail] at hsplit
  have hg : (∑ d ∈ Finset.range (M-r), ρ^d) ≤ (1-ρ)⁻¹ :=
    sum_le_hasSum _ (fun d _ => pow_nonneg hρ d)
      (hasSum_geometric_of_lt_one hρ hρ')
  change (∑ d ∈ Finset.range m, f d) ≤ _
  calc
    _ ≤ ∑ d ∈ Finset.range M, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmM)
        (fun d _ _ => hf d)
    _ = _ := hsplit
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hg (by norm_num))

private theorem parityLikelihood_covariance_row (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (r n i : ℕ) (hi : i < n) :
    (∑ j ∈ Finset.range n, parityLikelihoodCovBound ρ r i j) ≤
      parityLikelihoodVarianceConstant ρ r := by
  let f : ℕ → ℝ := fun d => if d < r then 1 else 2*ρ^(d-r)
  have hf0 : 0 ≤ f 0 := by
    dsimp only [f]
    split
    · exact zero_le_one
    · exact mul_nonneg (by norm_num) (pow_nonneg hρ _)
  have hsum (m : ℕ) : (∑ d ∈ Finset.range m, f d) ≤
      (r : ℝ)+2/(1-ρ) := parityLikelihood_distance_sum ρ hρ hρ' r m
  have hleft : (∑ j ∈ Finset.range i, parityLikelihoodCovBound ρ r i j) =
      ∑ d ∈ Finset.range i, f (d+1) := by
    calc
      _ = ∑ j ∈ Finset.range i, f (i-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := (Finset.mem_range.mp hj).le
        unfold parityLikelihoodCovBound
        rw [max_eq_left hj', min_eq_right hj']
      _ = ∑ d ∈ Finset.range i, f (i-(i-1-d)) :=
        (Finset.sum_range_reflect (fun j => f (i-j)) i).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd' := Finset.mem_range.mp hd
        exact congrArg f (by omega : i-(i-1-d)=d+1)
  have hleft_le : (∑ j ∈ Finset.range i, parityLikelihoodCovBound ρ r i j) ≤
      (r : ℝ)+2/(1-ρ) := by
    rw [hleft]
    have hs := Finset.sum_range_succ' f i
    linarith only [hs, hsum (i+1), hf0]
  have hright : (∑ d ∈ Finset.range (n-i),
      parityLikelihoodCovBound ρ r i (i+d)) = ∑ d ∈ Finset.range (n-i), f d := by
    apply Finset.sum_congr rfl
    intro d _
    have hd : i ≤ i+d := Nat.le_add_right _ _
    unfold parityLikelihoodCovBound
    rw [max_eq_right hd, min_eq_left hd, show i+d-i=d by omega]
  have hsplit := Finset.sum_range_add (parityLikelihoodCovBound ρ r i) i (n-i)
  rw [Nat.add_sub_of_le hi.le, hright] at hsplit
  calc
    _ = _ := hsplit
    _ ≤ ((r : ℝ)+2/(1-ρ))+((r : ℝ)+2/(1-ρ)) :=
      add_le_add hleft_le (hsum (n-i))
    _ ≤ _ := by
      unfold parityLikelihoodVarianceConstant
      simp only [div_eq_mul_inv]
      linarith

theorem parityLikelihood_covariance_budget
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (r n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      parityLikelihoodCovBound ρ r i j) ≤
      (n : ℝ) * parityLikelihoodVarianceConstant ρ r := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, parityLikelihoodVarianceConstant ρ r :=
      Finset.sum_le_sum (fun i hi =>
        parityLikelihood_covariance_row ρ hρ hρ' r n i (Finset.mem_range.mp hi))
    _ = _ := by simp [nsmul_eq_mul]

theorem parityLikelihood_blockCount_sum
    (x : ParityLikelihoodTape) (w : ParityLikelihoodWord) (n : ℕ) :
    (blockCount x w n : ℝ) =
      ∑ i ∈ Finset.range n, parityLikelihoodIndicator w (tapeShift i x) := by
  induction n with
  | zero => simp [blockCount]
  | succ n ih =>
      have he : blockCount x w (n+1) = blockCount x w n +
          (if prefixList (tapeShift n x) w.length = w then 1 else 0) := by
        unfold blockCount
        rw [List.range_succ, List.countP_append, List.countP_singleton]
        have hshift : (fun j => x (n + j)) = tapeShift n x := by
          funext j
          rfl
        rw [hshift]
        simp only [beq_iff_eq]
      rw [he, Nat.cast_add, ih, Finset.sum_range_succ]
      by_cases h : prefixList (tapeShift n x) w.length = w <;>
        simp [parityLikelihoodIndicator, h]

theorem parityLikelihood_blockCount_measurable
    (w : ParityLikelihoodWord) (n : ℕ) :
    Measurable (fun x : ParityLikelihoodTape => (blockCount x w n : ℝ)) := by
  have he : (fun x : ParityLikelihoodTape => (blockCount x w n : ℝ)) =
      fun x => ∑ i ∈ Finset.range n, parityLikelihoodIndicator w (tapeShift i x) :=
    funext (fun x => parityLikelihood_blockCount_sum x w n)
  rw [he]
  exact Finset.measurable_fun_sum _ (fun i _ =>
    (parityLikelihood_indicator_measurable w).comp (parityLikelihood_shift_measurable i))

theorem parityLikelihood_blockCount_mono
    (x : ParityLikelihoodTape) (w : ParityLikelihoodWord) :
    Monotone (fun n => (blockCount x w n : ℝ)) := by
  intro n m hnm
  change (blockCount x w n : ℝ) ≤ (blockCount x w m : ℝ)
  rw [parityLikelihood_blockCount_sum, parityLikelihood_blockCount_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
  intro i _ _
  unfold parityLikelihoodIndicator
  split <;> norm_num

theorem parityLikelihood_variance_expansion
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) (n : ℕ) :
    parityLikelihoodVariance μ w n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫ x, parityLikelihoodCentered μ w i x *
          parityLikelihoodCentered μ w j x ∂μ := by
  have hsum (x : ParityLikelihoodTape) :
      (∑ i ∈ Finset.range n, parityLikelihoodCentered μ w i x) =
        (blockCount x w n : ℝ) - (n : ℝ)*cylinderProbability μ w := by
    unfold parityLikelihoodCentered
    rw [Finset.sum_sub_distrib, ← parityLikelihood_blockCount_sum]
    simp [nsmul_eq_mul]
  unfold parityLikelihoodVariance
  calc
    _ = ∫ x, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        parityLikelihoodCentered μ w i x * parityLikelihoodCentered μ w j x ∂μ := by
      apply integral_congr_ae
      exact ae_of_all μ (fun x => by
        change ((blockCount x w n : ℝ) -
          (n : ℝ)*cylinderProbability μ w)^2 =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            parityLikelihoodCentered μ w i x * parityLikelihoodCentered μ w j x
        rw [← hsum x, pow_two, Finset.sum_mul_sum])
    _ = _ := by
      rw [integral_finsetSum (Finset.range n) (fun i _ =>
        integrable_finsetSum (Finset.range n) (fun j _ =>
          parityLikelihood_centered_product_integrable μ w i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum (Finset.range n) (fun j _ =>
        parityLikelihood_centered_product_integrable μ w i j)

theorem parityLikelihood_variance_linear
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (w : ParityLikelihoodWord) (n : ℕ) :
    parityLikelihoodVariance μ w n ≤
      (n : ℝ)*parityLikelihoodVarianceConstant |1-p-q| w.length := by
  rw [parityLikelihood_variance_expansion]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        parityLikelihoodCovBound |1-p-q| w.length i j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        (le_abs_self _).trans
          (parityLikelihood_covariance_bound p q hp hq μ hmass hshift w i j)))
    _ ≤ _ := parityLikelihood_covariance_budget |1-p-q| (abs_nonneg _)
      (parityLikelihood_contraction p q hp hq) w.length n

-- On the displayed event the squared discrepancy is at least
-- (ε*n)^2. Integrate over that measurable event.
private theorem parityLikelihood_discrepancy_sq_integrable
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) (n : ℕ) :
    Integrable (fun x => ((blockCount x w n : ℝ) -
      (n : ℝ)*cylinderProbability μ w)^2) μ := by
  have hb := parityLikelihood_cylinder_bounds μ w
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : 0 ≤ (n : ℝ)*cylinderProbability μ w := mul_nonneg hn hb.1
  have hm1 : (n : ℝ)*cylinderProbability μ w ≤ n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hn
  apply parityLikelihood_abs_integrable μ _
    (((parityLikelihood_blockCount_measurable w n).sub measurable_const).pow_const 2)
    ((n : ℝ)^2)
  intro x
  have h0 : (0 : ℝ) ≤ (blockCount x w n : ℝ) := Nat.cast_nonneg _
  have h1 : (blockCount x w n : ℝ) ≤ n := by exact_mod_cast blockCount_le x w n
  have hD : |(blockCount x w n : ℝ)-(n : ℝ)*cylinderProbability μ w| ≤ n :=
    abs_le.mpr ⟨by linarith only [h0, hm1], by linarith only [h1, hm0]⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hD 2
  rw [sq_abs] at hsq
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hsq

theorem parityLikelihood_deviation_bound
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) (C ε : ℝ) (n : ℕ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hn : 0 < n)
    (hvar : parityLikelihoodVariance μ w n ≤ C*(n : ℝ)) :
    μ {x | ε ≤ |(blockCount x w n : ℝ)/(n : ℝ) -
      cylinderProbability μ w|} ≤ ENNReal.ofReal (C/(n : ℝ)/ε^2) := by
  let F : ParityLikelihoodTape → ℝ := fun x =>
    ((blockCount x w n : ℝ)-(n : ℝ)*cylinderProbability μ w)^2
  let E : Set ParityLikelihoodTape := {x | ε ≤
    |(blockCount x w n : ℝ)/(n : ℝ)-cylinderProbability μ w|}
  let a : ℝ := (ε*(n : ℝ))^2
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 0 < a := sq_pos_of_pos (mul_pos hε hnR)
  have hFi : Integrable F μ := parityLikelihood_discrepancy_sq_integrable μ w n
  have hsub : E ⊆ {x | a ≤ F x} := by
    intro x hx
    change ε ≤ |(blockCount x w n : ℝ)/(n : ℝ)-cylinderProbability μ w| at hx
    have he : (blockCount x w n : ℝ)/(n : ℝ)-cylinderProbability μ w =
        ((blockCount x w n : ℝ)-(n : ℝ)*cylinderProbability μ w)/(n : ℝ) := by
      apply (eq_div_iff hnR.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hnR.ne',
        mul_comm (cylinderProbability μ w) (n : ℝ)]
    rw [he, abs_div, abs_of_pos hnR] at hx
    have hD := (le_div_iff₀ hnR).mp hx
    change (ε*(n : ℝ))^2 ≤
      ((blockCount x w n : ℝ)-(n : ℝ)*cylinderProbability μ w)^2
    simpa only [sq_abs] using
      pow_le_pow_left₀ (mul_nonneg hε.le hnR.le) hD 2
  have hmarkov : a * μ.real {x | a ≤ F x} ≤ ∫ x, F x ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x => sq_nonneg _)) hFi a
  have hmono : μ.real E ≤ μ.real {x | a ≤ F x} := measureReal_mono hsub
  have hreal : μ.real E ≤ C*(n : ℝ)/a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ = a * μ.real E := mul_comm _ _
      _ ≤ a * μ.real {x | a ≤ F x} := mul_le_mul_of_nonneg_left hmono ha.le
      _ ≤ ∫ x, F x ∂μ := hmarkov
      _ ≤ _ := by
        have hCn : 0 ≤ C * (n : ℝ) :=
          mul_nonneg hC (Nat.cast_nonneg n)
        have hvar' : parityLikelihoodVariance μ w n ≤
            max 0 (C * (n : ℝ)) :=
          hvar.trans (le_max_right _ _)
        rw [max_eq_right hCn] at hvar'
        exact hvar'
  have hratio : C*(n : ℝ)/a = C/(n : ℝ)/ε^2 := by
    dsimp only [a]
    rw [div_div]
    apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hε.ne' hnR.ne'))
      (mul_ne_zero hnR.ne' (pow_ne_zero _ hε.ne'))).mpr
    ring
  change μ E ≤ _
  calc
    μ E = ENNReal.ofReal (μ.real E) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ E)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hreal.trans_eq hratio)

-- Apply ae_tendsto_of_quadratic_tail at (j+1)^2, then
-- tendsto_div_of_square_subsequence to the monotone counts.
theorem parityLikelihood_ae_word_frequency
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (w : ParityLikelihoodWord) (C : ℝ) (hC : 0 ≤ C)
    (hvar : ∀ n, parityLikelihoodVariance μ w n ≤ C*(n : ℝ)) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (blockCount x w n : ℝ)/(n : ℝ)) atTop
      (𝓝 (cylinderProbability μ w)) := by
  have h := ae_tendsto_of_quadratic_tail μ
    (fun j x => (blockCount x w ((j+1)^2) : ℝ)/(((j+1)^2 : ℕ) : ℝ))
    (cylinderProbability μ w) C (fun j ε hε => by
      have hj : 0 < (j+1)^2 := by positivity
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        parityLikelihood_deviation_bound μ w C ε ((j+1)^2) hC hε hj
          (hvar ((j+1)^2)))
  filter_upwards [h] with x hx
  exact tendsto_div_of_square_subsequence (fun n => (blockCount x w n : ℝ))
    (cylinderProbability μ w) (parityLikelihood_blockCount_mono x w) hx

-- Intersect the countably many almost-sure word-frequency events.
theorem parityLikelihood_generic_ae
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (hshift : MeasurePreserving (tapeShift 1) μ μ) :
    ∀ᵐ x ∂μ, CylinderGeneric μ x := by
  have hw (w : ParityLikelihoodWord) :
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (blockCount x w n : ℝ)/(n : ℝ))
        atTop (𝓝 (cylinderProbability μ w)) := by
    let C := parityLikelihoodVarianceConstant |1-p-q| w.length
    have hρ := parityLikelihood_contraction p q hp hq
    have hC : 0 ≤ C := by
      dsimp only [C, parityLikelihoodVarianceConstant]
      have hden : 0 < 1-|1-p-q| := sub_pos.mpr hρ
      exact add_nonneg (by positivity) (div_nonneg (by norm_num) hden.le)
    exact parityLikelihood_ae_word_frequency μ w C hC
      (fun n => by
        change parityLikelihoodVariance μ w n ≤
          parityLikelihoodVarianceConstant |1-p-q| w.length * (n : ℝ)
        rw [mul_comm (parityLikelihoodVarianceConstant |1-p-q| w.length) (n : ℝ)]
        exact parityLikelihood_variance_linear p q hp hq μ hmass hshift w n)
  change ∀ᵐ x ∂μ, ∀ w : ParityLikelihoodWord,
    Tendsto (fun n : ℕ => (blockCount x w n : ℝ)/(n : ℝ)) atTop
      (𝓝 (cylinderProbability μ w))
  exact ae_all_iff.mpr hw

end

end Agafonov.Algthermo
