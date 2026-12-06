module
public import Agafonov.Kamae1973.SquareTimeStrongLaw
public import Agafonov.Kamae1973.SquareTimeInterpolation
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
@[expose] public section

/-!
# Concentration for finite queries of independent labels

The group samplers in the finite-order Kamae–Weiss theorem (item 7,
§§3.6 and 3.8) use a bounded number of independent labels per test.
A uniform bound on how often any label is used gives a strong law for
the centered test values.
-/

namespace Agafonov.Algthermo.Order

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

private theorem overlap_card_le {I : Type*} [DecidableEq I]
    (s : ℕ → Finset I) (K L : ℕ)
    (hsize : ∀ n, (s n).card ≤ K)
    (huse : ∀ N i, ((Finset.range N).filter (fun n => i ∈ s n)).card ≤ L)
    (N n : ℕ) :
    ((Finset.range N).filter (fun j => ¬ Disjoint (s n) (s j))).card ≤ K * L := by
  classical
  let hits (i : I) := (Finset.range N).filter (fun j => i ∈ s j)
  have hsub : (Finset.range N).filter (fun j => ¬ Disjoint (s n) (s j)) ⊆
      (s n).biUnion hits := by
    intro j hj
    obtain ⟨hjN, hjd⟩ := Finset.mem_filter.mp hj
    have he : ∃ i ∈ s n, i ∈ s j := by
      by_contra H
      exact hjd (Finset.disjoint_left.mpr fun i hi hi' => H ⟨i, hi, hi'⟩)
    obtain ⟨i, hi, hij⟩ := he
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hjN, hij⟩⟩
  calc
    _ ≤ ((s n).biUnion hits).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ s n, (hits i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s n, L := Finset.sum_le_sum fun i _ => huse N i
    _ = (s n).card * L := by simp
    _ ≤ K * L := Nat.mul_le_mul_right L (hsize n)

private theorem productBound {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C)
    (hC : 0 ≤ C) : |a * b| ≤ C ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul ha hb (abs_nonneg _) hC

/-- Finite queries with uniformly bounded label usage concentrate around
their individual expectations, even when the expectations vary with time. -/
theorem ae_centered_group_average {I A : Type*} [DecidableEq I]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (p : I → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (s : ℕ → Finset I) (F : (n : ℕ) → (s n → A) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ n w, |F n w| ≤ B)
    (K L : ℕ) (hsize : ∀ n, (s n).card ≤ K)
    (huse : ∀ N i, ((Finset.range N).filter (fun n => i ∈ s n)).card ≤ L) :
    ∀ᵐ z ∂Measure.infinitePi p,
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, (F n (fun i => z i) -
          ∫ w, F n (fun i => w i) ∂Measure.infinitePi p)) / (N : ℝ))
        atTop (𝓝 0) := by
  classical
  let μ := Measure.infinitePi p
  let X (n : ℕ) (z : I → A) := F n (fun i => z i)
  let m (n : ℕ) := ∫ z, X n z ∂μ
  let Y (n : ℕ) (z : I → A) := X n z - m n
  let C := 2 * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_of_finite (F n)).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (i : I))
  have hY (n : ℕ) : Measurable (Y n) := (hX n).sub measurable_const
  have hXi (n : ℕ) : Integrable (X n) μ :=
    Integrable.of_bound (hX n).aestronglyMeasurable B <|
      Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbound n (fun i => z i)
  have hm (n : ℕ) : |m n| ≤ B := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ z, ‖X n z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : I → A, B ∂μ := integral_mono (hXi n).norm (integrable_const _)
        (fun z => by simpa [Real.norm_eq_abs] using hbound n (fun i => z i))
      _ = B := by simp [μ]
  have hYb (n : ℕ) (z : I → A) : |Y n z| ≤ C := by
    calc
      _ ≤ |X n z| + |m n| := abs_sub _ _
      _ ≤ B + B := add_le_add (hbound n _) (hm n)
      _ = C := by dsimp [C]; ring
  have hYi (n : ℕ) : Integrable (Y n) μ := (hXi n).sub (integrable_const _)
  have hmean (n : ℕ) : (∫ z, Y n z ∂μ) = 0 := by
    change (∫ z, (X n z - m n) ∂μ) = 0
    rw [integral_sub (hXi n) (integrable_const _)]
    simp [m, μ]
  have hcoords : iIndepFun (fun i (z : I → A) => z i) μ := by
    exact iIndepFun_infinitePi (P := p) (X := fun _ (a : A) => a)
      (fun _ => measurable_id)
  have hcov (n j : ℕ) (hd : Disjoint (s n) (s j)) :
      (∫ z, Y n z * Y j z ∂μ) = 0 := by
    have H := hcoords.indepFun_finset (s n) (s j) hd (fun i => measurable_pi_apply i)
    have H' : IndepFun (Y n) (Y j) μ :=
      H.comp (measurable_of_finite (fun w => F n w - m n))
        (measurable_of_finite (fun w => F j w - m j))
    rw [H'.integral_fun_mul_eq_mul_integral
      (hYi n).aestronglyMeasurable (hYi j).aestronglyMeasurable, hmean, zero_mul]
  have hprod (n j : ℕ) : Integrable (fun z => Y n z * Y j z) μ :=
    Integrable.of_bound ((hY n).mul (hY j)).aestronglyMeasurable (C ^ 2) <|
      Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact productBound (hYb n z) (hYb j z) hC
  have hpair (n j : ℕ) :
      (∫ z, Y n z * Y j z ∂μ) ≤ if ¬ Disjoint (s n) (s j) then C ^ 2 else 0 := by
    by_cases h : Disjoint (s n) (s j)
    · simp [h, hcov n j h]
    · rw [ite_eq_left h]
      calc
        _ ≤ ∫ _ : I → A, C ^ 2 ∂μ := integral_mono (hprod n j) (integrable_const _)
          (fun z => (le_abs_self _).trans (productBound (hYb n z) (hYb j z) hC))
        _ = C ^ 2 := by simp [μ]
  let U (N : ℕ) (z : I → A) := ∑ n ∈ Finset.range N, Y n z
  have hsq (N : ℕ) (z : I → A) :
      U N z ^ 2 = ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range N, Y n z * Y j z := by
    dsimp only [U]
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hUi (N : ℕ) : Integrable (fun z => U N z ^ 2) μ := by
    simp only [hsq]
    exact integrable_finsetSum _ fun n _ =>
      integrable_finsetSum _ fun j _ => hprod n j
  have hrow (N n : ℕ) :
      (∑ j ∈ Finset.range N, ∫ z, Y n z * Y j z ∂μ) ≤ (K * L : ℕ) * C ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, if ¬ Disjoint (s n) (s j) then C ^ 2 else 0 :=
        Finset.sum_le_sum fun j _ => hpair n j
      _ = (((Finset.range N).filter (fun j => ¬ Disjoint (s n) (s j))).card : ℝ) * C ^ 2 := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg C)
        exact_mod_cast (overlap_card_le s K L hsize huse N n)
  have hsecond (N : ℕ) :
      (∫ z, U N z ^ 2 ∂μ) ≤ ((K * L : ℕ) * C ^ 2) * (N : ℝ) := by
    simp only [hsq]
    rw [integral_finsetSum _ (fun n _ =>
      integrable_finsetSum _ (fun j _ => hprod n j))]
    simp_rw [integral_finsetSum _ (fun j _ => hprod _ j)]
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (K * L : ℕ) * C ^ 2 :=
        Finset.sum_le_sum fun n _ => hrow N n
      _ = _ := by simp; ring
  filter_upwards [Kamae1973.ae_tendsto_div_sq_of_secondMoment_le μ U hUi _ hsecond] with z hz
  exact Kamae1973.tendsto_avg_of_tendsto_avg_sq (fun n => hYb n z) hz

end Agafonov.Algthermo.Order
