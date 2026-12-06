module
public import Agafonov.Algthermo.StorageGibbs.PrependContinuity
@[expose] public section

/-!
# Normalized word prepend laws

The normalized reverse transition in *Gibbs-generic likelihood ratios*,
§2, is obtained from the positive transfer fixed function. Here we
record its word laws and the relation between successive expectations.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The normalized prepend weight for one word and a specified tail. -/
def normalizedPrependWeight {b : ℕ} (φ h : (ℕ → Fin b) → ℝ)
    (p : ℝ) (w : List (Fin b)) (x : ℕ → Fin b) : ℝ :=
  prependWeight φ p w x * h (prependTape w x) / h x

/-- The iterate formula for the normalized operator is a conjugation
by multiplication by the positive eigenfunction. -/
theorem normalizedPrepend_expectation {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (f : (ℕ → Fin b) → ℝ) (n : ℕ) (x : ℕ → Fin b) :
    (∑ w : Fin n → Fin b, normalizedPrependWeight φ h p (List.ofFn w) x *
      f (prependTape (List.ofFn w) x)) =
      ((gibbsTransfer φ p)^[n] (fun y => h y * f y)) x / h x := by
  rw [gibbsTransfer_iterate, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  simp only [normalizedPrependWeight, div_mul_eq_mul_div, mul_assoc]

/-- Word prepend weights are positive when the normalizer is positive. -/
theorem normalizedPrependWeight_pos {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hh : ∀ x, 0 < h x) (w : List (Fin b)) (x : ℕ → Fin b) :
    0 < normalizedPrependWeight φ h p w x :=
  div_pos (mul_pos (Real.exp_pos _) (hh _)) (hh _)

/-- Each fixed-length normalized word law has total probability one. -/
theorem normalizedPrependWeight_sum {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (hh : gibbsTransfer φ p h = h) (n : ℕ) (x : ℕ → Fin b) :
    (∑ w : Fin n → Fin b, normalizedPrependWeight φ h p (List.ofFn w) x) = 1 := by
  have hu : (gibbsTransfer φ p)^[n] h = h := Function.IsFixedPt.iterate hh n
  have he := normalizedPrepend_expectation φ h p (fun _ => 1) n x
  simpa only [mul_one, hu, div_self (hpos x).ne'] using he

/-- Expectation under one prepend step. -/
def normalizedPrependOperator {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (f : (ℕ → Fin b) → ℝ) (x : ℕ → Fin b) : ℝ :=
  ∑ a, normalizedPrependWeight φ h p [a] x * f (prependTape [a] x)

private theorem normalizedPrependOperator_mul {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (f : (ℕ → Fin b) → ℝ) :
    (fun y => h y * normalizedPrependOperator φ h p f y) =
      gibbsTransfer φ p (fun y => h y * f y) := by
  funext y
  unfold normalizedPrependOperator
  rw [Finset.mul_sum]
  change _ = ∑ a, prependWeight φ p [a] y * (h (prependTape [a] y) * f (prependTape [a] y))
  apply Finset.sum_congr rfl
  intro a _
  unfold normalizedPrependWeight
  field_simp [(hpos y).ne']

/-- An extra step on a test function advances the normalized word law by one. -/
theorem normalizedPrepend_successor {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (f : (ℕ → Fin b) → ℝ) (n : ℕ) (x : ℕ → Fin b) :
    (∑ w : Fin n → Fin b, normalizedPrependWeight φ h p (List.ofFn w) x *
      normalizedPrependOperator φ h p f (prependTape (List.ofFn w) x)) =
      ∑ w : Fin (n+1) → Fin b, normalizedPrependWeight φ h p (List.ofFn w) x *
        f (prependTape (List.ofFn w) x) := by
  rw [normalizedPrepend_expectation, normalizedPrepend_expectation,
    normalizedPrependOperator_mul φ h p hpos, Function.iterate_succ_apply]

/-- Repeated one-step expectations agree with the finite word law. -/
theorem normalizedPrependOperator_iterate {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (f : (ℕ → Fin b) → ℝ) (n : ℕ) (x : ℕ → Fin b) :
    ((normalizedPrependOperator φ h p)^[n] f) x =
      ∑ w : Fin n → Fin b, normalizedPrependWeight φ h p (List.ofFn w) x *
        f (prependTape (List.ofFn w) x) := by
  induction n generalizing f with
  | zero =>
      rw [Function.iterate_zero_apply, normalizedPrepend_expectation, Function.iterate_zero_apply]
      exact (mul_div_cancel_left₀ _ (hpos x).ne').symm
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, normalizedPrepend_successor φ h p hpos]

/-- The one-step expectation preserves continuity. -/
theorem normalizedPrependOperator_continuous {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hφ : Continuous φ) (hh : Continuous h) (hpos : ∀ x, 0 < h x)
    {f : (ℕ → Fin b) → ℝ} (hf : Continuous f) :
    Continuous (normalizedPrependOperator φ h p f) := by
  apply continuous_finsetSum
  intro a _
  exact (((continuous_prependWeight φ hφ p [a]).mul
    (hh.comp (continuous_prependTape [a]))).div hh (fun x => (hpos x).ne')).mul
    (hf.comp (continuous_prependTape [a]))

/-- The law of the tape obtained by prepending a sampled word to a fixed tail. -/
def normalizedPrependMeasure {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (n : ℕ) (x : ℕ → Fin b) : Measure (ℕ → Fin b) :=
  ∑ w : Fin n → Fin b, ENNReal.ofReal (normalizedPrependWeight φ h p (List.ofFn w) x) •
    Measure.dirac (prependTape (List.ofFn w) x)

/-- The finite sum of weighted point measures is a probability measure. -/
theorem normalizedPrependMeasure_probability {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (hh : gibbsTransfer φ p h = h) (n : ℕ) (x : ℕ → Fin b) :
    IsProbabilityMeasure (normalizedPrependMeasure φ h p n x) := by
  constructor
  unfold normalizedPrependMeasure
  rw [_root_.sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => (normalizedPrependWeight_pos φ h p hpos _ _).le),
    normalizedPrependWeight_sum φ h p hpos hh, ENNReal.ofReal_one]

/-- The integral against the word distribution is its finite weighted expectation. -/
theorem integral_normalizedPrependMeasure {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (f : (ℕ → Fin b) → ℝ) (n : ℕ) (x : ℕ → Fin b) :
    (∫ y, f y ∂normalizedPrependMeasure φ h p n x) =
      ∑ w : Fin n → Fin b, normalizedPrependWeight φ h p (List.ofFn w) x *
        f (prependTape (List.ofFn w) x) := by
  unfold normalizedPrependMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro w _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (normalizedPrependWeight_pos φ h p hpos _ _).le, smul_eq_mul]
  · intro w _
    have hd : Integrable f (Measure.dirac (prependTape (List.ofFn w) x)) :=
      integrable_dirac (by simp)
    exact hd.smul_measure ENNReal.ofReal_ne_top

end

end Agafonov.Algthermo.StorageGibbs
