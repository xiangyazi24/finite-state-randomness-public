import Agafonov.Wall1949.WallFourierCriterion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The square expansion of the Weyl sum

Wall's *Normal Numbers* (1949), Section 2, uses the expansion of the
squared modulus of a finite exponential sum in the metric theorem.
This file establishes the finite double-sum identity and integrates it
term by term, without any assumption on the real base or the frequency.
-/

open scoped BigOperators Interval ComplexConjugate

namespace Agafonov.Wall1949

/-- The phase of one summand of Wall's exponential sum, with the
one-based exponent convention. Wall (1949), Section 2. -/
private noncomputable def wallMetricPhase
    (ρ : ℝ) (h : ℤ) (j : ℕ) (x : ℝ) : ℂ :=
  2 * Real.pi * Complex.I * (h : ℂ) *
    ((x * ρ ^ (j + 1) : ℝ) : ℂ)

/-- The integrand arising from a pair of indices in the
squared Weyl sum. Wall (1949), Section 2. -/
private noncomputable def wallMetricKernel
    (ρ : ℝ) (h : ℤ) (m n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I * (h : ℂ) *
      (((ρ ^ (m + 1) - ρ ^ (n + 1) : ℝ)) : ℂ) * (x : ℂ))

/-- A purely imaginary phase changes sign under conjugation. -/
private theorem wallMetricPhase_conj
    (ρ : ℝ) (h : ℤ) (j : ℕ) (x : ℝ) :
    conj (wallMetricPhase ρ h j x) =
      -wallMetricPhase ρ h j x := by
  have hphase :
      wallMetricPhase ρ h j x =
        ((2 * Real.pi * (h : ℝ) *
            (x * ρ ^ (j + 1)) : ℝ) : ℂ) * Complex.I := by
    unfold wallMetricPhase
    push_cast
    ring
  rw [hphase]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- A conjugate pair of exponential characters is the character
with the difference of their real exponents. -/
private theorem wallMetricPhase_pair
    (ρ : ℝ) (h : ℤ) (m n : ℕ) (x : ℝ) :
    Complex.exp (wallMetricPhase ρ h m x) *
        conj (Complex.exp (wallMetricPhase ρ h n x)) =
      wallMetricKernel ρ h m n x := by
  calc
    Complex.exp (wallMetricPhase ρ h m x) *
        conj (Complex.exp (wallMetricPhase ρ h n x)) =
        Complex.exp
          (wallMetricPhase ρ h m x +
            conj (wallMetricPhase ρ h n x)) := by
              rw [← Complex.exp_conj, Complex.exp_add]
    _ = wallMetricKernel ρ h m n x := by
      unfold wallMetricKernel
      congr 1
      rw [wallMetricPhase_conj]
      unfold wallMetricPhase
      push_cast
      ring

/-- The real squared complex norm, coerced to the complex numbers,
is the product of a complex number with its conjugate. -/
private theorem wallMetric_norm_sq (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq]
  exact (Complex.mul_conj z).symm

/-- Wall (1949), Section 2: the squared modulus of the first N
exponential sums expands into the pairwise difference characters.
The indices m,n are zero based, so the powers are m+1 and n+1. -/
theorem wallWeylSum_powers_norm_sq (ρ : ℝ) (h : ℤ) (N : ℕ) (x : ℝ) :
    ((‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
          (((ρ ^ (m + 1) - ρ ^ (n + 1) : ℝ)) : ℂ) * (x : ℂ)) := by
  change
    ((‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        wallMetricKernel ρ h m n x
  let t : ℕ → ℂ := fun j => Complex.exp (wallMetricPhase ρ h j x)
  have hsum :
      wallWeylSum (fun j : ℕ => x * ρ ^ j) h N =
        ∑ j ∈ Finset.range N, t j := rfl
  have hconj :
      conj (∑ n ∈ Finset.range N, t n) =
        ∑ n ∈ Finset.range N, conj (t n) := by
    simpa only [starRingEnd_apply] using
      (map_sum (starRingEnd ℂ) t (Finset.range N))
  calc
    ((‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2 : ℝ) : ℂ) =
        (∑ m ∈ Finset.range N, t m) *
          conj (∑ n ∈ Finset.range N, t n) := by
            rw [← hsum]
            exact wallMetric_norm_sq _
    _ = (∑ m ∈ Finset.range N, t m) *
          (∑ n ∈ Finset.range N, conj (t n)) := by
            rw [hconj]
    _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          t m * conj (t n) :=
      Finset.sum_mul_sum (Finset.range N) (Finset.range N) t
        (fun n => conj (t n))
    _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          wallMetricKernel ρ h m n x := by
            apply Finset.sum_congr rfl
            intro m _
            apply Finset.sum_congr rfl
            intro n _
            exact wallMetricPhase_pair ρ h m n x

/-- Each character in the finite double sum is continuous
as a function of the integration variable. -/
private theorem wallMetricKernel_continuous
    (ρ : ℝ) (h : ℤ) (m n : ℕ) :
    Continuous (wallMetricKernel ρ h m n) := by
  unfold wallMetricKernel
  fun_prop

/-- Every individual pairwise character is interval integrable. -/
private theorem wallMetricKernel_integrable
    (ρ : ℝ) (h : ℤ) (m n : ℕ) (a b : ℝ) :
    IntervalIntegrable (wallMetricKernel ρ h m n)
      MeasureTheory.volume a b :=
  (wallMetricKernel_continuous ρ h m n).intervalIntegrable a b

/-- The inner finite sum of pairwise characters is interval integrable. -/
private theorem wallMetricKernel_inner_integrable
    (ρ : ℝ) (h : ℤ) (N m : ℕ) (a b : ℝ) :
    IntervalIntegrable
      (fun x : ℝ => ∑ n ∈ Finset.range N,
        wallMetricKernel ρ h m n x) MeasureTheory.volume a b := by
  have hsum :
      IntervalIntegrable
        (∑ n ∈ Finset.range N, wallMetricKernel ρ h m n)
        MeasureTheory.volume a b :=
    IntervalIntegrable.sum (Finset.range N)
      (fun n _ => wallMetricKernel_integrable ρ h m n a b)
  have hfun :
      (fun x : ℝ => ∑ n ∈ Finset.range N, wallMetricKernel ρ h m n x) =
        ∑ n ∈ Finset.range N, wallMetricKernel ρ h m n := by
    funext x
    rw [Finset.sum_apply]
  rw [hfun]
  exact hsum

/-- Wall (1949), Section 2: the squared-norm integral is the
double sum of character integrals. All summations are finite,
so continuity supplies the required interval integrability. -/
theorem wallWeylSum_powers_sq_integral (ρ : ℝ) (h : ℤ) (N : ℕ) (a b : ℝ) :
    (((∫ x in a..b, ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2) : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
          (((ρ ^ (m + 1) - ρ ^ (n + 1) : ℝ)) : ℂ) * (x : ℂ)) := by
  change
    (((∫ x in a..b, ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2) : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ∫ x in a..b, wallMetricKernel ρ h m n x
  calc
    (((∫ x in a..b, ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2) : ℝ) : ℂ) =
        ∫ x in a..b,
          ((‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2 : ℝ) : ℂ) := by
            rw [intervalIntegral.integral_ofReal]
    _ = ∫ x in a..b,
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            wallMetricKernel ρ h m n x := by
              apply intervalIntegral.integral_congr
              intro x _
              exact wallWeylSum_powers_norm_sq ρ h N x
    _ = ∑ m ∈ Finset.range N,
          ∫ x in a..b, ∑ n ∈ Finset.range N,
            wallMetricKernel ρ h m n x := by
              apply intervalIntegral.integral_finsetSum
              intro m _
              exact wallMetricKernel_inner_integrable ρ h N m a b
    _ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ∫ x in a..b, wallMetricKernel ρ h m n x := by
              apply Finset.sum_congr rfl
              intro m _
              apply intervalIntegral.integral_finsetSum
              intro n _
              exact wallMetricKernel_integrable ρ h m n a b

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallWeylSum_powers_norm_sq
#print axioms Agafonov.Wall1949.wallWeylSum_powers_sq_integral
