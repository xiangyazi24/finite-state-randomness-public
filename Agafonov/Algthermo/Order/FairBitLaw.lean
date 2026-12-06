module
public import Agafonov.Algthermo.NullKernelGroupLaw
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
@[expose] public section

/-!
# Fair binary labels

The rank matching and random-prime constructions used for item 7
use fair binary labels.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory
open scoped ENNReal

noncomputable section

/-- The probability mass function of a fair binary letter. -/
def fairBitPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    rw [Fin.sum_univ_two, ENNReal.add_halves])

/-- The probability measure of a fair binary letter. -/
def fairBitLaw : Measure (Fin 2) := fairBitPMF.toMeasure

/-- The fair binary letter law has total mass one. -/
instance : IsProbabilityMeasure fairBitLaw := by unfold fairBitLaw; infer_instance

/-- Each prescribed binary letter has probability one half. -/
theorem fairBit_indicator (a : Fin 2) :
    (∫ x, (if x = a then (1 : ℝ) else 0) ∂fairBitLaw) = 1 / 2 := by
  unfold fairBitLaw
  rw [PMF.integral_eq_sum]
  simp [fairBitPMF]

/-- The signed letter of a fair bit has zero expectation. -/
theorem fairBit_sign_mean : (∫ x, kernelLetterSign x ∂fairBitLaw) = 0 := by
  unfold fairBitLaw
  rw [PMF.integral_eq_sum, Fin.sum_univ_two]
  norm_num [fairBitPMF, ENNReal.toReal_div, kernelLetterSign]

end

end Agafonov.Algthermo.Order
