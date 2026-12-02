import Agafonov.Kamae1973.AbramovAgeEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Tail entropy of the all-zero age atom

The finite binary entropy charged to the residual all-zero age atom tends
to zero, even when the stationary binary law has a positive all-zero
component. This is the tail estimate used in Kamae (1973), (4.24),
with the explicit nonergodic correction in the proof of Lemma 4.2.
-/

namespace Agafonov.Kamae1973

open Filter Topology

private theorem returnAllZeroMass_nonneg
    (μ : BlockFamily Bool) (A : ℕ) :
    0 ≤ returnAllZeroMass μ A :=
  μ.nonneg A (fun _ => false)

private theorem returnZerosThenOneMass_nonneg
    (μ : BlockFamily Bool) (A : ℕ) :
    0 ≤ returnZerosThenOneMass μ A :=
  μ.nonneg (A + 1) (fun i => decide (i.val = A))

private theorem returnZerosThenOneMass_le_allZeroMass
    (μ : BlockFamily Bool) (A : ℕ) :
    returnZerosThenOneMass μ A ≤ returnAllZeroMass μ A := by
  rw [returnZerosThenOne_eq_sub]
  exact sub_le_self _ (returnAllZeroMass_nonneg μ (A + 1))

private theorem returnBinaryEntropy_eq_binEntropy (t : ℝ) :
    returnBinaryEntropy t = Real.binEntropy t := by
  unfold returnBinaryEntropy
  exact (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub t).symm

/-- The binary conditional entropy contributed by the all-zero age atom
is nonnegative. Kamae (1973), Lemma 4.2 and (4.24). -/
theorem returnTailEntropy_nonneg
    (μ : BlockFamily Bool) (A : ℕ) :
    0 ≤ returnTailEntropy μ A := by
  by_cases ha : returnAllZeroMass μ A = 0
  · simp [returnTailEntropy, ha]
  · have hapos : 0 < returnAllZeroMass μ A :=
      lt_of_le_of_ne (returnAllZeroMass_nonneg μ A) (Ne.symm ha)
    have hratio_nonneg :
        0 ≤ returnZerosThenOneMass μ A / returnAllZeroMass μ A :=
      div_nonneg (returnZerosThenOneMass_nonneg μ A) hapos.le
    have hratio_le_one :
        returnZerosThenOneMass μ A / returnAllZeroMass μ A ≤ 1 :=
      (div_le_one hapos).2
        (returnZerosThenOneMass_le_allZeroMass μ A)
    rw [returnTailEntropy, if_neg ha, returnBinaryEntropy_eq_binEntropy]
    exact mul_nonneg hapos.le
      (Real.binEntropy_nonneg hratio_nonneg hratio_le_one)

/-- The star-atom entropy is bounded by its probability times log two.
This is the finite binary entropy bound in Kamae (1973), (4.24). -/
theorem returnTailEntropy_le_star
    (μ : BlockFamily Bool) (A : ℕ) :
    returnTailEntropy μ A ≤ returnAllZeroMass μ A * Real.log 2 := by
  by_cases ha : returnAllZeroMass μ A = 0
  · simp [returnTailEntropy, ha]
  · rw [returnTailEntropy, if_neg ha, returnBinaryEntropy_eq_binEntropy]
    exact mul_le_mul_of_nonneg_left
      Real.binEntropy_le_log_two
      (returnAllZeroMass_nonneg μ A)

/-- The residual age entropy vanishes, including when the all-zero
component has positive stationary probability. This is the tail step
of Kamae (1973), formula (4.24). -/
theorem returnTailEntropy_tendsto_zero
    (μ : BlockFamily Bool) :
    Tendsto (returnTailEntropy μ) atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range (returnAllZeroMass μ)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨A, rfl⟩
    exact returnAllZeroMass_nonneg μ A
  let z : ℝ := ⨅ A : ℕ, returnAllZeroMass μ A
  have haz :
      Tendsto (returnAllZeroMass μ) atTop (𝓝 z) :=
    tendsto_atTop_ciInf (returnAllZeroMass_antitone μ) hbdd
  have hznonneg : 0 ≤ z :=
    ge_of_tendsto' haz (returnAllZeroMass_nonneg μ)
  by_cases hz : z = 0
  · have ha_zero :
        Tendsto (returnAllZeroMass μ) atTop (𝓝 0) := by
      simpa only [hz] using haz
    have hupper :
        Tendsto
          (fun A : ℕ => returnAllZeroMass μ A * Real.log 2)
          atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (ha_zero.mul_const (Real.log 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper
      (Filter.Eventually.of_forall (returnTailEntropy_nonneg μ))
      (Filter.Eventually.of_forall (returnTailEntropy_le_star μ))
  · have hzpos : 0 < z :=
      lt_of_le_of_ne hznonneg (Ne.symm hz)
    have hratio :
        Tendsto
          (fun A : ℕ =>
            returnZerosThenOneMass μ A / returnAllZeroMass μ A)
          atTop (𝓝 0) := by
      have hdiv :=
        (returnZerosThenOne_tendsto_zero μ).div haz (ne_of_gt hzpos)
      simpa only [zero_div, Pi.div_def] using hdiv
    have hbin :
        Tendsto
          (fun A : ℕ =>
            returnBinaryEntropy
              (returnZerosThenOneMass μ A / returnAllZeroMass μ A))
          atTop (𝓝 0) := by
      have hcont :=
        (Real.binEntropy_continuous.tendsto (0 : ℝ)).comp hratio
      simpa only [returnBinaryEntropy_eq_binEntropy,
        Real.binEntropy_zero, Function.comp_def] using hcont
    have hprod :
        Tendsto
          (fun A : ℕ =>
            returnAllZeroMass μ A *
              returnBinaryEntropy
                (returnZerosThenOneMass μ A / returnAllZeroMass μ A))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using haz.mul hbin
    have hapos :
        ∀ᶠ A : ℕ in atTop, 0 < returnAllZeroMass μ A :=
      haz.eventually (eventually_gt_nhds hzpos)
    have heq :
        (fun A : ℕ => returnTailEntropy μ A) =ᶠ[atTop]
          (fun A : ℕ =>
            returnAllZeroMass μ A *
              returnBinaryEntropy
                (returnZerosThenOneMass μ A / returnAllZeroMass μ A)) := by
      filter_upwards [hapos] with A hA
      simp only [returnTailEntropy, if_neg (ne_of_gt hA)]
    exact hprod.congr' heq.symm

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnTailEntropy_nonneg
#print axioms Agafonov.Kamae1973.returnTailEntropy_le_star
#print axioms Agafonov.Kamae1973.returnTailEntropy_tendsto_zero
