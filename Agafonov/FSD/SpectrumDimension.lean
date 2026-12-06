module
public import Agafonov.FSD.SpectrumEntropy
public import Agafonov.FSD.SpectrumFrequencies
public import Agafonov.FSD.UniformGambler
@[expose] public section

/-!
# Dimension of the explicit spectrum sequence

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 6.2.
Sliding convergence identifies the entropy of every empirical profile.
The uniform-law transport identifies the resulting dimension with the
dimension defined by rational-account gamblers.
-/

namespace Agafonov.FSD

/-- The explicit sequence at any rational rate in the unit interval has that dimension. -/
theorem spectrumDimension_holds : spectrumDimensionStatement := by
  intro r hr h₁
  change paperDim {rationalSpectrumSequence r} = _
  rw [uniformDimension_holds (rationalSpectrumSequence r)]
  exact dimension_of_spectrumMass _ (r : ℝ) (fun k w => by
    have h := spectrumFrequencies_tendsto r hr h₁ k w
    unfold spectrumMass
    simp only [Function.comp_def]
    by_cases hw : w = (fun _ => 0)
    · simpa only [ite_eq_left hw, mul_one] using h
    · simpa only [ite_eq_right hw, mul_zero, add_zero] using h)

end Agafonov.FSD
