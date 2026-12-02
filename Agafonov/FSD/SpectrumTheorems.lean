import Agafonov.FSD.SpectrumDimension
import Agafonov.FSD.SpectrumUniformity

/-!
# Rational spectrum and normality in logspace-uniform AC0

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
The same explicit sequence gives every rational dimension in the unit
interval and is normal at rate one.
-/

namespace Agafonov.FSD

/-- Every rational in the unit interval is realized by a logspace-uniform AC0 sequence. -/
theorem rationalDimensionACZero_holds : rationalDimensionACZeroStatement := by
  intro r hr h₁
  exact ⟨rationalSpectrumSequence r, spectrumCircuit_holds r hr h₁, spectrumDimension_holds r hr h₁⟩

/-- The rate-one spectrum sequence provides a normal sequence in logspace-uniform AC0. -/
theorem normalACZero_holds : normalACZeroStatement := by
  exact ⟨rationalSpectrumSequence 1, spectrumNormal_holds, spectrumCircuit_holds 1 (by norm_num) le_rfl⟩

end Agafonov.FSD

#print axioms Agafonov.FSD.rationalDimensionACZero_holds
#print axioms Agafonov.FSD.normalACZero_holds
