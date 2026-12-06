module
public import Agafonov.Algthermo.NormalOutputAssembly
public import Agafonov.Algthermo.Affine.EntropicBias
public import Agafonov.Algthermo.Affine.EntropyTheorems
@[expose] public section

/-!
# Ordinary normality of a selected sequence

The affine-past entropy criterion and entropic bias establish universal
ordinary normal output (note 35, Theorem IV).
-/

namespace Agafonov.Algthermo

/-- Universal ordinary normal output is characterized by the
affine-past entropy of the range mask. -/
theorem NormalOutput_holds : NormalOutputStatement :=
  normalOutput_of_entropy_theorems AffineEntropy_holds EntropicBias_holds

end Agafonov.Algthermo
