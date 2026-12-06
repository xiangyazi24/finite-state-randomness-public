module
public import Agafonov.Algthermo.Affine.EntropyOrthogonalityNecessary
public import Agafonov.Algthermo.Affine.IdentityWindowApproximation
public import Agafonov.Algthermo.Affine.IdentityWindowLower
public import Agafonov.Algthermo.Affine.TruncatedOrthogonality
public import Agafonov.Algthermo.Affine.WindowRescaling
@[expose] public section

/-!
# Affine-past entropy and truncated windows

The finite-window estimates and the affine residual give the entropy
criteria in note 35, Theorem I and Corollaries B1–B2.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo

/-- A mask with zero affine-past entropy has zero cost for every window family. -/
theorem all_truncatedEntropy_zero {k : ℕ} (z : ℕ → Fin k)
    (hz : pastEntropy z = 0) (F : List AffineForm) : truncatedEntropy z F = 0 := by
  apply le_antisymm _ (truncatedEntropy_nonnegative z F)
  simpa only [hz, mul_zero] using truncatedEntropy_le_slope_sum_mul_pastEntropy z F

end Agafonov.Algthermo.Affine

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Affine

/-- Affine orthogonality is equivalent to zero affine-past entropy
on each finite mask alphabet. -/
theorem AffineEntropy_holds : AffineEntropyStatement := by
  intro k z
  exact ⟨pastEntropy_eq_zero_of_affineOrthogonal z,
    fun hz => affineOrthogonal_of_zero_truncatedEntropy z (all_truncatedEntropy_zero z hz)⟩

/-- The identity window has exactly the affine-past entropy, and the
finite family estimate and zero criterion hold for every mask. -/
theorem TruncatedEntropy_holds : TruncatedEntropyStatement := by
  intro k z
  refine ⟨le_antisymm (truncatedIdentity_le_pastEntropy z) (pastEntropy_le_truncatedIdentity z),
    truncatedEntropy_le_slope_sum_mul_pastEntropy z, ?_⟩
  exact ⟨affineOrthogonal_of_zero_truncatedEntropy z, fun hz =>
    all_truncatedEntropy_zero z (pastEntropy_eq_zero_of_affineOrthogonal z hz)⟩

end Agafonov.Algthermo
