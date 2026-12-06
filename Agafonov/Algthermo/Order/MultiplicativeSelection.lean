module
public import Agafonov.Algthermo.Order.MultiplicativeKernel
public import Agafonov.Algthermo.Order.MultiplicativeOrthogonality
public import Agafonov.Algthermo.Order.NullKernelCharacterization
public import Agafonov.Algthermo.Order.SignOrthogonalSelection
@[expose] public section

/-!
# Selection by a normal multiplicative sign

In item 7, Theorem 4 the sign tape controls the choice in each pair.
Its affine orthogonality gives preservation at infinite order, and the
block kernel supplies a counterexample at each positive finite order.
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Order Agafonov.Kamae1973

/-- A normal completely multiplicative sign gives a selector that
preserves infinite order and fails at every finite positive order. -/
theorem MultiplicativeSelection_holds : MultiplicativeSelectionStatement := by
  intro f hf hm
  refine ⟨pair_preserves_all_of_signOrthogonal f (affineOrthogonal_multiplicativeSign f hm), ?_⟩
  intro h b hh hb
  have hpositive : ∀ j ∈ (some h : Option ℕ), 0 < j := by
    intro j hj
    have heq : h = j := by simpa using hj
    simpa only [← heq] using hh
  exact exists_nonnormal_output_of_biasedKernel (pairEnumerator_strictMono f) hpositive
    (biasedKernel_multiplicativePair f hf hm h hh) b hb

end Agafonov.Algthermo
