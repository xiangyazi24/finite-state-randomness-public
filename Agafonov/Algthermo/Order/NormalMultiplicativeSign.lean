module
public import Agafonov.Algthermo.Order.PrimeMomentConvergence
public import Agafonov.Algthermo.Order.PrimeMomentMesh
public import Agafonov.Algthermo.Order.BinarySignNormality
public import Agafonov.Algthermo.SelectorNormalRuns
@[expose] public section

/-!
# Existence of a normal completely multiplicative sign

For item 7, Theorem 2, independent prime signs give every shifted
sign moment almost surely. The finite-shift normality theorem restores
the zero-indexed tape after the positive-index moment calculation.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators

/-- There is a normal tape whose positive letters multiply as signs. -/
theorem exists_normal_multiplicative_sign :
    ∃ x : ℕ → Fin 2, IsNormal x ∧
      ∀ m n : ℕ, 0 < m → 0 < n → x (m*n) = x m + x n := by
  have H : ∀ᵐ z ∂primeBitMeasure, ∀ S : Finset ℕ, S.Nonempty →
      Tendsto (scalarCesaro (fun n => primeShiftMoment S n z)) atTop (𝓝 0) := by
    apply ae_all_iff.mpr
    intro S
    by_cases hS : S.Nonempty
    · filter_upwards [ae_primeShiftMoment_dyadic S hS] with z hz _
      apply scalarCesaro_of_dyadic_multiples _ 1 _ hz
      intro n
      unfold primeShiftMoment
      rw [Finset.abs_prod]
      apply le_of_eq
      apply Finset.prod_eq_one
      intro s _
      unfold kernelLetterSign
      split_ifs <;> norm_num
    · exact Eventually.of_forall (fun z h => (hS h).elim)
  obtain ⟨z, hz⟩ := H.exists
  let x := primeBitTape z
  refine ⟨x, (selectorNormal_shift_iff (by decide : 0 < 2) x 1).mp ?_, fun _ _ => primeBitTape_mul z⟩
  apply normal_of_binary_sign_moments
  intro S hS
  simpa [primeShiftMoment, x, Nat.add_comm 1] using hz S hS

end Agafonov.Algthermo.Order
