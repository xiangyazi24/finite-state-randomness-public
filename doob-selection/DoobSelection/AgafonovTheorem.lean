import DoobSelection.Theorem
import DoobSelection.CoreCompatibility

/-! The measure theorem instantiated for the unchanged production selector. -/
namespace Agafonov.Selector
open MeasureTheory
variable {α : Type*} {Q : Type*} [Fintype α] [DecidableEq α]
variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem doob_partial_measure_le (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) {s : Set (ℕ → α)} (hs : NullMeasurableSet s (DoobSelection.bernoulli μ)) :
    DoobSelection.bernoulli μ (DoobSelection.selectedPreimage M.toDoobSelection s) ≤
      DoobSelection.bernoulli μ s :=
  DoobSelection.measure_selectedPreimage_le_null μ M.toDoobSelection hs

theorem doob_measure_preservation (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (h : ∀ᵐ x ∂DoobSelection.bernoulli μ, M.InfiniteOutput x)
    {s : Set (ℕ → α)} (hs : NullMeasurableSet s (DoobSelection.bernoulli μ)) :
    DoobSelection.bernoulli μ (DoobSelection.selectedPreimage M.toDoobSelection s) =
      DoobSelection.bernoulli μ s := by
  apply DoobSelection.measure_selectedPreimage_eq_of_ae_infinite_null μ M.toDoobSelection _ hs
  filter_upwards [h] with x hx
  exact (M.toDoobSelection_infiniteOutput_iff x).mpr hx

#print axioms doob_partial_measure_le
#print axioms doob_measure_preservation
end Agafonov.Selector
