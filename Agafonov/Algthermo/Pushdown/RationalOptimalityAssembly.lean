module
public import Agafonov.Algthermo.PushdownHalfBarrier
public import Agafonov.Algthermo.PushdownBoundedInclusion
@[expose] public section

/-!
# Rational-rate witness assembly

The half barrier turns a finite-state lower bound and a bounded
pushdown upper bound into both of the required exact dimensions.

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov

/-- It suffices to construct a witness with the finite-state lower bound
and the pushdown upper bound in the two bounded timing classes. -/
theorem rationalOptimality_of_boundedRateWitness
    (hw : ∀ d : ℚ, 0 < d → d < 1 → ∃ x : Tape,
      (d : ℝ) ≤ fsDim false x ∧ ∀ τ, pdDim τ true false x ≤ (d : ℝ) / 2) :
    rationalOptimalityStatement := by
  intro d hpos hlt
  obtain ⟨x, hlow, hu⟩ := hw d hpos hlt
  have allUpper (τ : Timing) (bounded : Bool) :
      pdDim τ bounded false x ≤ (d : ℝ) / 2 := by
    cases bounded
    · exact (boundedInclusion x τ false).trans (hu τ)
    · exact hu τ
  have hfs : fsDim false x = (d : ℝ) := by
    apply le_antisymm _ hlow
    linarith [halfBarrier_holds.2 x .early true false, hu .early]
  refine ⟨x, hfs, ?_⟩
  intro τ bounded
  apply le_antisymm (allUpper τ bounded) _
  have h := halfBarrier_holds.2 x τ bounded false
  rw [hfs] at h
  linarith

end Agafonov.Algthermo.Pushdown
