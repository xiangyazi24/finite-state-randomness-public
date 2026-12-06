module
public import Agafonov.Algthermo.StorageGibbs.CenteredStability
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projection
@[expose] public section

/-!
# Matching presentations and reachable observations

The comparison argument from *Gibbs-generic likelihood ratios*, §4,
decomposes an observation into a reachable functional and a remainder
controlled by the centered word operator.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped Matrix BigOperators

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

/-- A word column regarded as a vector of the future space. -/
def futureVector (u : List (Fin b)) : futureSpace M :=
  ⟨futureColumn M u, Submodule.subset_span (Set.mem_range_self _)⟩

/-- The observation of a future column from the stationary-reachable row. -/
def reachableObservation (π : Fin d → ℝ) (w : List (Fin b)) :
    Module.Dual ℝ (futureSpace M) :=
  (rowObservation (π ᵥ* emissionProduct M w)).comp (futureSpace M).subtype

/-- The span of stationary-reachable observations on the future space. -/
def reachableObservations (π : Fin d → ℝ) : Submodule ℝ (Module.Dual ℝ (futureSpace M)) :=
  Submodule.span ℝ (Set.range (reachableObservation M π))

/-- The centered subspace lies inside the future space. -/
def centeredInclusion (π : Fin d → ℝ) : futureCentered M π →ₗ[ℝ] futureSpace M :=
  Submodule.inclusion (fun _ h => ((mem_futureCentered M).mp h).1)

/-- Every observation that kills the centered columns is reachable. -/
theorem mem_reachableObservations {π : Fin d → ℝ} {f : Module.Dual ℝ (futureSpace M)} :
    f ∈ reachableObservations M π ↔ ∀ v, f (centeredInclusion M π v) = 0 := by
  let U := reachableObservations M π
  let J := centeredInclusion M π
  have he : U.dualCoannihilator = J.range := by
    ext z
    rw [Submodule.mem_dualCoannihilator, LinearMap.mem_range]
    constructor
    · intro h
      have hz (w : List (Fin b)) :
          dotProduct (π ᵥ* emissionProduct M w) z.val = 0 :=
        h (reachableObservation M π w) (Submodule.subset_span (Set.mem_range_self _))
      exact ⟨⟨z.val, (mem_futureCentered M).mpr ⟨z.property,hz⟩⟩,rfl⟩
    · rintro ⟨v,rfl⟩ g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨w,rfl⟩
        exact ((mem_futureCentered M).mp v.property).2 w
      · simp
      · intro a c _ _ ha hc
        simp only [LinearMap.add_apply, ha, hc, add_zero]
      · intro c a _ ha
        simp [ha]
  have hu : J.range.dualAnnihilator = U := by
    rw [← he, Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [show reachableObservations M π = U from rfl, ← hu, Submodule.mem_dualAnnihilator]
  constructor
  · intro h v
    exact h (J v) ⟨v,rfl⟩
  · rintro h _ ⟨v,rfl⟩
    exact h v

/-- A bounded projection from the future space onto the centered
subspace, left inverse to the inclusion, exists by finite dimension. -/
theorem exists_centeredProjection (π : Fin d → ℝ) :
    ∃ P : futureSpace M →L[ℝ] futureCentered M π,
      ∀ v, P (centeredInclusion M π v) = v := by
  let J := centeredInclusion M π
  have hj : Function.Injective J := Submodule.inclusion_injective _
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl (p := J.range)
  refine ⟨(LinearMap.linearProjOfIsCompl Q J hj hQ).toContinuousLinearMap, fun v => ?_⟩
  exact LinearMap.linearProjOfIsCompl_apply_left Q J hj hQ v

/-- Remove the part of the row observation obtained from centered columns. -/
def removeCentered {π : Fin d → ℝ} (P : futureSpace M →L[ℝ] futureCentered M π)
    (f : Module.Dual ℝ (futureSpace M)) : Module.Dual ℝ (futureSpace M) :=
  f - f.comp ((centeredInclusion M π).comp P.toLinearMap)

/-- The resulting functional belongs to the reachable span. -/
theorem removeCentered_mem {π : Fin d → ℝ} (P : futureSpace M →L[ℝ] futureCentered M π)
    (hP : ∀ v, P (centeredInclusion M π v) = v)
    (f : Module.Dual ℝ (futureSpace M)) :
    removeCentered M P f ∈ reachableObservations M π := by
  apply (mem_reachableObservations M).mpr
  intro v
  simp [removeCentered,hP]

end

end Agafonov.Algthermo.StorageGibbs
