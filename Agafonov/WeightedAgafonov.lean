module
public import Agafonov.WeightedSelectionDensity
@[expose] public section

/-!
# Agafonov preservation for arbitrary full-support Bernoulli laws

Every finite deterministic pre-read selector preserves weighted normality when
its exact output is infinite. The input may use arbitrary real letter weights;
no rationality, strong connectivity, fairness or positive density is assumed.
-/
namespace Agafonov
noncomputable section

/-- Full-support weighted Agafonov preservation, with the existing exact selector semantics. -/
theorem weighted_agafonov {b : ℕ} {Q : Type*} [Fintype Q]
    (α : LetterDistribution b) (hα : α.FullSupport) (M : Selector (Fin b) Q)
    {x y : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (hI : M.InfiniteOutput x) (hy : M.Produces x y) : IsWeightedNormal α y := by
  classical
  apply weightedNormal_of_suffix_collective (M.simplyWeightedNormal_output α hα hx hI hy)
  intro m _ u hJ z hz
  exact (M.comp (suffixSelector u)).simplyWeightedNormal_output α hα hx
    (Selector.InfiniteOutput.comp hy hI hJ) (hy.comp hz)

/-- Infinite exact output exists uniquely and is weighted normal. -/
theorem existsUnique_weightedNormal_output {b : ℕ} {Q : Type*} [Fintype Q]
    (α : LetterDistribution b) (hα : α.FullSupport) (M : Selector (Fin b) Q)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (hI : M.InfiniteOutput x) :
    ∃! y : ℕ → Fin b, M.Produces x y ∧ IsWeightedNormal α y := by
  obtain ⟨y, hy⟩ := hI.exists_produces
  refine ⟨y, ⟨hy, weighted_agafonov α hα M hx hI hy⟩, ?_⟩
  intro z hz
  exact hz.1.unique hy hI

end
end Agafonov
