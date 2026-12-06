module
public import Agafonov.FairPresentationNormalization
public import Agafonov.SchnorrStimm
public import Agafonov.WeightedSchnorrStimm
@[expose] public section

/-! Thin transfers of already checked dichotomies. Slurm 6276 checked this module and its endpoints. -/
namespace Agafonov.MultiplierPresentation
noncomputable section
variable {b : ℕ} {Q : Type u} [Fintype Q]

/-- The source-style start-capital presentation inherits the existing uniform theorem. -/
theorem uniform_schnorr_stimm_dichotomy (M : MultiplierPresentation (Fin b) Q)
    (hM : M.IsUniformMartingale) (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : IsNormal x) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      M.capital M.start (prefixList x n) = M.capital M.start (prefixList x (n + 1))) ∨
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      M.capital M.start (prefixList x n) ≤ r ^ n) := by
  simpa only [M.toNonnegativeGambler_capital_start hM] using
    (M.toNonnegativeGambler hM).schnorr_stimm_dichotomy hb x hx

/-- Full support enters only through the existing weighted normal-input theorem. -/
theorem weighted_schnorr_stimm_dichotomy (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) (hM : M.IsWeightedMartingale p) (hp : p.FullSupport)
    (x : ℕ → Fin b) (hx : IsWeightedNormal p x) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      M.capital M.start (prefixList x n) = M.capital M.start (prefixList x N)) ∨
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      M.capital M.start (prefixList x n) ≤ r ^ n) := by
  simpa only [WeightedGambler.EventuallyConstant, WeightedGambler.ExponentialLoss,
    M.toWeightedGambler_capital_start p hM] using
    (M.toWeightedGambler p hM).schnorr_stimm_dichotomy hp hx

end
end Agafonov.MultiplierPresentation
