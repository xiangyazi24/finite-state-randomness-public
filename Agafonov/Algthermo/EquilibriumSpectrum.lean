module
public import Agafonov.Algthermo.AutomatonEnergy
@[expose] public section

/-!
# Dimension jump at a finite positive endpoint

The dimension corollary for both matrix-product and tropical energies, from the
dimension corollaries in *Partition functions of finite-state energies and loss
of normality*. Dimensions are normalized by the logarithm of the alphabet size.
-/

namespace Agafonov.Algthermo
open Filter Topology
noncomputable section

/-- Dimension jump, limiting dimension and coexistence entropy at the positive
endpoint. The dimension infimum is over actual equilibrium tapes. -/
def FiniteStateDimensionJumpStatement : Prop :=
  ∀ (b d : ℕ) (hb : 2 ≤ b) (M : WeightedEdges b d), M.Complete → ∀ mode,
    let A := M.energy mode
    let P := wordPressure A
    let α := LetterDistribution.uniform b (by omega)
    let infDim := fun β => sInf {r : ℝ | ∃ x, IsEquilibriumSequence A β x ∧
      r = finiteStateDimension α x}
    (∀ β : ℝ, 0 < β → ∃ x, IsEquilibriumSequence A β x) ∧
    ∀ c : ℝ, 0 < c → IsGreatest (normalTemperatures A) c →
      let δ := c * (derivWithin P (Set.Ici c) c - uniformMeanEnergy A)
      0 < δ ∧ (∀ β > c, ∀ x, IsEquilibriumSequence A β x →
        finiteStateDimension α x ≤ finiteStateStrongDimension α x ∧
        finiteStateStrongDimension α x ≤ 1 - δ / logBits b) ∧
      Tendsto infDim (nhdsWithin c (Set.Ioi c)) (𝓝 (1 - δ / logBits b)) ∧
      ∃ μ, IsEnergyEquilibrium A c μ ∧ μ.entropyRate / Real.log 2 = logBits b - δ

end
end Agafonov.Algthermo
