module
public import Agafonov.Algthermo.CounterPinning
@[expose] public section

/-!
# The pointwise return-density spectrum of a walk above a hard wall

The microcanonical theorem of *Partition functions of finite-state energies and
loss of normality*, §6. Empirical measures retain a mark at exactly the steps
ending at the wall. The entropy in the variational equality is the entropy of
the marked process.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section

/-- The one-sided walk never falls below its starting point. -/
def StaysAboveWall (x : ℕ → Fin 2) : Prop :=
  ∀ n, 0 ≤ walkHeight (prefixList x n) n

/-- The step at time t is marked precisely when it ends at height zero. -/
def wallLift (x : ℕ → Fin 2) (t : ℕ) : Fin 2 × Bool :=
  (x t, decide (walkHeight (prefixList x (t + 1)) (t + 1) = 0))

/-- Return count per step through length n. -/
def returnDensity (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun t => (wallLift x t).2 = true)).card : ℝ) / n

/-- Every empirical limit of the marked tape is a maximizing measure for
the local return reward on the hard-wall subshift. -/
def WallEquilibrium (ε β : ℝ) (x : ℕ → Fin 2) : Prop :=
  StaysAboveWall x ∧ ∀ S μ, IsLimitProfile (wallLift x) S μ →
    let markMass := ∑ a : Fin 2, μ.law 1 (fun _ => (a,true))
    μ.entropyRate / Real.log 2 + β * ε * markMass = pinningFreePressure ε β

/-- Entropy of the return-density level r, in bits. The coefficient of the
logarithm at r=1/2 is zero. -/
def wallEntropy (r : ℝ) : ℝ :=
  (1 - r) * (1 + logBits (1 - r)) - (1 / 2 - r) * logBits (1 - 2 * r)

/-- The two dimension bounds use opposite return-density extrema. In the
localized regime equality characterizes equilibrium of the marked lift. -/
def WallMicrocanonicalStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ x : ℕ → Fin 2, StaysAboveWall x →
    let α := LetterDistribution.uniform 2 (by decide)
    let D := finiteStateDimension α x
    let U := finiteStateStrongDimension α x
    let f := returnDensity x
    U ≤ wallEntropy (liminf f atTop) ∧ D ≤ wallEntropy (limsup f atTop) ∧
    (∀ r : ℝ, r ∈ Set.Ioo 0 (1 / 2) → Tendsto f atTop (𝓝 r) →
      let β := logBits (2 * (1 - r) / (1 - 2 * r)) / ε
      (D = wallEntropy r ↔ WallEquilibrium ε β x) ∧
        (WallEquilibrium ε β x → U = wallEntropy r)) ∧
    (IsNormal x ↔ ∀ β ≤ 1 / ε, WallEquilibrium ε β x) ∧
    (IsNormal x ↔ ∃ β ≤ 1 / ε, WallEquilibrium ε β x) ∧
    (IsNormal x → Tendsto f atTop (𝓝 0))

end
end Agafonov.Algthermo
