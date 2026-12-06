module
public import Agafonov.Algthermo.EnergyPressure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
@[expose] public section

/-!
# One-counter pinning and continuous loss of normality

The free-start counter and the hard wall of *Partition functions of finite-state
energies and loss of normality*, §6. Both use unit binary increments. Only
positive times at the global minimum receive the reward in the free-start energy.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Height after the first i steps, starting at zero. -/
def walkHeight (w : List (Fin 2)) (i : ℕ) : ℤ :=
  ((w.take i).map fun a => if a = 0 then (-1 : ℤ) else 1).sum

/-- Free-start reward for visits at positive times to the lowest level of the whole word. -/
def pinningEnergy (ε : ℝ) (w : List (Fin 2)) : ℝ :=
  ε * ((Finset.range w.length).filter fun i =>
    ∀ j ≤ w.length, walkHeight w (i + 1) ≤ walkHeight w j).card

/-- The hard wall permits only words whose heights all stay nonnegative. -/
def hardWallPartition (ε β : ℝ) (n : ℕ) : ℝ :=
  ∑ v : Fin n → Fin 2, if ∀ j ≤ n, 0 ≤ walkHeight (List.ofFn v) j then
    (2 : ℝ) ^ (β * pinningEnergy ε (List.ofFn v)) else 0

/-- Closed form from the excursion generating function. -/
def pinningFreePressure (ε β : ℝ) : ℝ :=
  if β ≤ 1 / ε then 1 else β * ε - logBits ((2 : ℝ) ^ (β * ε) - 1) / 2

/-- Free and hard-wall pressures, the normal interval, and the order of the transition. -/
def PinningPressureStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    let A := pinningEnergy ε
    let P := wordPressure A
    let c := 1 / ε
    IsWordEnergy A ∧ uniformMeanEnergy A = 0 ∧
      (∀ w, uniformMeanEnergy A * w.length ≤ A w) ∧
      (∀ β, P β = pinningFreePressure ε β ∧
        Tendsto (fun n : ℕ => logBits (hardWallPartition ε β n) / n) atTop (𝓝 (P β))) ∧
      normalTemperatures A = Set.Iic c ∧ ContDiff ℝ 1 P ∧
      ¬ DifferentiableAt ℝ (deriv P) c

/-- Equilibrium sequences below, at and above the free counter's critical temperature. -/
def PinningEquilibriumStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    let A := pinningEnergy ε
    let P := wordPressure A
    let c := 1 / ε
    let α := LetterDistribution.uniform 2 (by decide)
    (∀ β ≤ c, UniformUniqueEquilibrium A β ∧
      ∀ x, IsEquilibriumSequence A β x ↔ IsNormal x) ∧
    (∀ β > c, (∃ x, IsEquilibriumSequence A β x) ∧
      ∀ x, IsEquilibriumSequence A β x →
        finiteStateDimension α x = P β - β * deriv P β ∧
        finiteStateStrongDimension α x = P β - β * deriv P β ∧
        P β - β * deriv P β < 1) ∧
    Tendsto (fun β => P β - β * deriv P β) (nhdsWithin c (Set.Ioi c)) (𝓝 1)

end
end Agafonov.Algthermo
