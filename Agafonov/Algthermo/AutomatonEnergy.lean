module
public import Agafonov.Algthermo.EnergyPressure
@[expose] public section

/-!
# Complete weighted automata and finite-temperature transitions

Run weights, matrix-product and max-plus energies, and the intrinsic endpoint
classification in §§3–5 of *Partition functions of finite-state energies and loss
of normality*. Every state is initial and final.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- An absent edge has weight `none`; every other edge has a finite real weight. -/
structure WeightedEdges (b d : ℕ) where
  weight : Fin d → Fin b → Fin d → Option ℝ

/-- A legal path on a prescribed word has one more state than letters. -/
def WeightedEdges.Legal {b d : ℕ} (M : WeightedEdges b d) (w : List (Fin b))
    (q : Fin (w.length + 1) → Fin d) : Prop :=
  ∀ i : Fin w.length, (M.weight (q i.castSucc) (w.get i) (q i.succ)).isSome

/-- Completeness requires an actual path for each nonempty input word. -/
def WeightedEdges.Complete {b d : ℕ} (M : WeightedEdges b d) : Prop :=
  ∀ w : List (Fin b), ∃ q, M.Legal w q

/-- Sum-product uses the logarithm of the summed exponential weights; tropical
aggregation uses the maximum of the individual run weights. -/
inductive EnergyAggregation where
  | matrixProduct
  | tropical

/-- Size of a restricted path family, counting different paths separately.
The value on an empty family is unused for channel energies. -/
def WeightedEdges.runSize {b d : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (w : List (Fin b)) (allow : (Fin (w.length + 1) → Fin d) → Prop) : ℝ :=
  let runs := Finset.univ.filter fun q => M.Legal w q ∧ allow q
  let wt := fun (q : Fin (w.length + 1) → Fin d) =>
    ∑ i : Fin w.length, (M.weight (q i.castSucc) (w.get i) (q i.succ)).getD 0
  match mode with
  | .matrixProduct => logBits (∑ q ∈ runs, (2 : ℝ) ^ wt q)
  | .tropical => sSup (wt '' (runs : Set _))

/-- Finite word energy of a complete weighted automaton, normalized at the empty word. -/
def WeightedEdges.energy {b d : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (w : List (Fin b)) : ℝ :=
  if w.isEmpty then 0 else M.runSize mode w (fun _ => True)

/-- One-sided finite-state classification, including phase coexistence and the
intrinsic wordwise deficit criterion. -/
def FiniteStateTransitions {b : ℕ} (A : List (Fin b) → ℝ) : Prop :=
  let N := normalTemperatures A
  let P := wordPressure A
  let m := uniformMeanEnergy A
  let someNeg := ∃ t : ℝ, t < 0 ∧ t ∈ N
  let allNeg := ∀ t : ℝ, t < 0 → t ∈ N
  let wordBound := ∀ w : List (Fin b), m * w.length ≤ A w
  IsWordEnergy A ∧
    (N ∩ Set.Ioi 0 = ∅ ∨ (∃ c : ℝ, 0 < c ∧ N ∩ Set.Ioi 0 = Set.Ioc 0 c) ∨
      N ∩ Set.Ioi 0 = Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t → (∃ c ∈ N, t < c) → UniformUniqueEquilibrium A t) ∧
    (∀ c : ℝ, 0 < c → IsGreatest N c →
      HasDerivWithinAt P m (Set.Iic c) c ∧
      (∃ r : ℝ, m < r ∧ HasDerivWithinAt P r (Set.Ici c) c) ∧
      ∃ μ, IsEnergyEquilibrium A c μ ∧ ¬ IsUniformCylinderLaw μ ∧
        μ.entropyRate / Real.log 2 < logBits b) ∧
    (someNeg ↔ allNeg) ∧ (someNeg ↔ wordBound) ∧
    (someNeg → ∀ t : ℝ, t < 0 → UniformUniqueEquilibrium A t)

/-- Endpoint classification for real nonnegative matrix products represented by their runs. -/
def MatrixPressureTransitionsStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
    FiniteStateTransitions (M.energy .matrixProduct)

/-- The same classification for complete max-plus automata. -/
def TropicalPressureTransitionsStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
    FiniteStateTransitions (M.energy .tropical)

end
end Agafonov.Algthermo
