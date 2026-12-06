module
public import Agafonov.Algthermo.AutomatonEnergy
@[expose] public section

/-!
# First returns and active channel variances

The negative-temperature criterion in §5 of *Partition functions of finite-state
energies and loss of normality*. The state clusters and their orbits are read from
the Boolean supports of the original automaton. Return-block expectations use the
iid law assigning a return word y mass b to the power minus its length.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Support of a product restricted throughout to a specified set of states. -/
def WeightedEdges.supports {b d : ℕ} (M : WeightedEdges b d) (J : Finset (Fin d))
    (w : List (Fin b)) (i j : Fin d) : Prop :=
  ∃ q, M.Legal w q ∧ (∀ t, q t ∈ J) ∧ q 0 = i ∧ q (Fin.last w.length) = j

/-- A strongly connected component admitting an internal path on every word. -/
def WeightedEdges.CompleteComponent {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) : Prop :=
  let reaches := fun i j => ∃ w, M.supports Finset.univ w i j
  (∃ i, J = Finset.univ.filter (fun j => reaches i j ∧ reaches j i)) ∧
    ∀ w, ∃ i j, M.supports J w i j

/-- On each complete component the marker support is idempotent and lies in
every principal two-sided ideal of the nonempty-word support semigroup. -/
def WeightedEdges.ReturnMarker {b d : ℕ} (M : WeightedEdges b d) (v : List (Fin b)) : Prop :=
  v ≠ [] ∧ ∀ J, M.CompleteComponent J →
    M.supports J v = M.supports J (v ++ v) ∧
    ∀ w : List (Fin b), w ≠ [] → ∃ u t, M.supports J v = M.supports J (u ++ w ++ t)

/-- First return words end in v with no earlier completed occurrence of v. -/
def FirstReturnWord {b : ℕ} (v y : List (Fin b)) : Prop :=
  (∃ u, y = u ++ v) ∧ ∀ u t, y = u ++ v ++ t → t = []

/-- A cluster is a distinct nonempty row of the marker's Boolean support inside J. -/
def WeightedEdges.columnClusters {b d : ℕ} (M : WeightedEdges b d) (J : Finset (Fin d))
    (v : List (Fin b)) : Finset (Finset (Fin d)) :=
  ((J.image fun i => J.filter (M.supports J v i)).erase ∅)

/-- Orbit under permutations induced by concatenating first return words. -/
def WeightedEdges.returnOrbit {b d : ℕ} (M : WeightedEdges b d) (J : Finset (Fin d))
    (v : List (Fin b)) (C : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  (M.columnClusters J v).filter fun D =>
    ∃ Y : List (List (Fin b)), (∀ y ∈ Y, FirstReturnWord v y) ∧
      ∃ i ∈ C, ∃ j ∈ D, M.supports J Y.flatten i j

/-- Expectation on n iid return words. The observable sees their concatenation. -/
def returnExpectation {b : ℕ} (v : List (Fin b)) (n : ℕ) (f : List (Fin b) → ℝ) : ℝ :=
  ∑' Y : Fin n → {y : List (Fin b) // FirstReturnWord v y},
    let w := (List.ofFn fun i => (Y i).val).flatten
    ((b : ℝ) ^ w.length)⁻¹ * f w

/-- The orbit-averaged channel energy. From each starting cluster the entire
nonzero block goes to its unique terminal cluster. -/
def WeightedEdges.orbitEnergy {b d : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (J : Finset (Fin d)) (O : Finset (Finset (Fin d))) (w : List (Fin b)) : ℝ :=
  if w.isEmpty then 0 else
    (∑ C ∈ O, M.runSize mode w (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J)) / O.card

/-- A class is active when its average energy per return block equals the
uniform input's per-letter energy times the mean return length. -/
def WeightedEdges.ActiveOrbit {b d : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (v : List (Fin b)) (c : Finset (Fin d) × Finset (Finset (Fin d))) : Prop :=
  M.CompleteComponent c.1 ∧
    (∃ C ∈ M.columnClusters c.1 v, c.2 = M.returnOrbit c.1 v C) ∧
    liminf (fun n : ℕ => returnExpectation v n (M.orbitEnergy mode c.1 c.2) / n) atTop =
      uniformMeanEnergy (M.energy mode) * returnExpectation v 1 (fun y => y.length)

/-- A single probability vector on active classes has sublinear variance
along a subsequence of return-block counts. The random total letter length
is subtracted inside the observable. -/
def WeightedEdges.SublinearChannelVariance {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (v : List (Fin b)) : Prop :=
  let classes := Finset.univ.filter (M.ActiveOrbit mode v)
  ∃ τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ,
    (∀ c ∈ classes, 0 ≤ τ c) ∧ (∑ c ∈ classes, τ c) = 1 ∧
    let F := fun w : List (Fin b) =>
      (∑ c ∈ classes, τ c * M.orbitEnergy mode c.1 c.2 w) -
        uniformMeanEnergy (M.energy mode) * w.length
    liminf (fun n : ℕ =>
      returnExpectation v n (fun w => (F w - returnExpectation v n F) ^ 2) / n) atTop = 0

/-- Common markers exist, and for every admissible marker and both semirings
the active-class variance condition is precisely the intrinsic word bound. -/
def ChannelVarianceCriterionStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
    (∃ v, M.ReturnMarker v) ∧ ∀ v, M.ReturnMarker v → ∀ mode,
      M.SublinearChannelVariance mode v ↔
        ∀ w : List (Fin b), uniformMeanEnergy (M.energy mode) * w.length ≤ M.energy mode w

end
end Agafonov.Algthermo
