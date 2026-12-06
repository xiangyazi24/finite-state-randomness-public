module
public import Agafonov.Target
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

/-!
# Gibbs-generic hidden Markov likelihood ratios

Finite hidden Markov word probabilities and the Hölder–Gibbs cylinder property
in *Gibbs-generic likelihood ratios*, §§1–3. Exponentials use natural units.
-/

namespace Agafonov.Algthermo
open Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section

/-- Shift by n places on the one-sided full shift. -/
def tapeShift {b : ℕ} (n : ℕ) (x : ℕ → Fin b) : ℕ → Fin b := fun i => x (n + i)

/-- A word cylinder's probability in ordinary real coordinates. -/
def cylinderProbability {b : ℕ} (μ : Measure (ℕ → Fin b)) (w : List (Fin b)) : ℝ :=
  (μ {x | prefixList x w.length = w}).toReal

/-- Genericity uses all starts i below N, including windows crossing N. -/
def CylinderGeneric {b : ℕ} (μ : Measure (ℕ → Fin b)) (x : ℕ → Fin b) : Prop :=
  ∀ w, Tendsto (fun n : ℕ => (blockCount x w n : ℝ) / n) atTop (𝓝 (cylinderProbability μ w))

/-- Two-sided cylinder estimates at the specified potential, pressure and constant. -/
def GibbsCylinderBound {b : ℕ} (μ : Measure (ℕ → Fin b)) (φ : (ℕ → Fin b) → ℝ)
    (p K : ℝ) : Prop :=
  ∀ (x : ℕ → Fin b) (n : ℕ), 0 < n →
    let e := Real.exp ((∑ i ∈ Finset.range n, φ (tapeShift i x)) - n * p)
    e / K ≤ cylinderProbability μ (prefixList x n) ∧
      cylinderProbability μ (prefixList x n) ≤ K * e

/-- Hölder variation and the two-sided multiplicative Gibbs bound on every cylinder. -/
def HolderGibbsLaw {b : ℕ} (μ : Measure (ℕ → Fin b)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving (tapeShift 1) μ μ ∧
    ∃ (φ : (ℕ → Fin b) → ℝ) (p C θ K : ℝ), 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ 1 ≤ K ∧
      (∀ (n : ℕ), 0 < n → ∀ x y, prefixList x n = prefixList y n →
        |φ x - φ y| ≤ C * θ ^ n) ∧ GibbsCylinderBound μ φ p K

/-- The ordered matrix product on a word, with identity on the empty word. -/
def emissionProduct {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (w : List (Fin b)) : Matrix (Fin d) (Fin d) ℝ := (w.map M).prod

/-- Word mass obtained by summing the final state against the all-ones vector. -/
def emissionMass {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (α : Fin d → ℝ) (w : List (Fin b)) : ℝ :=
  ∑ i, ∑ j, α i * emissionProduct M w i j

/-- A finite hidden Markov presentation, allowing an arbitrary initial probability vector. -/
structure HiddenMarkovPresentation (b d : ℕ) where
  emission : Fin b → Matrix (Fin d) (Fin d) ℝ
  nonneg : ∀ a i j, 0 ≤ emission a i j
  stochastic : ∀ i, (∑ a, ∑ j, emission a i j) = 1
  initial : Fin d → ℝ
  initial_nonneg : ∀ i, 0 ≤ initial i
  initial_sum : ∑ i, initial i = 1

/-- Boundedness and convergence along *every* generic tape, including exceptional
generic tapes outside sets of full measure. -/
def GibbsLikelihoodConvergenceStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → ∀ (μ : Measure (ℕ → Fin b)), HolderGibbsLaw μ →
    ∀ (H : HiddenMarkovPresentation b d) (x : ℕ → Fin b), CylinderGeneric μ x →
      let R := fun n : ℕ => emissionMass H.emission H.initial (prefixList x n) /
        cylinderProbability μ (prefixList x n)
      (∃ L : ℝ, 0 ≤ L ∧ Tendsto R atTop (𝓝 L)) ∧ BddAbove (Set.range R)

/-- Substochastic families with exponentially little weight on a typical set
are exponentially suppressed relative to every Gibbs-generic prefix. -/
def GenericSuppressionStatement : Prop :=
  ∀ (b d : ℕ), 2 ≤ b → 0 < d → ∀ (μ : Measure (ℕ → Fin b)), HolderGibbsLaw μ →
    ∀ M : Fin b → Matrix (Fin d) (Fin d) ℝ, (∀ a i j, 0 ≤ M a i j) →
    (∀ i, (∑ a, ∑ j, M a i j) ≤ 1) →
    ∀ (E : (n : ℕ) → Finset (Fin n → Fin b)) (A c : ℝ), 0 < A → 0 < c →
      Tendsto (fun n => ∑ w ∈ E n, cylinderProbability μ (List.ofFn w)) atTop (𝓝 1) →
      (∀ n : ℕ, 0 < n → (∑ w ∈ E n, emissionMass M (fun _ => 1) (List.ofFn w)) ≤
        A * Real.exp (-c * n)) →
      ∀ x, CylinderGeneric μ x → ∀ᶠ n : ℕ in atTop,
        emissionMass M (fun _ => 1) (prefixList x n) ≤
          Real.exp (-c * n / 8) * cylinderProbability μ (prefixList x n)

end
end Agafonov.Algthermo
