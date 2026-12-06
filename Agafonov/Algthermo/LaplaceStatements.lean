module
public import Agafonov.Algthermo.StorageRun
@[expose] public section

/-!
# Aligned bounds for the Laplace predictor

Finite-word and limiting aligned entropy specifications used in the
finite-state dimension argument of Bourke, Hitchcock and Vinodchandran
(2005), Lemma 5.6.
-/

namespace Agafonov.Algthermo.Storage

/-- The aligned log-loss estimate and the separate charge for a partial
block of the Laplace predictor with capacity M. -/
def LaplaceAlignedEstimate (k M : ℕ) (μ : Mass) : Prop :=
  ∀ (N : ℕ) (w : Word), 1 ≤ N → w.length = N * k →
    0 < μ w ∧ logBits (1 / μ w) ≤ N * alignedEntropy w k N +
      (((N + M - 1) / M : ℕ) : ℝ) * (2 : ℝ) ^ k * logBits (M + (2 : ℝ) ^ k) ∧
    ∀ v : Word, v.length < k → μ w / (M + (2 : ℝ) ^ k) ≤ μ (w ++ v)

/-- A rational Laplace predictor is uniform over all aligned input words
and bounds the cost of a following fragment. -/
def laplaceSuperblockStatement : Prop :=
  ∀ k M : ℕ, 1 ≤ k → 1 ≤ M → ∃ μ ∈ fsMasses, LaplaceAlignedEstimate k M μ

/-- The lower and upper aligned block rates bound the corresponding
finite-state dimensions. -/
def alignedEntropyDimensionStatement : Prop :=
  ∀ (x : Tape) (k : ℕ), 1 ≤ k →
    fsDim false x ≤ lowerBlockEntropy x k ∧ fsDim true x ≤ upperBlockEntropy x k

end Agafonov.Algthermo.Storage
