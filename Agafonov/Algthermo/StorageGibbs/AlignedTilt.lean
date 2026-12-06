module
public import Agafonov.Algthermo.StorageGibbs.CylinderMarginals
public import Agafonov.Algthermo.StorageGibbs.PrefixObservation
public import Agafonov.Algthermo.StorageGibbs.EmissionMarginals
@[expose] public section

/-!
# Aligned block tilts and their finite expectations

Over fixed-length concatenations, tilted matrices multiply and
stationary reference score expectations add. These facts implement
the discriminator for *Gibbs-generic likelihood ratios*, §3.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators Matrix

noncomputable section

/-- The sum of one block score over a fixed number of successive blocks. -/
def alignedScore {b : ℕ} (L : ℕ) (F : List (Fin b) → ℝ) : ℕ → List (Fin b) → ℝ
  | 0, _ => 0
  | k+1,w => F (w.take L) + alignedScore L F k (w.drop L)

private theorem alignedScore_append {b : ℕ} (L : ℕ) (F : List (Fin b) → ℝ)
    (k : ℕ) (u v : List (Fin b)) (hu : u.length = L) :
    alignedScore L F (k+1) (u++v) = F u + alignedScore L F k v := by
  subst L
  simp [alignedScore]

/-- Stationarity preserves the expectation of the score at each
aligned block, including blocks after a positive-length prefix. -/
theorem alignedScore_expectation {b : ℕ} (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (tapeShift 1) μ μ) (L : ℕ) (F : List (Fin b) → ℝ) (k : ℕ) :
    (∑ w : Fin (k*L) → Fin b, cylinderProbability μ (List.ofFn w) *
      alignedScore L F k (List.ofFn w)) =
      k * (∑ u : Fin L → Fin b, cylinderProbability μ (List.ofFn u) * F (List.ofFn u)) := by
  induction k with
  | zero => simp [alignedScore]
  | succ k ih =>
      have he : (k+1)*L = L+k*L := by rw [Nat.add_mul]; simp [Nat.add_comm]
      rw [he, wordSum_split (fun w => cylinderProbability μ w * alignedScore L F (k+1) w) L (k*L)]
      simp_rw [alignedScore_append L F k _ _ List.length_ofFn, mul_add, Finset.sum_add_distrib]
      have h₁ : (∑ u : Fin L → Fin b, ∑ v : Fin (k*L) → Fin b,
        cylinderProbability μ (List.ofFn u ++ List.ofFn v) * F (List.ofFn u)) =
          ∑ u : Fin L → Fin b, cylinderProbability μ (List.ofFn u) * F (List.ofFn u) := by
        simp only [← Finset.sum_mul, cylinderProbability_sum_suffix μ]
      have h₂ : (∑ u : Fin L → Fin b, ∑ v : Fin (k*L) → Fin b,
        cylinderProbability μ (List.ofFn u ++ List.ofFn v) * alignedScore L F k (List.ofFn v)) =
          k * ∑ u : Fin L → Fin b, cylinderProbability μ (List.ofFn u) * F (List.ofFn u) := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, cylinderProbability_sum_prefix μ hμ]
        exact ih
      rw [h₁,h₂,Nat.cast_succ]
      ring

/-- The tilted emission matrix for a single finite block. -/
def blockTiltMatrix {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (L : ℕ) (F : List (Fin b) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ w : Fin L → Fin b, Real.exp (F (List.ofFn w)) • emissionProduct M (List.ofFn w)

/-- The weighted matrix sum over all complete blocks is a power. -/
theorem alignedTilt_sum_pow {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (L : ℕ) (F : List (Fin b) → ℝ) (k : ℕ) :
    (∑ w : Fin (k*L) → Fin b,
      Real.exp (alignedScore L F k (List.ofFn w)) • emissionProduct M (List.ofFn w)) =
      blockTiltMatrix M L F ^ k := by
  classical
  induction k with
  | zero =>
      simp [alignedScore, emissionProduct, List.ofFn_zero]
  | succ k ih =>
      rw [show (k+1)*L = L+k*L by rw [Nat.add_mul]; simp [Nat.add_comm],
        wordSum_split (fun w => Real.exp (alignedScore L F (k+1) w) • emissionProduct M w) L (k*L),
        pow_succ']
      unfold blockTiltMatrix at ⊢
      rw [show (∑ w : Fin L → Fin b, Real.exp (F (List.ofFn w)) • emissionProduct M (List.ofFn w)) ^ k =
        (∑ w : Fin (k*L) → Fin b,
          Real.exp (alignedScore L F k (List.ofFn w)) • emissionProduct M (List.ofFn w)) from ih.symm]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [alignedScore_append L F k _ _ List.length_ofFn, Real.exp_add, emissionProduct_append,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Positive tilt factors bounded by R give the product bound R to the
number of complete blocks. -/
theorem alignedTilt_exp_le {b : ℕ} (L : ℕ) (F : List (Fin b) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hF : ∀ w, w.length = L → Real.exp (F w) ≤ R) :
    ∀ k (w : List (Fin b)), w.length = k*L → Real.exp (alignedScore L F k w) ≤ R^k := by
  intro k
  induction k with
  | zero => intro w _; simp [alignedScore]
  | succ k ih =>
      intro w hw
      have hL : L ≤ w.length := by rw [hw, Nat.add_mul]; simp
      have hTake : (w.take L).length = L := by simp [min_eq_left hL]
      have hDrop : (w.drop L).length = k*L := by
        rw [List.length_drop, hw, Nat.add_mul, one_mul, Nat.add_sub_cancel]
      rw [alignedScore, Real.exp_add, pow_succ']
      exact mul_le_mul (hF _ hTake) (ih _ hDrop) (Real.exp_pos _).le hR

end

end Agafonov.Algthermo.StorageGibbs
