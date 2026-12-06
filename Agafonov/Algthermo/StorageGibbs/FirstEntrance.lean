module
public import Agafonov.Algthermo.StorageGibbs.EmissionMass
@[expose] public section

/-!
# First-entrance decomposition of word products

The finite first-entrance identity in *Gibbs-generic likelihood ratios*,
§3. A state mask separates paths that avoid the selected states from
paths classified by their first entrance time.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators

noncomputable section

/-- Diagonal projection selecting the designated hidden states. -/
def stateProjection {d : ℕ} (S : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

/-- The entrance at t is the complement-restricted prefix product,
followed by the state projection and the unrestricted suffix product. -/
def firstEntranceProduct {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (w : List (Fin b)) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  emissionProduct (fun a => (1 - D) * M a) (w.take t) * D * emissionProduct M (w.drop t)

private theorem emissionProduct_cons_eq {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (a : Fin b) (w : List (Fin b)) :
    emissionProduct M (a :: w) = M a * emissionProduct M w := rfl

/-- Every word product is the sum of the paths remaining outside the
chosen states and the paths entering at a specified time. The terminal
time is included, even when the word is empty. -/
theorem emissionProduct_firstEntrance {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (w : List (Fin b)) :
    emissionProduct M w =
      emissionProduct (fun a => (1-D) * M a) w * (1-D) +
        ∑ t ∈ Finset.range (w.length+1), firstEntranceProduct M D w t := by
  let T := fun a => (1-D) * M a
  induction w with
  | nil => simp [firstEntranceProduct, emissionProduct]
  | cons a w ih =>
      change emissionProduct M (a::w) =
        emissionProduct T (a::w) * (1-D) +
          ∑ t ∈ Finset.range (w.length+1+1), firstEntranceProduct M D (a::w) t
      rw [Finset.sum_range_succ']
      have h₀ : firstEntranceProduct M D (a::w) 0 = D * emissionProduct M (a::w) := by
        simp [firstEntranceProduct, emissionProduct]
      have ht (t : ℕ) : firstEntranceProduct M D (a::w) (t+1) =
          T a * firstEntranceProduct M D w t := by
        simp only [firstEntranceProduct, List.take_succ_cons, List.drop_succ_cons,
          emissionProduct_cons_eq, mul_assoc, T]
      rw [h₀]
      simp_rw [ht]
      rw [← Finset.mul_sum, emissionProduct_cons_eq T, mul_assoc]
      change emissionProduct M w =
        emissionProduct T w * (1-D) +
          ∑ t ∈ Finset.range (w.length+1), firstEntranceProduct M D w t at ih
      calc
        emissionProduct M (a::w) = (T a + D * M a) * emissionProduct M w := by
          rw [emissionProduct_cons_eq, show T a = (1-D) * M a from rfl,
            ← add_mul, sub_add_cancel, one_mul]
        _ = T a * emissionProduct M w + D * emissionProduct M (a::w) := by
          rw [add_mul, emissionProduct_cons_eq, mul_assoc (D : Matrix _ _ _) (M a)]
        _ = _ := by
          conv_lhs => rw [ih]
          rw [mul_add]
          abel

end

end Agafonov.Algthermo.StorageGibbs
