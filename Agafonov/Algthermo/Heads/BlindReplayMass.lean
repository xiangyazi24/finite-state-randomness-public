module
public import Agafonov.Algthermo.SelectorExitBounds
public import Agafonov.Algthermo.NullKernelGroupLaw
@[expose] public section

/-!
# Fair target-word mass under blind replay

The permission-density calculation for the restricted blind separator
(§2.3) averages the likelihood of a fixed target word over the
independent source-center signs. The coefficient of each sign
depends only on the previous source signs in the fixed replay.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators

noncomputable section

private theorem causalWordMultiplier_product
    (f : List (Fin 2) → Fin 2 → ℝ) (u : List (Fin 2)) {n : ℕ}
    (w : Fin n → Fin 2) :
    causalWordMultiplier f u (List.ofFn w) =
      ∏ j : Fin n, f (u++(List.ofFn w).take j.val) (w j) := by
  induction n generalizing u with
  | zero => simp [causalWordMultiplier]
  | succ n ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, causalWordMultiplier]
    rw [ih]
    simp only [Fin.val_zero,List.take_zero,List.append_nil,Fin.val_succ,List.take_succ_cons]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [List.append_assoc]
    rfl

/-- Predictable coefficients in the triangular likelihood have unit
average over independent fair source signs. A normalized fair
target-word factor therefore retains its fair mass after replay. -/
theorem blindReplay_mass_of_predictable_coefficients (n : ℕ)
    (targetMass : ℝ) (coeff : List (Fin 2) → ℝ) :
    (∑ y : Fin n → Fin 2, (targetMass/(2 : ℝ)^n) *
      (∏ j : Fin n, (1+coeff ((List.ofFn y).take j.val)*kernelLetterSign (y j)))) =
        targetMass := by
  let f (u : List (Fin 2)) (b : Fin 2) := 1+coeff u*kernelLetterSign b
  have hf (u : List (Fin 2)) : ∑ a : Fin 2, f u a = 2 := by
    rw [Fin.sum_univ_two]
    norm_num [f,kernelLetterSign]
    ring
  have he (y : Fin n → Fin 2) :
      (∏ j : Fin n, (1+coeff ((List.ofFn y).take j.val)*kernelLetterSign (y j))) =
        causalWordMultiplier f [] (List.ofFn y) := by
    simpa only [List.nil_append, f] using (causalWordMultiplier_product f [] y).symm
  simp_rw [he]
  rw [← Finset.mul_sum,causalWordMultiplier_sum f hf]
  exact div_mul_cancel₀ _ (by positivity)

end
end Agafonov.Algthermo.Heads
