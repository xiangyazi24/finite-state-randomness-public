import Agafonov.Algthermo.SelectionOrder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Binary parity perturbations of uniform group laws

A single scalar biases the full parity of a finite nonempty binary
group. The mass is nonnegative when the scalar has absolute value
at most one. Every proper coordinate marginal is the uniform law;
the expected full parity is exactly the scalar.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical

noncomputable section

/-- The balanced real sign of a binary letter. -/
def kernelLetterSign (a : Fin 2) : ℝ :=
  if a = 0 then 1 else -1

private theorem kernelLetterSign_sum :
    (∑ a : Fin 2, kernelLetterSign a) = 0 := by
  rw [Fin.sum_univ_two]
  norm_num [kernelLetterSign]

private theorem kernelLetterSign_abs (a : Fin 2) :
    |kernelLetterSign a| = 1 := by
  by_cases h : a = 0 <;> norm_num [kernelLetterSign, h]

/-- The full parity of a binary group, in sign notation. -/
def kernelGroupParity {r : ℕ} (w : Fin r → Fin 2) : ℝ :=
  ∏ i, kernelLetterSign (w i)

/-- Every full parity has absolute value one. -/
theorem kernelGroupParity_abs {r : ℕ} (w : Fin r → Fin 2) :
    |kernelGroupParity w| = 1 := by
  rw [kernelGroupParity, Finset.abs_prod]
  simp only [kernelLetterSign_abs, Finset.prod_const_one]

private theorem kernelGroupParity_sq {r : ℕ} (w : Fin r → Fin 2) :
    (kernelGroupParity w)^2 = 1 := by
  have H := sq_abs (kernelGroupParity w)
  rw [kernelGroupParity_abs] at H
  simpa only [one_pow] using H.symm

/-- The uniform sum of a nonempty group's parity is zero. -/
theorem kernelGroupParity_sum {r : ℕ} (hr : 0 < r) :
    (∑ w : Fin r → Fin 2, kernelGroupParity w) = 0 := by
  calc
    _ = ∏ _i : Fin r, ∑ a : Fin 2, kernelLetterSign a :=
      (Fintype.prod_sum (fun (_i : Fin r) (a : Fin 2) =>
        kernelLetterSign a)).symm
    _ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r)) kernelLetterSign_sum

/-- The probability mass of a binary group with a prescribed parity bias. -/
def biasedParityGroupMass {r : ℕ} (a : ℝ) (w : Fin r → Fin 2) : ℝ :=
  ((2 : ℝ)^r)⁻¹ * (1 + a * kernelGroupParity w)

/-- The perturbed mass is nonnegative throughout the admissible bias interval. -/
theorem biasedParityGroupMass_nonneg {r : ℕ} (a : ℝ) (ha : |a| ≤ 1)
    (w : Fin r → Fin 2) : 0 ≤ biasedParityGroupMass a w := by
  unfold biasedParityGroupMass
  apply mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
  have H : |a * kernelGroupParity w| ≤ 1 := by
    rw [abs_mul, kernelGroupParity_abs, mul_one]
    exact ha
  calc
    0 = 1 + (-1 : ℝ) := by norm_num
    _ ≤ _ := add_le_add le_rfl (abs_le.mp H).1

private theorem binaryGroup_card (r : ℕ) :
    (Fintype.card (Fin r → Fin 2) : ℝ) = (2 : ℝ)^r := by
  simp

/-- The total mass of a nonempty biased group is one. -/
theorem biasedParityGroupMass_sum {r : ℕ} (hr : 0 < r) (a : ℝ) :
    (∑ w : Fin r → Fin 2, biasedParityGroupMass a w) = 1 := by
  have hcard : (∑ _w : Fin r → Fin 2, (1 : ℝ)) = (2 : ℝ)^r := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, binaryGroup_card, mul_one]
  calc
    _ = ((2 : ℝ)^r)⁻¹ * ∑ w : Fin r → Fin 2, (1 + a * kernelGroupParity w) :=
      (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ)^r)⁻¹ * (2 : ℝ)^r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard,
        kernelGroupParity_sum hr, mul_zero, add_zero]
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))

/-- The expected parity is exactly the bias, not a squared or
alphabet-dependent multiple of it. -/
theorem biasedParityGroupMass_expectation {r : ℕ} (hr : 0 < r) (a : ℝ) :
    (∑ w : Fin r → Fin 2, biasedParityGroupMass a w * kernelGroupParity w) = a := by
  calc
    _ = ((2 : ℝ)^r)⁻¹ * ∑ w : Fin r → Fin 2, (kernelGroupParity w + a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      unfold biasedParityGroupMass
      calc
        _ = ((2 : ℝ)^r)⁻¹ *
            (kernelGroupParity w + a * (kernelGroupParity w)^2) := by ring
        _ = _ := by rw [kernelGroupParity_sq, mul_one]
    _ = ((2 : ℝ)^r)⁻¹ * ((2 : ℝ)^r * a) := by
      rw [Finset.sum_add_distrib, kernelGroupParity_sum hr, zero_add,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, binaryGroup_card]
    _ = a := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

private def kernelCoordinateMask {r : ℕ} (S : Finset (Fin r))
    (v : Fin r → Fin 2) (i : Fin r) (a : Fin 2) : ℝ :=
  if i ∈ S then (if a = v i then 1 else 0) else 1

private theorem kernelCylinder_eq_product {r : ℕ} (S : Finset (Fin r))
    (v w : Fin r → Fin 2) :
    (if ∀ i ∈ S, w i = v i then (1 : ℝ) else 0) =
      ∏ i, kernelCoordinateMask S v i (w i) := by
  classical
  by_cases H : ∀ i ∈ S, w i = v i
  · rw [if_pos H]
    symm
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ S
    · simp only [kernelCoordinateMask, if_pos hi, if_pos (H i hi)]
    · simp only [kernelCoordinateMask, if_neg hi]
  · rw [if_neg H]
    obtain ⟨i, hi⟩ := not_forall.mp H
    have hmem : i ∈ S := by
      by_cases h : i ∈ S
      · exact h
      · exact (hi (fun h' => (h h').elim)).elim
    have hne : w i ≠ v i := fun h => hi (fun _ => h)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [kernelCoordinateMask, if_pos hmem, if_neg hne]

private theorem kernelParity_cylinder_sum {r : ℕ} (S : Finset (Fin r))
    (j : Fin r) (hj : j ∉ S) (v : Fin r → Fin 2) :
    (∑ w : Fin r → Fin 2, kernelGroupParity w *
      (if ∀ i ∈ S, w i = v i then (1 : ℝ) else 0)) = 0 := by
  classical
  calc
    _ = ∑ w : Fin r → Fin 2, ∏ i,
          kernelLetterSign (w i) * kernelCoordinateMask S v i (w i) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [kernelCylinder_eq_product, kernelGroupParity, Finset.prod_mul_distrib]
    _ = ∏ i : Fin r, ∑ a : Fin 2,
          kernelLetterSign a * kernelCoordinateMask S v i a :=
      (Fintype.prod_sum (fun i a =>
        kernelLetterSign a * kernelCoordinateMask S v i a)).symm
    _ = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [kernelCoordinateMask, if_neg hj, mul_one, kernelLetterSign_sum]

/-- Every marginal omitting a coordinate equals the corresponding
uniform marginal. This includes the empty restriction. -/
theorem biasedParityGroupMass_properMarginal {r : ℕ}
    (a : ℝ) (S : Finset (Fin r)) (j : Fin r) (hj : j ∉ S)
    (v : Fin r → Fin 2) :
    (∑ w : Fin r → Fin 2, biasedParityGroupMass a w *
      (if ∀ i ∈ S, w i = v i then (1 : ℝ) else 0)) =
      ∑ w : Fin r → Fin 2, ((2 : ℝ)^r)⁻¹ *
        (if ∀ i ∈ S, w i = v i then (1 : ℝ) else 0) := by
  classical
  let I (w : Fin r → Fin 2) : ℝ :=
    if ∀ i ∈ S, w i = v i then 1 else 0
  have hz : (∑ w : Fin r → Fin 2, kernelGroupParity w * I w) = 0 :=
    kernelParity_cylinder_sum S j hj v
  change (∑ w : Fin r → Fin 2, biasedParityGroupMass a w * I w) =
    ∑ w : Fin r → Fin 2, ((2 : ℝ)^r)⁻¹ * I w
  calc
    _ = (∑ w : Fin r → Fin 2, ((2 : ℝ)^r)⁻¹ * I w) +
        ((2 : ℝ)^r)⁻¹ * a * (∑ w : Fin r → Fin 2, kernelGroupParity w * I w) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      unfold biasedParityGroupMass
      ring
    _ = _ := by rw [hz, mul_zero, add_zero]

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.kernelGroupParity_abs
#print axioms Agafonov.Algthermo.kernelGroupParity_sum
#print axioms Agafonov.Algthermo.biasedParityGroupMass_nonneg
#print axioms Agafonov.Algthermo.biasedParityGroupMass_sum
#print axioms Agafonov.Algthermo.biasedParityGroupMass_expectation
#print axioms Agafonov.Algthermo.biasedParityGroupMass_properMarginal
