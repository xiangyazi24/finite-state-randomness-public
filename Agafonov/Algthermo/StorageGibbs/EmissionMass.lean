module
public import Agafonov.Algthermo.GibbsLikelihood
@[expose] public section

/-!
# Substochastic word masses

Word-product estimates for the suppression lemma in *Gibbs-generic
likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

/-- The product for a concatenated word factors at its cut. -/
theorem emissionProduct_append (u v : List (Fin b)) :
    emissionProduct M (u ++ v) = emissionProduct M u * emissionProduct M v := by
  unfold emissionProduct
  rw [List.map_append, List.prod_append]

/-- Products of nonnegative emissions have nonnegative entries. -/
theorem emissionProduct_nonnegative (hM : ∀ a i j, 0 ≤ M a i j) (w : List (Fin b)) (i j : Fin d) :
    0 ≤ emissionProduct M w i j := by
  induction w generalizing i with
  | nil =>
      by_cases h : i = j <;> simp [emissionProduct, h]
  | cons a w ih =>
      change 0 ≤ (M a * emissionProduct M w) i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun q _ => mul_nonneg (hM a i q) (ih q)

/-- The total weight of paths over a word, with unit weight at each starting state. -/
abbrev totalEmission (w : List (Fin b)) : ℝ := emissionMass M (fun _ => 1) w

/-- The total word weight is nonnegative. -/
theorem totalEmission_nonneg (hM : ∀ a i j, 0 ≤ M a i j) (w : List (Fin b)) :
    0 ≤ totalEmission M w := by
  simp only [totalEmission, emissionMass, one_mul]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => emissionProduct_nonnegative M hM w i j

/-- Summing over a shared intermediate state gives at most the product of
the separately summed path weights. -/
theorem totalEmission_append_le (hM : ∀ a i j, 0 ≤ M a i j) (u v : List (Fin b)) :
    totalEmission M (u ++ v) ≤ totalEmission M u * totalEmission M v := by
  simp only [totalEmission, emissionMass, one_mul, emissionProduct_append, Matrix.mul_apply]
  have row_le (i : Fin d) :
      (∑ j, emissionProduct M v i j) ≤ ∑ q, ∑ j, emissionProduct M v q j :=
    Finset.single_le_sum
      (fun q _ => Finset.sum_nonneg fun j _ => emissionProduct_nonnegative M hM v q j)
      (Finset.mem_univ i)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (row_le q) (emissionProduct_nonnegative M hM u i q)

/-- A fixed starting state contributes at most one unit of path weight to
the family of all words of a given length. -/
theorem emission_rows_sum_le_one (hM : ∀ a i j, 0 ≤ M a i j)
    (hrow : ∀ i, (∑ a, ∑ j, M a i j) ≤ 1) (n : ℕ) (i : Fin d) :
    (∑ w : Fin n → Fin b, ∑ j, emissionProduct M (List.ofFn w) i j) ≤ 1 := by
  classical
  induction n generalizing i with
  | zero => simp [emissionProduct, List.ofFn_zero, Matrix.one_apply]
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin b)
      calc
        _ = ∑ z : Fin b × (Fin n → Fin b), ∑ j,
            emissionProduct M (List.ofFn (e z)) i j :=
          (Fintype.sum_equiv e
            (fun z => ∑ j, emissionProduct M (List.ofFn (e z)) i j)
            (fun z => ∑ j, emissionProduct M (List.ofFn z) i j)
            (fun _ => rfl)).symm
        _ = ∑ a : Fin b, ∑ q : Fin d, M a i q *
              (∑ w : Fin n → Fin b, ∑ j, emissionProduct M (List.ofFn w) q j) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero,
            Fin.cons_succ, emissionProduct, List.map_cons, List.prod_cons, Matrix.mul_apply]
          simp_rw [Finset.mul_sum]
          calc
            _ = ∑ w : Fin n → Fin b, ∑ q : Fin d, ∑ j : Fin d,
                M a i q * ((List.ofFn w).map M).prod q j := by
              apply Finset.sum_congr rfl
              intro w _
              rw [Finset.sum_comm]
            _ = _ := Finset.sum_comm
        _ ≤ ∑ a : Fin b, ∑ q : Fin d, M a i q := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ => ?_
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (ih q) (hM a i q)
        _ ≤ 1 := hrow i

/-- The summed weight at each length is bounded by the number of hidden states. -/
theorem totalEmission_sum_le (hM : ∀ a i j, 0 ≤ M a i j)
    (hrow : ∀ i, (∑ a, ∑ j, M a i j) ≤ 1) (n : ℕ) :
    (∑ w : Fin n → Fin b, totalEmission M (List.ofFn w)) ≤ (d : ℝ) := by
  simp only [totalEmission, emissionMass, one_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => emission_rows_sum_le_one M hM hrow n i
    _ = _ := by simp

end

end Agafonov.Algthermo.StorageGibbs
