module
public import Agafonov.Algthermo.Energy.ReturnPlantingLaw
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-!
# Ungrouping tuples of first-return words

The planting and deficit-family arguments in §4 of *Partition functions
of finite-state energies and loss of normality* group return words into
fixed-size macro-blocks. Ungrouping preserves their order, their
concatenated word, and the product of their uniform cylinder masses.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo
open scoped BigOperators

/-- Join an array of ordered blocks into one tuple, reading block index
first and the index within that block second. -/
def returnTupleUngrouping {Ω : Type*} (n p : ℕ) :
    (Fin n → Fin p → Ω) ≃ (Fin (n * p) → Ω) where
  toFun y i := y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun y i j := y (finProdFinEquiv (i, j))
  left_inv y := by
    funext i j
    change y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = y i j
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    funext i
    change y (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)) = y i
    exact congrArg y (finProdFinEquiv.apply_symm_apply i)

@[simp]
theorem returnTupleUngrouping_apply_pair {Ω : Type*} {n p : ℕ}
    (Y : Fin n → Fin p → Ω) (i : Fin n) (j : Fin p) :
    returnTupleUngrouping n p Y (finProdFinEquiv (i, j)) = Y i j :=
  congrFun (congrFun ((returnTupleUngrouping n p).symm_apply_apply Y) i) j

/-- Reading the ungrouped tuple produces exactly the concatenated block
lists in their original order. -/
theorem returnTupleUngrouping_ofFn {Ω : Type*} {n p : ℕ} (Y : Fin n → Fin p → Ω) :
    List.ofFn (returnTupleUngrouping n p Y) = (List.ofFn fun i => List.ofFn (Y i)).flatten := by
  rw [List.ofFn_mul (returnTupleUngrouping n p Y)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h (hi : i.val * p + j.val < n * p) :
      returnTupleUngrouping n p Y ⟨i.val * p + j.val, hi⟩ = Y i j := by
    have he : (⟨i.val * p + j.val, hi⟩ : Fin (n * p)) = finProdFinEquiv (i, j) := by
      apply Fin.ext
      change i.val * p + j.val = j.val + p * i.val
      ring
    rw [he, returnTupleUngrouping_apply_pair]
  exact h _

/-- Products of coordinate weights are unchanged by ungrouping. -/
theorem returnTupleUngrouping_prod {Ω R : Type*} [CommMonoid R] {n p : ℕ}
    (q : Ω → R) (Y : Fin n → Fin p → Ω) :
    (∏ i, ∏ j, q (Y i j)) = ∏ k, q (returnTupleUngrouping n p Y k) := by
  calc
    _ = ∏ a : Fin n × Fin p, q (Y a.1 a.2) := by rw [Fintype.prod_prod_type]
    _ = ∏ a : Fin n × Fin p,
        q (returnTupleUngrouping n p Y (finProdFinEquiv a)) := by
      apply Finset.prod_congr rfl
      rintro ⟨i, j⟩ _
      rw [returnTupleUngrouping_apply_pair]
    _ = _ := (finProdFinEquiv : Fin n × Fin p ≃ Fin (n * p)).prod_comp
      (fun k => q (returnTupleUngrouping n p Y k))

private theorem returnTupleUngrouping_flatten_assoc {Ω : Type*}
    (W : List (List (List Ω))) : W.flatten.flatten = (W.map List.flatten).flatten := by
  induction W with
  | nil => rfl
  | cons w W ih =>
      simp only [List.flatten_cons, List.flatten_append, List.map_cons, ih]

/-- The underlying letter word is unchanged by ungrouping first-return
tuples. -/
theorem returnTupleUngrouping_word {b n p : ℕ} {v : List (Fin b)}
    (Y : Fin n → Fin p → {y : List (Fin b) // FirstReturnWord v y}) :
    (List.ofFn fun k => (returnTupleUngrouping n p Y k).val).flatten =
      (List.ofFn fun i => (List.ofFn fun j => (Y i j).val).flatten).flatten := by
  have h : List.ofFn (fun k => (returnTupleUngrouping n p Y k).val) =
      (List.ofFn fun i => List.ofFn fun j => (Y i j).val).flatten :=
    returnTupleUngrouping_ofFn (fun i j => (Y i j).val)
  rw [h, returnTupleUngrouping_flatten_assoc, List.map_ofFn]
  rfl

/-- Nested first-return weights give the exact uniform cylinder mass of
the concatenated letter word. -/
theorem returnTupleUngrouping_weight {b n p : ℕ} {v : List (Fin b)}
    (Y : Fin n → Fin p → {y : List (Fin b) // FirstReturnWord v y}) :
    (∏ i, ∏ j, firstReturnWeight (Y i j)) =
      ((b : ℝ) ^ ((List.ofFn fun i => (List.ofFn fun j => (Y i j).val).flatten).flatten.length))⁻¹ := by
  rw [returnTupleUngrouping_prod firstReturnWeight Y,
    firstReturnWeight_prod_eq, returnTupleUngrouping_word]

/-- Mapping a finite family along ungrouping preserves its total original
cylinder mass. The map keeps each tuple distinct. -/
theorem returnTupleUngrouping_sum_weight {b n p : ℕ} {v : List (Fin b)}
    (T : Finset (Fin n → Fin p → {y : List (Fin b) // FirstReturnWord v y})) :
    (∑ Z ∈ T.map (returnTupleUngrouping n p).toEmbedding,
      ((b : ℝ) ^ (List.ofFn fun j => (Z j).val).flatten.length)⁻¹) =
      ∑ Y ∈ T, ∏ i, ∏ j, firstReturnWeight (Y i j) := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro Y _
  change ((b : ℝ) ^ (List.ofFn fun j => (returnTupleUngrouping n p Y j).val).flatten.length)⁻¹ =
    ∏ i, ∏ j, firstReturnWeight (Y i j)
  rw [returnTupleUngrouping_word]
  exact (returnTupleUngrouping_weight Y).symm


end Agafonov.Algthermo.Energy
