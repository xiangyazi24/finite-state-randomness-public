module
public import Agafonov.Algthermo.Energy.ReturnLaw
public import Agafonov.Algthermo.Energy.WeightedTupleExpectation
@[expose] public section

/-!
# The return-word law in the planting evaluator

This is the product law of the return-code lemma.

The product weight in the tuple evaluator is the word mass used by
the frozen \`returnExpectation\` definition.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo
open scoped BigOperators

/-- The normalized return law with the letter length as its moment variable. -/
noncomputable def returnPlantingLaw {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (hL : Summable fun y : {y // FirstReturnWord v y} =>
      firstReturnWeight y * (y.val.length : ℝ)) :
    PlantingLaw {y // FirstReturnWord v y} (fun y => (y.val.length : ℝ)) where
  mass := firstReturnWeight
  nonneg := firstReturnWeight_nonneg
  total := firstReturnWeight_hasSum hb hv
  moment_summable := hL

/-- The product of the first-return masses charges every letter of the
concatenation exactly once. -/
theorem firstReturnWeight_prod_eq {b n : ℕ} {v : List (Fin b)}
    (Y : Fin n → {y // FirstReturnWord v y}) :
    (∏ i, firstReturnWeight (Y i)) =
      ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹ := by
  induction n with
  | zero =>
      simp only [Fin.prod_univ_zero, List.ofFn_zero, List.flatten_nil,
        List.length_nil, pow_zero, inv_one]
  | succ n ih =>
      rw [Fin.prod_univ_succ, ih (fun i => Y i.succ), List.ofFn_succ,
        List.flatten_cons, List.length_append, pow_add, mul_inv_rev, firstReturnWeight,
        mul_comm]

/-- On return words the recursive iid evaluator agrees with the frozen
expectation once the test observable has a linear length bound. -/
theorem returnExpectation_eq_plantingWeightedExpect {b : ℕ} (hb : 2 ≤ b)
    {v : List (Fin b)} (hv : v ≠ [])
    (hL : Summable fun y : {y // FirstReturnWord v y} =>
      firstReturnWeight y * (y.val.length : ℝ))
    (n : ℕ) (f : List (Fin b) → ℝ)
    (hF : PlantingLengthBound (fun y : {y // FirstReturnWord v y} => (y.val.length : ℝ))
      (fun ys => f (ys.map Subtype.val).flatten)) :
    returnExpectation v n f =
      plantingWeightedExpect (List.replicate n (returnPlantingLaw hb hv hL))
        (fun ys => f (ys.map Subtype.val).flatten) := by
  rw [← (plantingWeightedExpect_iid_hasSum (returnPlantingLaw hb hv hL) n
    (fun ys => f (ys.map Subtype.val).flatten) hF).2.tsum_eq]
  unfold returnExpectation
  apply tsum_congr
  intro Y
  rw [List.map_ofFn]
  change ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹ *
      f (List.ofFn fun i => (Y i).val).flatten =
    (∏ i, firstReturnWeight (Y i)) * f (List.ofFn fun i => (Y i).val).flatten
  rw [firstReturnWeight_prod_eq]


end Agafonov.Algthermo.Energy
