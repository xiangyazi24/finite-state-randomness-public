import Agafonov.MultiheadHierarchyCommon

/-!
# The hierarchy stream is the repaired transform

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 5.1.
With every prime rate selected, the subset-copy map of `MultiheadSequenceMap` is the repaired
transform of `MultiheadRepairedMachine`, and the binary hierarchy stream of a Boolean source `R` is the
repaired transform of the encoded source, read in `Fin 2`. This lets the strong growth theorem
for the repaired machine give the upper bound for the hierarchy stream.
-/

namespace Agafonov

open MultiheadSequenceMap

/-- Selecting every rate, the subset-copy map is the repaired transform. -/
theorem transformSubset_univ {h : ℕ} (A : MultiheadRepairedMachine.Schedule h)
    (S : ℕ → ZMod 2) (n : ℕ) :
    transformSubset A Finset.univ S n = A.transform S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [transformSubset, MultiheadRepairedMachine.Schedule.transform]
    by_cases hn : n = 0
    · simp [hn]
    · by_cases hm : n % A.period = 0
      · simp only [hn, hm, dif_neg, dif_pos, not_false_eq_true]
        rw [← Finset.sum_coe_sort Finset.univ
          (fun i : Fin h => A.transform S (n / A.period * A.rate i))]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact ih _ (A.copy_lt (Nat.pos_of_ne_zero hn) hm _)
      · simp only [hn, hm, dif_neg, not_false_eq_true]
        rfl

/-- The binary hierarchy stream of a Boolean source is the repaired transform of the encoded
source, read in `Fin 2`. -/
theorem hierarchyStream_eq_repaired (h : ℕ) (R : ℕ → Bool) :
    hierarchyStream h R =
      zmodFinTwo ∘ (MultiheadRepairedMachine.primeSchedule h).transform
        (bitEncode ∘ R) := by
  funext n
  simp only [hierarchyStream, Function.comp, F, zmodFinTwo, boolZmodTwo, Equiv.trans_apply,
    Equiv.coe_fn_symm_mk]
  have : (fun t => bitEncode (R t)) = bitEncode ∘ R := rfl
  rw [this]
  exact congrArg boolFinTwo
    (by rw [hierarchyPrimeSchedule]; simp only [transformSubset_univ])

end Agafonov

#print axioms Agafonov.transformSubset_univ
#print axioms Agafonov.hierarchyStream_eq_repaired
