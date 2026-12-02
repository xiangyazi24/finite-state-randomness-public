import Agafonov.MultiheadHierarchyUpper
import Agafonov.MultiheadInstabilityStatement

/-!
# Restricted phase/parity machines

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 6.1
and Lemma B.6. Restricting the prime schedule to either set of directions
keeps its period and uses one fewer trailing head. Reindexing the parity
sum identifies the restricted machine's stream with the selected stream.
-/

namespace Agafonov

open MultiheadSequenceMap MultiheadRepairedMachine
open scoped BigOperators

private def restrictSchedule {h k : ℕ} (A : Schedule h) (e : Fin k ↪ Fin h) : Schedule k where
  period := A.period
  period_pos := A.period_pos
  rate i := A.rate (e i)
  rate_pos i := A.rate_pos (e i)
  rate_lt i := A.rate_lt (e i)

private theorem transformSubset_map {h k : ℕ} (A : Schedule h) (e : Fin k ↪ Fin h)
    (S : ℕ → ZMod 2) (n : ℕ) :
    transformSubset A (Finset.univ.map e) S n = (restrictSchedule A e).transform S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [transformSubset, Schedule.transform]
    by_cases hn : n = 0
    · simp [hn]
    · by_cases hm : n % A.period = 0
      · simp only [restrictSchedule, hn, hm, dif_neg, dif_pos, not_false_eq_true]
        calc
          (∑ j : Finset.univ.map e,
            transformSubset A (Finset.univ.map e) S (n / A.period * A.rate j.val)) =
              ∑ j ∈ Finset.univ.map e,
                transformSubset A (Finset.univ.map e) S (n / A.period * A.rate j) :=
            Finset.sum_coe_sort (Finset.univ.map e)
              (fun j : Fin h => transformSubset A (Finset.univ.map e) S
                (n / A.period * A.rate j))
          _ = ∑ i : Fin k, transformSubset A (Finset.univ.map e) S
              (n / A.period * A.rate (e i)) := by rw [Finset.sum_map]
          _ = _ := Finset.sum_congr rfl fun i _ =>
            ih _ (A.copy_lt (Nat.pos_of_ne_zero hn) hm (e i))
      · simp only [restrictSchedule, hn, hm, dif_neg, not_false_eq_true]
        rfl

private def directionEmbedding {h : ℕ} (lane : Bool) : Fin (h - 1) ↪ Fin h where
  toFun i := ⟨i.val + lane.toNat, by
    have hi := i.isLt
    cases lane <;> simp <;> omega⟩
  inj' i j hij := by
    apply Fin.ext
    have he := congrArg Fin.val hij
    change i.val + lane.toNat = j.val + lane.toNat at he
    exact Nat.add_right_cancel he

private theorem map_directionEmbedding (h : ℕ) (lane : Bool) :
    Finset.univ.map (directionEmbedding (h := h) lane) = instabilitySelection h lane := by
  ext i
  rw [instabilitySelection, Finset.mem_filter, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  cases lane
  · change (∃ j : Fin (h - 1), directionEmbedding false j = i) ↔ i.val + 1 < h
    constructor
    · rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      change j.val + 0 = i.val at he
      have hjlt := j.isLt
      omega
    · intro hi
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      apply Fin.ext
      exact Nat.add_zero _
  · change (∃ j : Fin (h - 1), directionEmbedding true j = i) ↔ 0 < i.val
    constructor
    · rintro ⟨j, hj⟩
      have he := congrArg Fin.val hj
      change j.val + 1 = i.val at he
      omega
    · intro hi
      have hilt := i.isLt
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega

private theorem instabilityStream_eq_transform (h : ℕ) (lane : Bool) (R : ℕ → Bool) :
    instabilityStream h lane R =
      zmodFinTwo ∘ (restrictSchedule (primeSchedule h) (directionEmbedding lane)).transform
        (bitEncode ∘ R) := by
  funext n
  change boolFinTwo (bitDecode
      (transformSubset (primeSchedule h) (instabilitySelection h lane) (bitEncode ∘ R) n)) =
    boolFinTwo (bitDecode
      ((restrictSchedule (primeSchedule h) (directionEmbedding lane)).transform (bitEncode ∘ R) n))
  apply congrArg (fun z : ZMod 2 => boolFinTwo (bitDecode z))
  rw [← map_directionEmbedding h lane]
  exact transformSubset_map _ _ _ _

/-- Each variant has an h-head phase/parity gambler giving the singleton
strong predimension bound of Lemma B.6. -/
theorem instabilityStream_upper (h : ℕ) (hh : 1 ≤ h) (lane : Bool) (R : ℕ → Bool) :
    Multihead.DimH h {instabilityStream h lane R} ≤ 1 - 1 / (prime h : ℝ) := by
  let A := restrictSchedule (primeSchedule h) (directionEmbedding lane)
  have hupper := repairedStream_upper A (bitEncode ∘ R)
  rw [Nat.sub_add_cancel hh] at hupper
  rw [instabilityStream_eq_transform]
  exact hupper

end Agafonov

#print axioms Agafonov.instabilityStream_upper
