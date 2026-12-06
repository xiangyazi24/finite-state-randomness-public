module
public import Agafonov.Algthermo.Heads.BlindDrift
public import Agafonov.Algthermo.Heads.BlindProjection
@[expose] public section

/-!
# The erased blind feedback path and its relative increment

The permission estimate in the restricted blind separator (§2.3)
uses the recent leader-and-movement records and the toggle phase.
The erased finite walk records exactly the relative motion of the
physical trailer and toggle under the same leader letters.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

private theorem priorRecords_suffix (k : ℕ) (rs : List FeedbackRecord) :
    priorRecords k (rs.drop (rs.length-k)) = priorRecords k rs := by
  funext i
  by_cases h : k ≤ rs.length
  · unfold priorRecords
    simp only [List.length_drop,show rs.length-(rs.length-k) = k by omega,
      ite_eq_left (Nat.le_add_right k i.val),ite_eq_left (h.trans (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    rw [List.getElem?_drop]
    congr 1
    omega
  · rw [show rs.length-k = 0 by omega,List.drop_zero]

/-- The blind transition on a newest-first list of erased records. -/
def blindDriftTable {k : ℕ} (F : FeedbackTable k) (r : List (Fin 2 × Bool)) (b : Fin 2) : Bool :=
  F (priorRecords k (r.reverse.map (fun x => (⟨0,x.1,x.2⟩ : FeedbackRecord)))) 0 b

/-- Erase the physical trailer bits and keep the latest `k` records
along with the toggle phase. -/
def blindDriftStateOf {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2) (n : ℕ) : BlindDriftState :=
  ((((feedbackRun F x n).2.map (fun r => (r.leader,r.move))).reverse).take k,(toggleRun x n).1)

/-- The erased table produces the same move as the physical table. -/
theorem blindDriftTable_actual {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (n : ℕ) :
    blindDriftTable F (blindDriftStateOf F x n).1 (x n) =
      F (priorRecords k (feedbackRun F x n).2) (x (feedbackRun F x n).1) (x n) := by
  let rs := (feedbackRun F x n).2
  have hrev (l : List (Fin 2 × Bool)) : (l.reverse.take k).reverse = l.drop (l.length-k) := by
    rw [List.take_reverse,List.reverse_reverse]
  unfold blindDriftTable blindDriftStateOf
  dsimp only
  rw [hrev,List.length_map,← List.map_drop,List.map_map]
  change F (priorRecords k ((rs.drop (rs.length-k)).map zeroTrailer)) 0 (x n) = _
  apply hF
  intro i
  have he (w : List FeedbackRecord) : (priorRecords k (w.map zeroTrailer) i).map
      (fun r => (r.leader,r.move)) = (priorRecords k w i).map (fun r => (r.leader,r.move)) := by
    unfold priorRecords
    simp only [List.length_map]
    split
    · rw [List.getElem?_map,Option.map_map]
      rfl
    · rfl
  rw [he,priorRecords_suffix]

/-- The physical erased state evolves by the finite walk under the
current leader letter. -/
theorem blindDriftStateOf_succ {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (n : ℕ) :
    blindDriftStateOf F x (n+1) = blindDriftStep k (blindDriftTable F) (blindDriftStateOf F x n) (x n) := by
  rw [blindDriftStep,blindDriftTable_actual F hF x n]
  unfold blindDriftStateOf
  rw [feedbackRun,toggleRun]
  simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append]
  change (_,_) = (_,_)
  apply Prod.ext
  · cases k with
    | zero => rfl
    | succ k => simp only [List.take_succ_cons,List.take_take,min_eq_left (Nat.le_succ k)]
  · by_cases h : x n = 1 <;> simp [h]

/-- The additive weight of one erased step is exactly the change
in the physical trailer lag relative to the toggle. -/
theorem blindDriftIncrement_actual {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (n : ℕ) :
    ((feedbackRun F x (n+1)).1 : ℝ)-(toggleRun x (n+1)).2-
      (((feedbackRun F x n).1 : ℝ)-(toggleRun x n).2) =
      blindDriftIncrement (blindDriftTable F) (blindDriftStateOf F x n) (x n) := by
  rw [blindDriftIncrement,blindDriftTable_actual F hF x n,feedbackRun,toggleRun]
  by_cases h : x n = 1 <;> simp only [h,ite_true,ite_false,Nat.cast_add,blindDriftStateOf] <;> ring

end Agafonov.Algthermo.Heads
