module
public import Agafonov.Algthermo.BlindFeedback
@[expose] public section

/-!
# Projection of a source-blind feedback trace

The permission argument of the blind separator (§2.3) uses only
leader letters and movement decisions. Replacing all recorded
trailer letters with zero and giving no trailer letter to the rule
leaves the trailer positions and erased movement trace identical.
The full record trace remains the input to the visibility tests.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- Erase the trailer bit in one feedback record. -/
def zeroTrailer (r : FeedbackRecord) : FeedbackRecord :=
  ⟨0,r.leader,r.move⟩

/-- Replay the blind rule using only leader letters and the past erased
records. The stored zeroes are placeholders for the erased letters. -/
def blindLeaderRun {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2) :
    ℕ → ℕ × List FeedbackRecord
  | 0 => (0,[])
  | n+1 =>
    let s := blindLeaderRun F x n
    let move := F (priorRecords k s.2) 0 (x n)
    (s.1+move.toNat,s.2++[⟨0,x n,move⟩])

private theorem erased_priors_equal (k : ℕ) (w : List FeedbackRecord) (i : Fin k) :
    (priorRecords k (w.map zeroTrailer) i).map (fun r => (r.leader,r.move)) =
      (priorRecords k w i).map (fun r => (r.leader,r.move)) := by
  unfold priorRecords
  simp only [List.length_map]
  split
  · rw [List.getElem?_map, Option.map_map]
    rfl
  · rfl

/-- At every finite prefix the physical blind run has the same position
and erased records as its leader-only replay. -/
theorem feedbackRun_blind_projection {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x : ℕ → Fin 2) (n : ℕ) :
    ((feedbackRun F x n).1,(feedbackRun F x n).2.map zeroTrailer) = blindLeaderRun F x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := feedbackRun F x n
    let move := F (priorRecords k s.2) (x s.1) (x n)
    change (s.1,s.2.map zeroTrailer) = blindLeaderRun F x n at ih
    have hmove : F (priorRecords k (s.2.map zeroTrailer)) 0 (x n) = move :=
      hF _ _ _ _ _ (erased_priors_equal k s.2)
    rw [blindLeaderRun, ← ih, hmove, feedbackRun]
    simp only [List.map_append, List.map_cons, List.map_nil, zeroTrailer]
    rfl

end Agafonov.Algthermo.Heads
