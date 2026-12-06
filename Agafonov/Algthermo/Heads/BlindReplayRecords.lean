module
public import Agafonov.Algthermo.Heads.BlindBehavioralReplay
@[expose] public section

/-!
# Rebuilding preleader record windows from a behavioral replay

The short-block visibility proof for the restricted blind
separator (§2.4) replays the leader prefix and then reads the
full test records. Its trailer lookups must agree only at the
queried positions. At permitted writes these positions avoid
the whole short source block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- A preleader test window built from a guessed behavioral
entrance, the replayed target and the available trailer cells. -/
def blindReplayRecords {k : ℕ} (F : FeedbackTable k) (e : ℕ × BlindDriftState)
    (target trail : ℕ → Fin 2) (l t : ℕ) : FeedbackWindow l :=
  fun i =>
    let j := t+i.val-l
    let s := (prefixList target j).foldl (blindBehavioralStep k (blindDriftTable F)) e
    some ⟨trail s.1,target j,blindDriftTable F s.2.1 (target j)⟩

/-- Agreement at the looked-up cells suffices to reproduce a
physical preleader test window once its whole history lies
after the prescribed entrance. -/
theorem blindReplayRecords_matches {k : ℕ} (F : FeedbackTable k) (hF : SourceBlind F)
    (x trail : ℕ → Fin 2) (N l t : ℕ) (hl : l ≤ t)
    (htrail : ∀ i : Fin l, let p := (feedbackRun F x (N+t+i.val-l)).1
      trail p = x p) :
    blindReplayRecords F ((feedbackRun F x N).1,blindDriftStateOf F x N)
      (fun j => x (N+j)) trail l t = priorRecords l (feedbackRun F x (N+t)).2 := by
  funext i
  let j := t+i.val-l
  have htime : N+j = N+t+i.val-l := by dsimp [j]; omega
  have H := blindBehavioralWord_matches F hF x N j
  have H' := priorRecords_at F x l (N+t) (hl.trans (Nat.le_add_left _ _)) i
  dsimp only at H'
  rw [H']
  unfold blindReplayRecords
  change some (⟨trail (((prefixList (fun j => x (N+j)) j).foldl (blindBehavioralStep k (blindDriftTable F))
    ((feedbackRun F x N).1,blindDriftStateOf F x N)).1),x (N+j),_⟩ : FeedbackRecord) = _
  rw [H,blindDriftTable_actual F hF,htime,htrail i]

/-- On a permitted guarded write, an outside-source tape gives
the exact full test records for every watched head. -/
theorem blindReplayRecords_matches_shortBlock {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (hF : ∀ h, SourceBlind (F h)) (x trail : ℕ → Fin 2) (N R i a b l : ℕ) (h : Fin m)
    (hl : l < R) (hlt : l ≤ 16*i+7) (hc : a ≤ blindSlotSource x N i ∧ blindSlotSource x N i ≤ b)
    (hb : b-a ≤ R) (hpermit : blindRadiusPermit k F x N R i)
    (htrail : ∀ p, p < a ∨ b < p → trail p = x p) :
    blindReplayRecords (F h) ((feedbackRun (F h) x N).1,blindDriftStateOf (F h) x N)
      (fun j => x (N+j)) trail l (16*i+7) = priorRecords l (feedbackRun (F h) x (N+16*i+7)).2 := by
  rw [Nat.add_assoc]
  apply blindReplayRecords_matches (F h) (hF h) x trail N l (16*i+7) hlt
  intro j
  have H := blindRadiusPermit_outside_records k F x N R i a b l h hl
    (hlt.trans (by omega)) hc hb hpermit j
  have he : N+(16*i+7)+j.val-l = N+16*i+7+j.val-l := by omega
  rw [he]
  exact htrail _ H

end Agafonov.Algthermo.Heads
