module
public import Agafonov.Algthermo.StorageGibbs.QueuePass
@[expose] public section

/-!
# Queue replay invariants

Each complete rotation of the queue in Theorem 7.6 of the
half-barrier paper spends one cell, and the last rotation doubles the
next capture clock.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

private def queueBody (spent : Bool) (v : Word) : List QueueCell :=
  v.map fun a => (a, .body, spent)

/-- The two positional tags at the end of a queue clock are distinct. -/
def queueClock (n : ℕ) : List QueueCell :=
  List.replicate n (queueClockCell .body) ++ [queueClockCell .penultimate, queueClockCell .last]

private theorem queuePassRun_append {q r s : QueueMode} {l l' u u' : List QueueCell}
    {v v' : Word} {k k' : ℕ}
    (h : QueuePassRun q l v r u k) (h' : QueuePassRun r l' v' s u' k') :
    QueuePassRun q (l ++ l') (v ++ v') s (u ++ u') (k+k') := by
  induction h with
  | empty => simpa using h'
  | read hstep hw _ ih =>
      rw [List.cons_append, List.cons_append, List.append_assoc, add_assoc]
      exact .read hstep hw (ih h')

private theorem queueSingle (q : QueueMode) (a : QueueCell) (b : Bit) {k : ℕ}
    (hw : ((queueWager q a).weight b : ℝ) = (1/2 : ℝ)^k) :
    QueuePassRun q [a] [b] (queuePassStep q a b).1 (queuePassStep q a b).2 k := by
  simpa only [List.append_nil, Nat.add_zero] using
    QueuePassRun.read (r := (queuePassStep q a b).1) (v := (queuePassStep q a b).2)
      Prod.mk.eta.symm hw (.empty _)

private theorem queueFair (a : QueueCell) (b : Bit) :
    ((queueWager .capture a).weight b : ℝ) = (1/2 : ℝ)^1 := by
  norm_num [queueWager, storageFairWager]

private theorem queueCertain (q : QueueMode) (hq : q ≠ .capture) (a : QueueCell) :
    ((queueWager q a).weight a.1 : ℝ) = (1/2 : ℝ)^0 := by
  simp [queueWager, hq, certainWager]

private theorem queueCaptureBody (v : Word) :
    QueuePassRun .capture (List.replicate v.length (queueClockCell .body)) v
      .capture (queueBody false v) v.length := by
  induction v with
  | nil => exact .empty _
  | cons b v ih =>
      simpa [queueBody, queuePassStep, queueClockCell, List.replicate_succ, Nat.one_add] using
        queuePassRun_append (queueSingle .capture (queueClockCell .body) b (queueFair _ _)) ih

private theorem queueCapture (v : Word) (a b : Bit) :
    QueuePassRun .capture (queueClock v.length) (v ++ [a,b]) .seek
      (queueBody false v ++ [(a,.penultimate,false), (b,.last,false)]) (v.length+2) := by
  have hp := queueSingle .capture (queueClockCell .penultimate) a (queueFair _ _)
  have hl := queueSingle .capture (queueClockCell .last) b (queueFair _ _)
  simp [queuePassStep, queueClockCell] at hp hl
  simpa [queueClock, queueClockCell, Nat.add_assoc] using queuePassRun_append
    (queueCaptureBody v) (queuePassRun_append hp hl)

private theorem queueSeekBody (v : Word) :
    QueuePassRun .seek (queueBody true v) v .seek (queueBody true v) 0 := by
  induction v with
  | nil => exact .empty _
  | cons b v ih =>
      simpa [queueBody, queuePassStep] using queuePassRun_append
        (queueSingle .seek (b,.body,true) b (queueCertain .seek (by decide) _)) ih

private theorem queueRotateBody (v : Word) :
    QueuePassRun .rotate (queueBody false v) v .rotate (queueBody false v) 0 := by
  induction v with
  | nil => exact .empty _
  | cons b v ih =>
      simpa [queueBody, queuePassStep] using queuePassRun_append
        (queueSingle .rotate (b,.body,false) b (queueCertain .rotate (by decide) _)) ih

private def queueReplayCells (u v : Word) (a b : Bit) : List QueueCell :=
  queueBody true u ++ queueBody false v ++ [(a,.penultimate,false), (b,.last,false)]

private theorem queueReplaySpend (u v : Word) (x a b : Bit) :
    QueuePassRun .seek (queueReplayCells u (x::v) a b) (u ++ x :: v ++ [a,b])
      .seek (queueReplayCells (u ++ [x]) v a b) 0 := by
  have hx := queueSingle .seek (x,.body,false) x (queueCertain .seek (by decide) _)
  have ha := queueSingle .rotate (a,.penultimate,false) a (queueCertain .rotate (by decide) _)
  have hb := queueSingle .rotate (b,.last,false) b (queueCertain .rotate (by decide) _)
  simp [queuePassStep] at hx ha hb
  simpa [queueReplayCells, queueBody, List.map_append, List.append_assoc] using
    queuePassRun_append (queueSeekBody u)
      (queuePassRun_append hx (queuePassRun_append (queueRotateBody v) (queuePassRun_append ha hb)))

private theorem queueReplayPenultimate (u : Word) (a b : Bit) :
    QueuePassRun .seek (queueReplayCells u [] a b) (u ++ [a,b])
      .doubleClock (queueBody true u ++ [(a,.penultimate,true), (b,.last,false)]) 0 := by
  have ha := queueSingle .seek (a,.penultimate,false) a (queueCertain .seek (by decide) _)
  have hb := queueSingle .markLast (b,.last,false) b (queueCertain .markLast (by decide) _)
  simp [queuePassStep] at ha hb
  simpa [queueReplayCells, queueBody] using
    queuePassRun_append (queueSeekBody u) (queuePassRun_append ha hb)

private theorem queueDoubleBody (u : Word) :
    QueuePassRun .doubleClock (queueBody true u) u .doubleClock
      (List.replicate (2*u.length) (queueClockCell .body)) 0 := by
  induction u with
  | nil => exact .empty _
  | cons a u ih =>
      have ha := queueSingle .doubleClock (a,.body,true) a (queueCertain .doubleClock (by decide) _)
      simp [queuePassStep] at ha
      have he : 2 * (u.length+1) = (2*u.length)+1+1 := by omega
      simpa [queueBody, he, List.replicate_succ] using queuePassRun_append ha ih

private theorem queueReplayDouble (u : Word) (a b : Bit) :
    QueuePassRun .doubleClock (queueBody true u ++ [(a,.penultimate,true), (b,.last,false)])
      (u ++ [a,b]) .capture (queueClock (2*u.length+2)) 0 := by
  have ha := queueSingle .doubleClock (a,.penultimate,true) a (queueCertain .doubleClock (by decide) _)
  have hb := queueSingle .doubleClock (b,.last,false) b (queueCertain .doubleClock (by decide) _)
  simp [queuePassStep] at ha hb
  have he : List.replicate (2*u.length) (queueClockCell .body) ++
      [queueClockCell .body, queueClockCell .body] =
        List.replicate (2*u.length+2) (queueClockCell .body) := by
    rw [List.replicate_add]
    rfl
  have h := queuePassRun_append (queueDoubleBody u) (queuePassRun_append ha hb)
  rw [queueClock, ← he, List.append_assoc]
  exact h

private theorem queueReplayAll (u v : Word) (a b : Bit) :
    ReadScore rotatingQueueGambler.control (fun c => rotatingQueueGambler.bet c.state c.top)
      (queuePassConfig .seek (queueReplayCells u v a b))
      (List.replicate (v.length+2) (u ++ v ++ [a,b])).flatten
      (queuePassConfig .capture (queueClock (2*(u++v).length+2))) 0 := by
  induction v generalizing u with
  | nil =>
      have h1 := (queueReplayPenultimate u a b).score []
      have h2 := (queueReplayDouble u a b).score []
      simp only [List.nil_append, List.append_nil] at h1 h2
      simpa [List.replicate_succ, List.append_assoc] using h1.append h2
  | cons x v ih =>
      have h1 := (queueReplaySpend u v x a b).score []
      have h2 := ih (u ++ [x])
      simp only [List.append_nil, List.nil_append] at h1
      have he : (u ++ [x]) ++ v = u ++ x :: v := by simp
      simp only [he] at h2
      simpa [List.length_cons, List.replicate_succ, List.flatten_cons, List.append_assoc] using
        h1.append h2

/-- The queue captures the first copy, predicts the remaining copies
with certainty, and leaves a clock with twice as many cells. -/
theorem queueStage_score (u : Word) (a b : Bit) :
    let y := u ++ [a,b]
    ReadScore rotatingQueueGambler.control (fun c => rotatingQueueGambler.bet c.state c.top)
      (queuePassConfig .capture (queueClock u.length))
      (List.replicate (y.length+1) y).flatten
      (queuePassConfig .capture (queueClock (2*u.length+2))) y.length := by
  have h1 := (queueCapture u a b).score []
  have h2 := queueReplayAll [] u a b
  simp only [List.append_nil, List.nil_append] at h1
  simp only [List.nil_append, queueReplayCells, queueBody, List.map_nil] at h2
  simpa [List.replicate_succ, List.length_append, Nat.add_assoc] using h1.append h2

end

end Agafonov.Algthermo.StorageGibbs
