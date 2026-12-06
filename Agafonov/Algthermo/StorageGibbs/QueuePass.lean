module
public import Agafonov.Algthermo.StorageGibbs.ReadScores
public import Mathlib.Tactic.DeriveFintype
@[expose] public section

/-!
# Queue capture and rotations

Finite control for the queue predictor of Theorem 7.6 of the
half-barrier paper. Position tags distinguish the two terminal cells
of a capture clock and a spent flag counts complete replay passes.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- Tags are attached to the two terminal positions of every pass. -/
inductive PassTag
  | body | penultimate | last
  deriving DecidableEq

instance : Fintype PassTag where
  elems := {.body, .penultimate, .last}
  complete x := by cases x <;> simp

/-- A queue cell stores a bit, its position tag, and the replay flag. -/
abbrev QueueCell := Bit × PassTag × Bool

/-- Replay spends one cell per pass. The pass following the penultimate
mark replaces the input clock by twice as many capture cells. -/
inductive QueueMode
  | capture | seek | rotate | markLast | doubleClock
  deriving DecidableEq

instance : Fintype QueueMode where
  elems := {.capture, .seek, .rotate, .markLast, .doubleClock}
  complete x := by cases x <;> simp

def queueStateCode : QueueMode ≃ Fin (Fintype.card QueueMode) := Fintype.equivFin _
def queueCellCode : QueueCell ≃ Fin (Fintype.card QueueCell) := Fintype.equivFin _

/-- A fresh dummy carries only its positional tag. -/
def queueClockCell (tag : PassTag) : QueueCell := (0, tag, false)

/-- Capture stores the input bit. Replay inspects the spent flag once per pass. -/
def queuePassStep : QueueMode → QueueCell → Bit → QueueMode × List QueueCell
  | .capture, (_, tag, _), b =>
      (if tag = .last then .seek else .capture, [(b, tag, false)])
  | .seek, (a, tag, spent), _ =>
      if spent then (.seek, [(a, tag, spent)])
      else (if tag = .penultimate then .markLast else .rotate, [(a, tag, true)])
  | .rotate, cell, _ =>
      (if cell.2.1 = .last then .seek else .rotate, [cell])
  | .markLast, cell, _ => (.doubleClock, [cell])
  | .doubleClock, cell, _ =>
      if cell.2.1 = .last then (.capture, [queueClockCell .penultimate, queueClockCell .last])
      else (.doubleClock, [queueClockCell .body, queueClockCell .body])

/-- The queue always appends at least one cell on a read. -/
theorem queuePassStep_nonempty (q : QueueMode) (a : QueueCell) (b : Bit) :
    (queuePassStep q a b).2 ≠ [] := by
  rcases a with ⟨a, tag, spent⟩
  cases q <;> simp [queuePassStep] <;> split <;> simp

/-- A capture uses the fair wager and a replay predicts the front bit. -/
def queueWager (q : QueueMode) (a : QueueCell) : Wager :=
  if q = .capture then storageFairWager else certainWager a.1

/-- The initial queue holds the length-two capture clock. -/
abbrev rotatingQueueGambler : QueueGambler where
  states := Fintype.card QueueMode
  symbols := Fintype.card QueueCell
  start := ⟨queueStateCode .capture, queueCellCode (queueClockCell .penultimate),
    [queueCellCode (queueClockCell .last)]⟩
  table := fun q a b =>
    let (r, v) := queuePassStep (queueStateCode.symm q) (queueCellCode.symm a) b
    (queueStateCode r, true, v.map queueCellCode)
  bet := fun q a => queueWager (queueStateCode.symm q) (queueCellCode.symm a)

/-- The operational stack-shaped configuration is the front and rear
of a nonempty queue. -/
def queuePassConfig (q : QueueMode) (l : List QueueCell) :
    StackConfig (Fin rotatingQueueGambler.states) (Fin rotatingQueueGambler.symbols) :=
  ⟨queueStateCode q, queueCellCode (l.headD (queueClockCell .last)), l.tail.map queueCellCode⟩

/-- Removing the front and appending the table's output implements the
transition on a nonempty list representation. -/
theorem queuePass_advance (q : QueueMode) (a : QueueCell) (l : List QueueCell) (b : Bit) :
    rotatingQueueGambler.control.advance (queuePassConfig q (a :: l)) (some b) =
      some (queuePassConfig (queuePassStep q a b).1 (l ++ (queuePassStep q a b).2)) := by
  have hne : l ++ (queuePassStep q a b).2 ≠ [] := by
    simp [queuePassStep_nonempty]
  cases he : l ++ (queuePassStep q a b).2 with
  | nil => exact (hne he).elim
  | cons x xs =>
      have hm := congrArg (List.map queueCellCode) he
      simp only [List.map_append, List.map_cons] at hm
      simp [QueueGambler.control, rotatingQueueGambler, queuePassConfig]
      rw [hm]

/-- A complete front-to-rear pass with an explicit accumulator supplies
a finite path in the frozen queue control. -/
inductive QueuePassRun : QueueMode → List QueueCell → Word → QueueMode → List QueueCell → ℕ → Prop
  | empty (q : QueueMode) : QueuePassRun q [] [] q [] 0
  | read {q r s : QueueMode} {a : QueueCell} {b : Bit} {l v u : List QueueCell} {w : Word}
      {k h : ℕ} :
      queuePassStep q a b = (r, v) →
      ((queueWager q a).weight b : ℝ) = (1/2 : ℝ)^k →
      QueuePassRun r l w s u h →
      QueuePassRun q (a :: l) (b :: w) s (v ++ u) (k + h)

/-- A pass does not inspect cells already appended to the rear. -/
theorem QueuePassRun.score {q r : QueueMode} {l u : List QueueCell} {w : Word} {k : ℕ}
    (h : QueuePassRun q l w r u k) (rear : List QueueCell) :
    ReadScore rotatingQueueGambler.control
      (fun c => rotatingQueueGambler.bet c.state c.top)
      (queuePassConfig q (l ++ rear)) w (queuePassConfig r (rear ++ u)) k := by
  induction h generalizing rear with
  | empty => simpa using ReadScore.nil (queuePassConfig _ rear)
  | @read q r s a b l v u w k h hstep hw hrest ih =>
      rw [← List.append_assoc rear v u]
      refine ReadScore.cons ?_ ?_ (ih (rear ++ v))
      · simpa only [List.cons_append, hstep, Prod.fst, Prod.snd, List.append_assoc] using
          queuePass_advance q a (l ++ rear) b
      · simpa [rotatingQueueGambler, queuePassConfig] using hw

end

end Agafonov.Algthermo.StorageGibbs
