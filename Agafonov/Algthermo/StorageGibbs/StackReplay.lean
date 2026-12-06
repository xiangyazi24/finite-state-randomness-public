module
public import Agafonov.Algthermo.StorageGibbs.StackSweeps
@[expose] public section

/-!
# Two-stack replay invariants

For each pair of passes in Theorem 7.6 of the half-barrier paper,
the backward pass preserves the replay flags and the forward pass
spends the first unspent cell.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- Attach the first-position mark and leave all subsequent cells unmarked. -/
def markReplay (first : Bool) (l : List QueueCell) : List ReplayCell :=
  match l with
  | [] => []
  | a :: v => (a,first) :: v.map (·, false)

/-- The queue data carried by a forward stack sweep. -/
def replayCells (u v : Word) (a b : Bit) : List QueueCell :=
  u.map (·,.body,true) ++ v.map (·,.body,false) ++
    [(a,.penultimate,false), (b,.last,false)]

/-- An unmarked run of cells has no first-position flag. -/
theorem markReplay_false (l : List QueueCell) :
    markReplay false l = l.map (·, false) := by cases l <;> rfl

private theorem stackRotateTail (v : Word) (a b : Bit) (first : Bool) :
    StackForwardRun .rotate (markReplay first (replayCells [] v a b)) (v ++ [a,b])
      .seek (markReplay first (replayCells [] v a b)) := by
  induction v generalizing first with
  | nil =>
      exact .read (by decide) (show PassTag.penultimate ≠ .last by decide) rfl rfl
        (.last (show QueueMode.rotate ≠ .doubleClock by decide) rfl rfl rfl)
  | cons x v ih =>
      simp only [replayCells, List.map_nil, List.nil_append, List.map_cons,
        List.cons_append, markReplay]
      have htail := ih false
      rw [markReplay_false] at htail
      exact .read (by decide) (show PassTag.body ≠ .last by decide) rfl rfl htail

private theorem prependSpentBody (u : Word) {l r : List QueueCell} {w : Word} {q : QueueMode}
    (h : ∀ f, StackForwardRun .seek (markReplay f l) w q (markReplay f r)) (first : Bool) :
    StackForwardRun .seek (markReplay first (u.map (·,.body,true) ++ l)) (u ++ w)
      q (markReplay first (u.map (·,.body,true) ++ r)) := by
  induction u generalizing first with
  | nil => exact h first
  | cons x u ih =>
      simp only [List.map_cons, List.cons_append, markReplay]
      have htail := ih false
      simp only [markReplay_false] at htail
      exact .read (by decide) (show PassTag.body ≠ .last by decide) rfl rfl htail

private theorem stackForwardSpend (u v : Word) (x a b : Bit) (first : Bool) :
    StackForwardRun .seek (markReplay first (replayCells u (x :: v) a b))
      (u ++ x :: v ++ [a,b]) .seek (markReplay first (replayCells (u ++ [x]) v a b)) := by
  have h (f : Bool) :
      StackForwardRun .seek (markReplay f (replayCells [] (x :: v) a b))
        (x :: v ++ [a,b]) .seek (markReplay f (replayCells [x] v a b)) := by
    simp only [replayCells, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      markReplay]
    have htail := stackRotateTail v a b false
    rw [markReplay_false] at htail
    exact .read (by decide) (show PassTag.body ≠ .last by decide) rfl rfl htail
  simpa [replayCells, List.map_append, List.append_assoc] using prependSpentBody u h first

private theorem stackForwardPenultimate (u : Word) (a b : Bit) (first : Bool) :
    StackForwardRun .seek (markReplay first (replayCells u [] a b)) (u ++ [a,b])
      .doubleClock (markReplay first
        (u.map (·,.body,true) ++ [(a,.penultimate,true), (b,.last,false)])) := by
  have h (f : Bool) :
      StackForwardRun .seek (markReplay f [(a,.penultimate,false), (b,.last,false)]) [a,b]
        .doubleClock (markReplay f [(a,.penultimate,true), (b,.last,false)]) :=
    .read (by decide) (show PassTag.penultimate ≠ .last by decide) rfl rfl
      (.last (show QueueMode.markLast ≠ .doubleClock by decide) rfl rfl rfl)
  simpa [replayCells] using prependSpentBody u h first

/-- The source of the backward pass has the already marked cells in reverse order. -/
abbrev backwardCells (l : List QueueCell) : List ReplayCell := (markReplay true l).reverse

/-- Reversing a marked stack preserves each cell and restores the input order. -/
theorem stackBackward_replay (side : Bool) (q : QueueMode) {l : List QueueCell}
    (hl : l ≠ []) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.backward q) (backwardCells l) []) (l.map Prod.fst).reverse
      (stackPassConfig (!side) (.forward q) (markReplay true l) []) 0 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a v =>
      simpa [backwardCells, markReplay, List.reverse_cons, List.map_reverse] using
        stackBackward_score side q v.reverse a []

private theorem replayCells_bits (u v : Word) (a b : Bit) :
    (replayCells u v a b).map Prod.fst = u ++ v ++ [a,b] := by
  induction u with
  | nil =>
      induction v with
      | nil => rfl
      | cons b v ih => simpa [replayCells] using congrArg (List.cons b) ih
  | cons a u ih => simpa [replayCells] using congrArg (List.cons a) ih

private theorem replayCells_nonempty (u v : Word) (a b : Bit) : replayCells u v a b ≠ [] := by
  simp [replayCells]

/-- A reverse-and-forward pair spends a body cell and returns to its
starting orientation. -/
theorem stackReplay_body (side : Bool) (u v : Word) (x a b : Bit) :
    let y := u ++ x :: v ++ [a,b]
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.backward .seek) (backwardCells (replayCells u (x::v) a b)) [])
      (y.reverse ++ y)
      (stackPassConfig side (.backward .seek) (backwardCells (replayCells (u++[x]) v a b)) []) 0 := by
  have h1 := stackBackward_replay side .seek (replayCells_nonempty u (x::v) a b)
  have h2 := (stackForwardSpend u v x a b true).score (!side) []
  simpa [replayCells_bits, List.append_assoc] using h1.append h2

/-- Spending the penultimate cell schedules the next pair to double the capture clock. -/
theorem stackReplay_penultimate (side : Bool) (u : Word) (a b : Bit) :
    let y := u ++ [a,b]
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.backward .seek) (backwardCells (replayCells u [] a b)) [])
      (y.reverse ++ y)
      (stackPassConfig side (.backward .doubleClock)
        (backwardCells (u.map (·,.body,true) ++ [(a,.penultimate,true), (b,.last,false)])) []) 0 := by
  have h1 := stackBackward_replay side .seek (replayCells_nonempty u [] a b)
  have h2 := (stackForwardPenultimate u a b true).score (!side) []
  simpa [replayCells_bits] using h1.append h2

end

end Agafonov.Algthermo.StorageGibbs
