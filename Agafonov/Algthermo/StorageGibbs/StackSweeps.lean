module
public import Agafonov.Algthermo.StorageGibbs.StackPass
@[expose] public section

/-!
# Scored sweeps of the two stacks

A sweep transfers all cells in one direction before switching roles.
This is the one-pass invariant of the two-stack construction in
Theorem 7.6 of the half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- One read retains the current direction when the table's swap flag
is false. -/
theorem stackScore_continue (side : Bool) {p p' : ReplayPhase}
    {src dst added : List ReplayCell} {b : Bit} {k : ℕ}
    (h : stackPassStep p src.head? dst.head?.isNone b = (false,p',added))
    (hw : ((stackPassWager p src.head?).weight b : ℝ) = (1/2 : ℝ)^k) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side p src dst) [b]
      (stackPassConfig side p' src.tail (added ++ dst)) k := by
  have hs := stackPass_advance side p src dst b
  simp only [h, Bool.false_eq_true, ite_false] at hs
  have hb := stackPass_bet side p src dst
  refine Nat.add_zero k ▸ ReadScore.cons hs ?_ (.nil _)
  rw [hb]
  exact hw

/-- One read swaps the current source and receiving stack when the
table's swap flag is true. -/
theorem stackScore_exchange (side : Bool) {p p' : ReplayPhase}
    {src dst added : List ReplayCell} {b : Bit} {k : ℕ}
    (h : stackPassStep p src.head? dst.head?.isNone b = (true,p',added))
    (hw : ((stackPassWager p src.head?).weight b : ℝ) = (1/2 : ℝ)^k) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side p src dst) [b]
      (stackPassConfig (!side) p' (added ++ dst) src.tail) k := by
  have hs := stackPass_advance side p src dst b
  simp only [h, ite_true] at hs
  have hb := stackPass_bet side p src dst
  refine Nat.add_zero k ▸ ReadScore.cons hs ?_ (.nil _)
  rw [hb]
  exact hw

/-- All cells above the original first cell transfer one at a time.
The stored first mark is inspected only at the end of the backward pass. -/
theorem stackBackward_score (side : Bool) (q : QueueMode)
    (v : List QueueCell) (first : QueueCell) (dst : List ReplayCell) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.backward q) (v.map (·, false) ++ [(first,true)]) dst)
      (v.map Prod.fst ++ [first.1])
      (stackPassConfig (!side) (.forward q) ((first,true) :: v.reverse.map (·, false) ++ dst) []) 0 := by
  induction v generalizing dst with
  | nil =>
      simpa [stackPassStep] using
        (stackScore_exchange side (p := .backward q) (src := [(first,true)]) (dst := dst)
          (p' := .forward q) (b := first.1) (k := 0) (added := [(first,true)])
          rfl (by simp [stackPassWager, certainWager]))
  | cons a v ih =>
      have ha := stackScore_continue side (p := .backward q)
        (src := (a,false) :: v.map (·, false) ++ [(first,true)]) (dst := dst)
        (p' := .backward q) (b := a.1) (k := 0) (added := [(a,false)])
        rfl (by simp [stackPassWager, certainWager])
      simpa [List.reverse_cons, List.map_append, List.append_assoc] using
        ha.append (ih ((a,false) :: dst))

/-- A finite sequence of ordinary forward transfers. The source
consumed by the relation retains the original first-position marks. -/
inductive StackForwardRun : QueueMode → List ReplayCell → Word →
    QueueMode → List ReplayCell → Prop
  | last {q r : QueueMode} {cell out : ReplayCell} :
      q ≠ .doubleClock →
      cell.1.2.1 = .last →
      queuePassStep q cell.1 cell.1.1 = (r, [out.1]) → out.2 = cell.2 →
      StackForwardRun q [cell] [cell.1.1] r [out]
  | read {q r s : QueueMode} {cell out : ReplayCell} {v u : List ReplayCell} {w : Word} :
      q ≠ .doubleClock →
      cell.1.2.1 ≠ .last →
      queuePassStep q cell.1 cell.1.1 = (r, [out.1]) → out.2 = cell.2 →
      StackForwardRun r v w s u →
      StackForwardRun q (cell :: v) (cell.1.1 :: w) s (out :: u)

/-- At the end of a forward sweep the receiving list contains the
transformed cells in reverse order, and the next sweep is backward. -/
theorem StackForwardRun.score {q r : QueueMode} {u v : List ReplayCell} {w : Word}
    (h : StackForwardRun q u w r v) (side : Bool) (dst : List ReplayCell) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig side (.forward q) u dst) w
      (stackPassConfig (!side) (.backward r) (v.reverse ++ dst) []) 0 := by
  induction h generalizing dst with
  | @last q r a b hq htag htable hmark =>
      have hb : (b.1, a.2) = b := by rw [← hmark]
      simpa using stackScore_exchange side (p := .forward q) (src := [a]) (dst := dst)
        (b := a.1.1) (p' := .backward r) (added := [b]) (k := 0)
        (by simp [stackPassStep, htable, htag, hq, hb]) (by simp [stackPassWager, certainWager])
  | @read q r s a b u v w hq htag htable hmark htail ih =>
      have hb : (b.1, a.2) = b := by rw [← hmark]
      have ha := stackScore_continue side (p := .forward q) (src := a :: u) (dst := dst)
        (b := a.1.1) (p' := .forward r) (added := [b]) (k := 0)
        (by simp [stackPassStep, htable, htag, hq, hb]) (by simp [stackPassWager, certainWager])
      simpa [List.reverse_cons, List.append_assoc] using ha.append (ih (b :: dst))

end

end Agafonov.Algthermo.StorageGibbs
