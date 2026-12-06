module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedScan

@[expose] public section

/-!
# Reading all virtual work heads

The read sweep does not change the physical work tape. It accumulates the
tuple of scanned symbols in finite control, and ends at the physical
origin with the complete source observation.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)

/-- The source observations accumulated before index `j`. -/
def readsThrough {k : ℕ} {Q : Type} {w : List Bool} (c : Cfg k Bool Q w) (j : ℕ) :
    Fin k → Option Bool :=
  fun i => if i.val < j then c.workTapeSymbols i else none

/-- Processing the next index extends the read tuple by its scanned symbol. -/
theorem readsThrough_succ {k : ℕ} {Q : Type} {w : List Bool} (c : Cfg k Bool Q w) (i : Fin k) :
    Function.update (readsThrough c i.val) i (c.workTapeSymbols i) =
      readsThrough c (i.val + 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [readsThrough]
  · have hneq : j.val ≠ i.val := fun h' => h (Fin.ext h')
    have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [Function.update_of_ne h, readsThrough, he]

section
variable {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
variable (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R) (accept : R → Bool)
local notation "M" => foldedMachine tm rec accept

/-- A single marked-head read, followed by a return to the origin, is a
bounded segment and leaves the folded tape unchanged. -/
theorem foldedReadOne {w : List Bool} (c : Cfg k Bool Q w)
    (q : Q) (out : R) (i : Fin k) (reads : Fin k → Option Bool) (S : ℕ)
    (hb : (c.workTapePos i).natAbs < S) :
    BoundedSegment M w S
      (foldedAt (.seekRead q out i.castSucc reads) c.inputPos.val 0 (foldedTape c))
      (foldedAt (.seekRead q out (i.castSucc + 1)
        (Function.update reads i (c.workTapeSymbols i))) c.inputPos.val 0 (foldedTape c)) := by
  let n := (c.workTapePos i).natAbs
  let tape := foldedTape c
  let phase : FoldedPhase k Q R := .seekRead q out i.castSucc reads
  let rs := Function.update reads i (c.workTapeSymbols i)
  let home : FoldedPhase k Q R := .homeRead q out i.castSucc rs
  have hp : c.inputPos.val ≤ w.length + 1 := by have := c.inputPos.isLt; omega
  have hh : 0 < S := by omega
  have hs := foldedAt_scanRight tm rec accept w phase c.inputPos.val 0 n S tape
    hp (Nat.zero_le _) hb (by
      intro j _ hj'
      have hn : n ≠ j := by omega
      have hmark : (tape j).marker i = none := by
        simp [tape, foldedTape, n, hn]
      simp [phase, foldedTransition, hmark])
  have hfound : (tape n).marker i = some (decide (c.workTapePos i < 0)) := by
    simp [tape, foldedTape, n]
  have hread : (tape n).symbol i (decide (c.workTapePos i < 0)) =
      c.workTapeSymbols i := foldedTape_read c i
  have hstep := foldedAt_scanStep tm rec accept w phase home c.inputPos.val n tape
    .stay hp (by simp [phase, home, rs, foldedTransition, hfound, hread])
  have hhome := foldedAt_scanLeft tm rec accept w home c.inputPos.val n S tape hp hb
    (by
      intro j hj' _
      have hn : j ≠ 0 := by omega
      simp [home, foldedTransition, tape, foldedTape, hn])
  have hend := foldedAt_scanStep tm rec accept w home
    (.seekRead q out (i.castSucc + 1) rs) c.inputPos.val 0 tape .stay hp (by
      simp [home, foldedTransition, tape, foldedTape])
  exact ((BoundedSegment.snoc hs hstep hb).trans hhome).snoc hend hh

/-- A complete read sweep visits every virtual work head and terminates
with the original source tuple in the control. -/
theorem foldedReadAll {w : List Bool} (c : Cfg k Bool Q w)
    (q : Q) (out : R) (S : ℕ) (hS : 0 < S)
    (hb : ∀ i, (c.workTapePos i).natAbs < S) :
    BoundedSegment M w S
      (foldedAt (.seekRead q out 0 (fun _ => none)) c.inputPos.val 0 (foldedTape c))
      (foldedAt (.seekWrite q out 0 c.workTapeSymbols) c.inputPos.val 0 (foldedTape c)) := by
  have aux (j : ℕ) (hj : j ≤ k) :
      BoundedSegment M w S
        (foldedAt (.seekRead q out 0 (fun _ => none)) c.inputPos.val 0 (foldedTape c))
        (foldedAt (.seekRead q out ⟨j, by omega⟩ (readsThrough c j))
          c.inputPos.val 0 (foldedTape c)) := by
    induction j with
    | zero =>
      have he : readsThrough c 0 = fun _ => none := by funext i; simp [readsThrough]
      rw [he]
      exact .single _ hS
    | succ j ih =>
      let i : Fin k := ⟨j, by omega⟩
      have hq := foldedReadOne tm rec accept c q out i (readsThrough c j) S (hb i)
      have he : Function.update (readsThrough c j) i (c.workTapeSymbols i) =
          readsThrough c (j + 1) := readsThrough_succ c i
      have hi : i.castSucc + 1 = (⟨j + 1, by omega⟩ : Fin (k + 1)) := by
        apply Fin.ext
        exact Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)
      rw [he, hi] at hq
      exact (ih (by omega)).trans hq
  have hreads : readsThrough c k = c.workTapeSymbols := by
    funext i
    simp [readsThrough, i.isLt]
  have hall := aux k le_rfl
  rw [hreads] at hall
  have hp : c.inputPos.val ≤ w.length + 1 := by have := c.inputPos.isLt; omega
  have hfinal := foldedAt_scanStep tm rec accept w
    (.seekRead q out (⟨k, by omega⟩ : Fin (k + 1)) c.workTapeSymbols)
    (.seekWrite q out 0 c.workTapeSymbols) c.inputPos.val 0 (foldedTape c) .stay hp
    (by simp [foldedTransition])
  exact .snoc hall hfinal hS

end

end Agafonov.MatrixNormality.ClassifierMachine
