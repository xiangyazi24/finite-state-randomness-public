module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedWriteTape
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedRead

@[expose] public section

/-!
# Writing and moving all virtual work heads

Each work-tape action is applied only after the original read tuple has
been collected in finite control. The write scans are therefore sequential
implementations of the simultaneous source head movements.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)

section
variable {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
variable (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R) (accept : R → Bool)
local notation "M" => foldedMachine tm rec accept

/-- One virtual write and head movement, followed by a return scan. -/
theorem foldedWriteOne {w : List Bool} (c : Cfg k Bool Q w)
    (q : Q) (out : R) (i : Fin k) (reads : Fin k → Option Bool) (S : ℕ)
    (a : Turing.Action k Bool Q)
    (ha : a = tm.tr q (sourceInputSymbol (readInput w c.inputPos.val)) reads)
    (hb : (c.workTapePos i).natAbs < S)
    (hb' : (c.workTapePos i + ((a.workTapes i).2.cast : ℤ)).natAbs < S) :
    BoundedSegment M w S
      (foldedAt (.seekWrite q out i.castSucc reads) c.inputPos.val 0 (foldedTape c))
      (foldedAt (.seekWrite q out (i.castSucc + 1) reads) c.inputPos.val 0
        (foldedTape (sourceWriteOne c i (a.workTapes i).1 (a.workTapes i).2))) := by
  classical
  let z := c.workTapePos i
  let n := z.natAbs
  let m := (a.workTapes i).2
  let wr := (a.workTapes i).1
  let dest := (z + (m.cast : ℤ)).natAbs
  let neg := decide (z < 0)
  let motion := foldedMotion (decide (n = 0)) neg m
  let tape := foldedTape c
  let removed := foldedRemoved c i wr
  let installed := foldedInstalled c i wr m
  let phase : FoldedPhase k Q R := .seekWrite q out i.castSucc reads
  let place : FoldedPhase k Q R := .place q out i reads motion.2
  let home : FoldedPhase k Q R := .homeWrite q out i.castSucc reads
  have hs : 0 < S := by omega
  have hp : c.inputPos.val ≤ w.length + 1 := by have := c.inputPos.isLt; omega
  have hscan := foldedAt_scanRight tm rec accept w phase c.inputPos.val 0 n S tape
    hp (Nat.zero_le _) hb (by
      intro j _ hj'
      have hn : n ≠ j := by omega
      have hmark : (tape j).marker i = none := by simp [tape, foldedTape, z, n, hn]
      simp [phase, foldedTransition, hmark])
  have hm : (tape n).marker i = some neg := by simp [tape, foldedTape, n, z, neg]
  have horg : (tape n).origin = decide (n = 0) := rfl
  let writeAction : FoldedAction k Q R :=
    foldedAction place ((tape n).remove i neg wr) motion.1
  have hwrite := foldedAt_step tm rec accept w phase c.inputPos.val n tape writeAction
    (by simp [phase, foldedTransition, hm, horg, ← ha,
      writeAction, place, motion, wr, m])
  have hmotion : motion.1.apply n = dest := foldedMotion_apply z m
  have hwrite' : (M).Step w (foldedAt phase c.inputPos.val n tape)
      (foldedAt place c.inputPos.val dest removed) := by
    change (M).Step w (foldedAt phase c.inputPos.val n tape)
      (foldedAt place (min c.inputPos.val (w.length + 1)) (motion.1.apply n) removed) at hwrite
    rw [Nat.min_eq_left hp, hmotion] at hwrite
    exact hwrite
  let markAction : FoldedAction k Q R :=
    foldedAction home ((removed dest).install i motion.2) .stay
  have hplace := foldedAt_step tm rec accept w place c.inputPos.val dest removed markAction rfl
  have hplace' : (M).Step w (foldedAt place c.inputPos.val dest removed)
      (foldedAt home c.inputPos.val dest installed) := by
    change (M).Step w (foldedAt place c.inputPos.val dest removed)
      (foldedAt home (min c.inputPos.val (w.length + 1)) dest installed) at hplace
    rw [Nat.min_eq_left hp] at hplace
    exact hplace
  have heq : installed = foldedTape (sourceWriteOne c i wr m) := foldedInstalled_eq c i wr m
  have hhome := foldedAt_scanLeft tm rec accept w home c.inputPos.val dest S installed
    hp hb' (by
      intro j hj' _
      have hn : j ≠ 0 := by omega
      simp [home, foldedTransition, heq, foldedTape, hn])
  have hfin := foldedAt_scanStep tm rec accept w home
    (.seekWrite q out (i.castSucc + 1) reads) c.inputPos.val 0 installed .stay hp
    (by simp [home, foldedTransition, heq, foldedTape])
  have hpath := (((hscan.snoc hwrite' hb').snoc hplace' hb').trans hhome).snoc hfin hs
  rwa [heq] at hpath

end

/-- The intermediate configuration after applying the first `j` source
work-tape actions. Its input position, state and output still have their
original values. -/
def writeThrough {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (a : Turing.Action k Bool Q) (j : ℕ) : Cfg k Bool Q w :=
  { c with
    workTapes := fun i => if i.val < j then (a.apply c).workTapes i else c.workTapes i
    workTapePos := fun i => if i.val < j then (a.apply c).workTapePos i else c.workTapePos i }

/-- No work-tape action has yet been applied at index zero. -/
theorem writeThrough_zero {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (a : Turing.Action k Bool Q) :
    writeThrough c a 0 = c := by
  ext <;> simp [writeThrough]

/-- The next work-tape action updates exactly one of the remaining
source tape tracks. -/
theorem writeThrough_succ {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (a : Turing.Action k Bool Q) (i : Fin k) :
    sourceWriteOne (writeThrough c a i.val) i (a.workTapes i).1 (a.workTapes i).2 =
      writeThrough c a (i.val + 1) := by
  classical
  apply Cfg.ext
  · rfl
  · rfl
  · funext j x
    by_cases h : j = i
    · subst j
      cases hw : (a.workTapes i).1 with
      | none =>
        simp [sourceWriteOne, writeThrough, Turing.Action.apply, Cfg.workTapeSymbols,
          hw, Function.update_eq_self]
      | some b =>
        simp [sourceWriteOne, writeThrough, Turing.Action.apply, hw]
    · have he : j ≤ i ↔ j < i := ⟨fun hj => lt_of_le_of_ne hj h, le_of_lt⟩
      simp [sourceWriteOne, writeThrough, Function.update_of_ne h, he]
  · funext j
    by_cases h : j = i
    · subst j
      simp [sourceWriteOne, writeThrough, Turing.Action.apply]
    · have he : j ≤ i ↔ j < i := ⟨fun hj => lt_of_le_of_ne hj h, le_of_lt⟩
      simp [sourceWriteOne, writeThrough, Function.update_of_ne h, he]
  · rfl

section
variable {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
variable (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R) (accept : R → Bool)
local notation "M" => foldedMachine tm rec accept

/-- A complete write sweep, followed by the synchronized source control,
input movement and output update. -/
theorem foldedWriteAll {w : List Bool} (c : Cfg k Bool Q w)
    (q : Q) (S : ℕ) (hS : 0 < S)
    (a : Turing.Action k Bool Q)
    (ha : a = tm.tr q c.inputSymbol c.workTapeSymbols)
    (hb : ∀ i, (c.workTapePos i).natAbs < S)
    (hb' : ∀ i, ((a.apply c).workTapePos i).natAbs < S) :
    BoundedSegment M w S
      (foldedAt (.seekWrite q (rec.record c.output) 0 c.workTapeSymbols)
        c.inputPos.val 0 (foldedTape c))
      (foldedBoundary rec (a.apply c)) := by
  let out := rec.record c.output
  let reads := c.workTapeSymbols
  have aux (j : ℕ) (hj : j ≤ k) :
      BoundedSegment M w S
        (foldedAt (.seekWrite q out 0 reads) c.inputPos.val 0 (foldedTape c))
        (foldedAt (.seekWrite q out ⟨j, by omega⟩ reads)
          c.inputPos.val 0 (foldedTape (writeThrough c a j))) := by
    induction j with
    | zero => rw [writeThrough_zero]; exact .single _ hS
    | succ j ih =>
      let i : Fin k := ⟨j, by omega⟩
      let d := writeThrough c a j
      have hs : d.inputPos = c.inputPos := rfl
      have hpos : d.workTapePos i = c.workTapePos i := by simp [d, writeThrough, i]
      have hsym : sourceInputSymbol (readInput w d.inputPos.val) = c.inputSymbol :=
        sourceInputSymbol_eq c
      have ht := foldedWriteOne tm rec accept d q out i reads S a
        (by rw [hsym]; exact ha)
        (by rw [hpos]; exact hb i)
        (by rw [hpos]; exact hb' i)
      have he : sourceWriteOne d i (a.workTapes i).1 (a.workTapes i).2 =
          writeThrough c a (j + 1) := writeThrough_succ c a i
      have hi : i.castSucc + 1 = (⟨j + 1, by omega⟩ : Fin (k + 1)) := by
        apply Fin.ext
        exact Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)
      rw [hs, he, hi] at ht
      exact (ih (by omega)).trans ht
  have ht := aux k le_rfl
  let d := writeThrough c a k
  let phase : FoldedPhase k Q R := .seekWrite q out ⟨k, by omega⟩ reads
  let finalAction : FoldedAction k Q R :=
    ⟨.ready a.state (rec.emit out a.output), foldedTape d 0, sourceMove a.inputTape, .stay⟩
  have hstep := foldedAt_step tm rec accept w phase c.inputPos.val 0 (foldedTape d) finalAction
    (by simp [phase, foldedTransition, finalAction, reads, sourceInputSymbol_eq, ← ha])
  have hd : foldedTape d = foldedTape (a.apply c) := by
    funext n
    have hwork : d.workTapes = (a.apply c).workTapes := by
      funext i; simp [d, writeThrough]
    have hhead : d.workTapePos = (a.apply c).workTapePos := by
      funext i; simp [d, writeThrough]
    simp [foldedTape, hwork, hhead]
  have hfinal : (M).Step w (foldedAt phase c.inputPos.val 0 (foldedTape d))
      (foldedBoundary rec (a.apply c)) := by
    change (M).Step w (foldedAt phase c.inputPos.val 0 (foldedTape d))
      (foldedAt (.ready a.state (rec.emit out a.output))
        (min ((sourceMove a.inputTape).apply c.inputPos.val) (w.length + 1)) 0
        (Function.update (foldedTape d) 0 (foldedTape d 0))) at hstep
    have he : foldedAt (.ready a.state (rec.emit out a.output))
        (min ((sourceMove a.inputTape).apply c.inputPos.val) (w.length + 1)) 0
        (Function.update (foldedTape d) 0 (foldedTape d 0)) =
        foldedBoundary rec (a.apply c) := by
      change foldedAt (.ready a.state (rec.emit (rec.record c.output) a.output))
          (min ((sourceMove a.inputTape).apply c.inputPos.val) (w.length + 1)) 0
          (Function.update (foldedTape d) 0 (foldedTape d 0)) =
        foldedAt (.ready a.state (rec.record (c.output ++ a.output.toList)))
          (Turing.moveInputPos c.inputPos a.inputTape).val 0 (foldedTape (a.apply c))
      rw [sourceMove_eq c.inputPos a.inputTape, record_append_emit rec c.output a.output,
        Function.update_eq_self, hd]
    rw [he] at hstep
    exact hstep
  exact ht.snoc hfinal hS

end

end Agafonov.MatrixNormality.ClassifierMachine
