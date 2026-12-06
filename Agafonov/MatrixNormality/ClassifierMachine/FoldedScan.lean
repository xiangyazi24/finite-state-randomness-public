module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedMachine
public import Agafonov.MatrixNormality.ClassifierMachine.BoundedSegment

@[expose] public section

/-!
# Bounded physical scans

The only potentially unbounded loops of the folded simulator search for a
single head marker or return to the physical origin. Both loops are
bounded by the position of the source head, with exact finite paths.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)

abbrev FoldedConfig (k : ℕ) (Q R : Type) :=
  Holzer.Logspace.Configuration (FoldedRow k) (FoldedPhase k Q R)

/-- Physical configuration at a given scan position. -/
def foldedAt {k : ℕ} {Q R : Type} (q : FoldedPhase k Q R)
    (pos head : ℕ) (tape : ℕ → FoldedRow k) : FoldedConfig k Q R :=
  ⟨q, pos, head, tape⟩

section
variable {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
variable (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R) (accept : R → Bool)

local notation "M" => foldedMachine tm rec accept

/-- One explicitly computed local transition is legal in the target machine. -/
theorem foldedAt_step (w : List Bool) (q : FoldedPhase k Q R)
    (pos head : ℕ) (tape : ℕ → FoldedRow k)
    (a : FoldedAction k Q R)
    (ha : foldedTransition tm rec q (readInput w pos) (tape head) = some a) :
    (M).Step w (foldedAt q pos head tape)
      (foldedAt a.state (min (a.inputMove.apply pos) (w.length + 1))
        (a.workMove.apply head) (Function.update tape head a.write)) := by
  classical
  refine ⟨a, ?_, rfl⟩
  change a ∈ foldedTable (foldedTransition tm rec q (readInput w pos) (tape head))
  rw [ha]
  exact Finset.mem_singleton_self a

/-- A local scan step that does not change the tape or input position. -/
theorem foldedAt_scanStep (w : List Bool) (q q' : FoldedPhase k Q R)
    (pos head : ℕ) (tape : ℕ → FoldedRow k) (m : Move)
    (hp : pos ≤ w.length + 1)
    (ha : foldedTransition tm rec q (readInput w pos) (tape head) =
      some (foldedAction q' (tape head) m)) :
    (M).Step w (foldedAt q pos head tape) (foldedAt q' pos (m.apply head) tape) := by
  classical
  have h := foldedAt_step tm rec accept w q pos head tape _ ha
  change (M).Step w (foldedAt q pos head tape)
    (foldedAt q' (min pos (w.length + 1)) (m.apply head)
      (Function.update tape head (tape head))) at h
  rw [Nat.min_eq_left hp, Function.update_eq_self] at h
  exact h

/-- Rightward scan with a fixed phase and unchanged tape. The hypotheses
certify all scanned positions before the endpoint, without charging any
position beyond it. -/
theorem foldedAt_scanRight (w : List Bool) (q : FoldedPhase k Q R)
    (pos start last S : ℕ) (tape : ℕ → FoldedRow k)
    (hp : pos ≤ w.length + 1) (hle : start ≤ last) (hb : last < S)
    (ha : ∀ n, start ≤ n → n < last →
      foldedTransition tm rec q (readInput w pos) (tape n) =
        some (foldedAction q (tape n) .right)) :
    BoundedSegment M w S (foldedAt q pos start tape) (foldedAt q pos last tape) := by
  induction last with
  | zero =>
    have he : start = 0 := by omega
    subst start
    exact .single _ hb
  | succ n ih =>
    by_cases h : start = n + 1
    · subst start
      exact .single _ hb
    · have hprev := ih (by omega) (by omega) (fun i hi hi' => ha i hi (by omega))
      exact .snoc hprev
        (foldedAt_scanStep tm rec accept w q q pos n tape .right hp
          (ha n (by omega) (by omega))) hb

/-- Leftward scan to the origin, with fixed phase and unchanged tape.
Every intermediate position is bounded by the start position. -/
theorem foldedAt_scanLeft (w : List Bool) (q : FoldedPhase k Q R)
    (pos start S : ℕ) (tape : ℕ → FoldedRow k)
    (hp : pos ≤ w.length + 1) (hb : start < S)
    (ha : ∀ n, 0 < n → n ≤ start →
      foldedTransition tm rec q (readInput w pos) (tape n) =
        some (foldedAction q (tape n) .left)) :
    BoundedSegment M w S (foldedAt q pos start tape) (foldedAt q pos 0 tape) := by
  induction start with
  | zero => exact .single _ hb
  | succ n ih =>
    have hstep := foldedAt_scanStep tm rec accept w q q pos (n + 1) tape .left hp
      (ha (n + 1) (by omega) le_rfl)
    change (M).Step w (foldedAt q pos (n + 1) tape) (foldedAt q pos n tape) at hstep
    exact (BoundedSegment.snoc (.single _ hb) hstep (by
      change n < S
      omega)).trans (ih (by omega) (fun i hi hi' => ha i hi (by omega)))

/-- Source runs begin one position to the right of the target's initial
input head. The single initialization step writes the origin row and
aligns the input heads. -/
theorem foldedBoot (w : List Bool) (S : ℕ) (hS : 0 < S) :
    BoundedSegment M w S (M).initial (foldedBoundary rec (tm.initCfg w)) := by
  classical
  let tape : ℕ → FoldedRow k := fun _ => FoldedRow.blank k
  let q : FoldedPhase k Q R := .boot
  let a : FoldedAction k Q R :=
    ⟨.ready (some tm.q₀) rec.empty, FoldedRow.initial k, .right, .stay⟩
  have hstep := foldedAt_step tm rec accept w q 0 0 tape a rfl
  have ht : Function.update tape 0 (FoldedRow.initial k) = foldedTape (tm.initCfg w) := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [tape, FoldedRow.initial, foldedTape, Turing.MultiTapeNTM.initCfg]
    · simp [tape, FoldedRow.blank, foldedTape,
        Turing.MultiTapeNTM.initCfg, hn, Ne.symm hn]
  have hi : (M).initial = foldedAt q 0 0 tape := rfl
  have he : foldedAt a.state (min (a.inputMove.apply 0) (w.length + 1))
      (a.workMove.apply 0) (Function.update tape 0 a.write) =
      foldedBoundary rec (tm.initCfg w) := by
    have hmin : min 1 (w.length + 1) = 1 := by omega
    change foldedAt (.ready (some tm.q₀) rec.empty) (min 1 (w.length + 1)) 0
        (Function.update tape 0 (FoldedRow.initial k)) =
      foldedAt (.ready (some tm.q₀) rec.empty) (1 : Fin (w.length + 2)).val 0
        (foldedTape (tm.initCfg w))
    rw [hmin, Fin.val_one, ht]
  rw [← hi, he] at hstep
  exact .snoc (.single _ hS) hstep hS

end

end Agafonov.MatrixNormality.ClassifierMachine
