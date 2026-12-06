module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedWrite

@[expose] public section

/-!
# Resource-preserving simulation of deterministic multi-tape machines

The folded simulator records the required finite output, simulates source
actions one at a time and charges all intermediate physical scans. The
source visited-cell bound yields a target work-head bound of one plus the
source bound; this estimate is valid for every physical run, not just the
selected simulated endpoint.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)

section
variable {k : ℕ} {Q R : Type} [Fintype Q] [Fintype R]
variable (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R) (accept : R → Bool)
local notation "M" => foldedMachine tm rec accept

/-- One live source step lifts to a bounded physical computation segment.
The hypotheses bound both the old and new source work-head positions. -/
theorem foldedLiveStep {w : List Bool} (c : Cfg k Bool Q w) (q : Q)
    (hc : c.state = some q) (S : ℕ) (hS : 0 < S)
    (hb : ∀ i, (c.workTapePos i).natAbs < S)
    (hb' : ∀ i, ((tm.step c).workTapePos i).natAbs < S) :
    BoundedSegment M w S (foldedBoundary rec c) (foldedBoundary rec (tm.step c)) := by
  let out := rec.record c.output
  let phase : FoldedPhase k Q R := .ready (some q) out
  let readPhase : FoldedPhase k Q R := .seekRead q out 0 (fun _ => none)
  have hp : c.inputPos.val ≤ w.length + 1 := by have := c.inputPos.isLt; omega
  have he : foldedBoundary rec c =
      foldedAt phase c.inputPos.val 0 (foldedTape c) := by
    simp [foldedBoundary, foldedAt, phase, hc, out]
  have hentry := foldedAt_scanStep tm rec accept w phase readPhase c.inputPos.val 0
    (foldedTape c) .stay hp rfl
  have hreads := foldedReadAll tm rec accept c q out S hS hb
  let a := tm.tr q c.inputSymbol c.workTapeSymbols
  have hstep : tm.step c = a.apply c := tm.step_of_state hc
  have hwrites := foldedWriteAll tm rec accept c q S hS a rfl hb (by
    rw [← hstep]
    exact hb')
  rw [he, hstep]
  exact ((BoundedSegment.snoc (.single _ hS) hentry hS).trans hreads).trans hwrites

/-- The folded boundary of every source iterate is reachable along a
physical path staying within the charged work-space bound. -/
theorem foldedRunSegment (w : List Bool) (s t : ℕ) (hs : tm.RunsInSpace w s) :
    BoundedSegment M w (s + 1) (M).initial
      (foldedBoundary rec (tm.runFrom (tm.initCfg w) t)) := by
  induction t with
  | zero => exact foldedBoot tm rec accept w (s + 1) (by omega)
  | succ t ih =>
    have he : tm.runFrom (tm.initCfg w) (t + 1) =
        tm.step (tm.runFrom (tm.initCfg w) t) := by
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    rw [he]
    let c := tm.runFrom (tm.initCfg w) t
    have hb (i : Fin k) : (c.workTapePos i).natAbs < s + 1 := by
      have h := (sourceStorage_fitsIn tm w s hs t).pos_le i
      exact Nat.lt_succ_of_le h
    have hb' (i : Fin k) : ((tm.step c).workTapePos i).natAbs < s + 1 := by
      have h := (sourceStorage_fitsIn tm w s hs (t + 1)).pos_le i
      rw [he] at h
      exact Nat.lt_succ_of_le h
    cases hc : c.state with
    | none =>
      rw [tm.step_of_halt hc]
      exact ih
    | some q =>
      exact ih.trans (foldedLiveStep tm rec accept c q hc (s + 1) (by omega) hb hb')

/-- The output is read from the finite control at a halted boundary. -/
def foldedOutput (default : R) : FoldedPhase k Q R → R
  | .ready none out => out
  | _ => default

/-- Transfer of halting, every-prefix work-space and recorded terminal
output from a source computation. -/
theorem foldedMachine_computes (w out : List Bool) (s : ℕ)
    (hc : tm.Computes w out) (hs : tm.RunsInSpace w s) :
    (M).HaltsOn w ∧ (M).UsesSpace w (s + 1) ∧
      ∃ t c, (M).Run w t c ∧ (M).Terminal w c ∧
        foldedOutput rec.empty c.state = rec.record out := by
  obtain ⟨u, hhalt, hout⟩ := hc
  let c := tm.runFrom (tm.initCfg w) u
  have h := foldedRunSegment tm rec accept w s u hs
  have hterm := foldedBoundary_terminal tm rec accept c hhalt
  obtain ⟨hhalts, hspace, t, ht⟩ :=
    h.halts_space (foldedMachine_deterministic tm rec accept) hterm
  refine ⟨hhalts, hspace, t, foldedBoundary rec c, ht, hterm, ?_⟩
  change foldedOutput rec.empty (.ready c.state (rec.record c.output)) = rec.record out
  have hh : c.state = none := hhalt
  have ho : c.output = out := hout
  simp only [hh, ho, foldedOutput]

end

/-- A source machine computing a finite-valued answer on every bit
string gives one target machine with the same recorded answers and
a one-cell additive work-space overhead. An unbounded write-only output
is never stored in the target; only its finite recording is transferred. -/
theorem foldedTransfer {k : ℕ} {Q R : Type} [Finite Q] [Fintype R]
    (tm : MultiTapeTM k Bool Q) (rec : OutputRecorder R)
    (accept : R → Bool) (f : List Bool → R) (s : ℕ → ℕ)
    (h : ∀ w, ∃ out, tm.Computes w out ∧ tm.RunsInSpace w (s w.length) ∧ rec.record out = f w) :
    ∃ (M : Machine) (output : M.Q → R),
      M.Deterministic ∧
      ∀ w, M.HaltsOn w ∧ M.UsesSpace w (s w.length + 1) ∧
        ∃ t c, M.Run w t c ∧ M.Terminal w c ∧ output c.state = f w := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  refine ⟨foldedMachine tm rec accept, foldedOutput rec.empty,
    foldedMachine_deterministic tm rec accept, fun w => ?_⟩
  obtain ⟨out, hc, hs, he⟩ := h w
  obtain ⟨hh, hb, t, c, ht, hterm, ho⟩ :=
    foldedMachine_computes tm rec accept w out (s w.length) hc hs
  exact ⟨hh, hb, t, c, ht, hterm, ho.trans he⟩

end Agafonov.MatrixNormality.ClassifierMachine
