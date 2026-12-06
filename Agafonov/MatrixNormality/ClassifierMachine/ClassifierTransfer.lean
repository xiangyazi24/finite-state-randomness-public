module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedTransfer
public import Agafonov.MatrixNormality.ClassifierQueries.ClassifierInput
public import Agafonov.MatrixNormality.ClassifierQueries.MachineStatement
@[expose] public section

/-!
# The finite-output machine interface for Theorem 36

A source machine needs to return only the two bits deciding the support
test and the stationary feasibility query. Their finite recording and
the resource-preserving work-tape simulation produce the complete
three-flag terminal-state output.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM)
open ClassifierQueries

/-- The last two emitted bits, padded with false at the beginning. -/
def twoBitRecorder : OutputRecorder (Bool × Bool) :=
  ⟨(false, false), fun p b => (p.2, b)⟩

/-- Recording the two answer bits recovers the ordered pair. -/
theorem twoBitRecorder_record (a b : Bool) :
    twoBitRecorder.record [a, b] = (a, b) := rfl

/-- A source exponential space bound absorbs the single-cell overhead
of the folded physical machine. -/
theorem foldedExponential_le (p : Polynomial ℕ) (n : ℕ) :
    2 ^ p.eval n + 1 ≤ 2 ^ (p + 1).eval n := by
  rw [Polynomial.eval_add, Polynomial.eval_one, pow_succ]
  have hp := Nat.two_pow_pos (p.eval n)
  omega

/-- A native two-answer implementation of the classifier on all bit
strings suffices for the frozen three-flag machine theorem. The source
machine premise is a concrete finite-control machine, not a bound on a
mathematical function's returned data. -/
theorem t36Machine_of_twoAnswerMachine {k : ℕ} {Q : Type} [Finite Q]
    (tm : MultiTapeTM k Bool Q) (p : Polynomial ℕ)
    (hhalt : ∀ w, ∃ out, tm.Computes w out)
    (hspace : ∀ w, tm.RunsInSpace w (2 ^ p.eval w.length))
    (hanswer : ∀ (q m : ℕ) (I : T36InputCode q m), ∃ station : Bool,
      tm.Computes (inputBits I) [(t36ExactFlags I).caseZero, station] ∧
      (station = true ↔ stationaryQueryBits I ∈ Canny.ETR.language)) :
    T36MachineEXPSPACE := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let recorder := twoBitRecorder
  let accept : Bool × Bool → Bool := fun _ => true
  let M := foldedMachine tm recorder accept
  let output : M.Q → T36CaseFlags := fun state =>
    let bits := foldedOutput (k := k) (Q := Q) recorder.empty state
    flagsOfAnswers bits.1 bits.2
  refine ⟨M, output, p + 1, foldedMachine_deterministic tm recorder accept, ?_, ?_⟩
  · intro w
    obtain ⟨out, h⟩ := hhalt w
    obtain ⟨hh, hs, _⟩ := foldedMachine_computes tm recorder accept w out _ h (hspace w)
    refine ⟨hh, fun n c hc => ?_⟩
    exact (hs n c hc).trans_le (foldedExponential_le p w.length)
  · intro q m I
    obtain ⟨station, hs, hc⟩ := hanswer q m I
    obtain ⟨_, _, t, c, ht, hterm, ho⟩ :=
      foldedMachine_computes tm recorder accept (inputBits I)
        [(t36ExactFlags I).caseZero, station] _ hs (hspace (inputBits I))
    refine ⟨t, c, ht, hterm, ?_⟩
    change flagsOfAnswers (foldedOutput (k := k) (Q := Q) recorder.empty c.state).1
      (foldedOutput (k := k) (Q := Q) recorder.empty c.state).2 = t36ExactFlags I
    have hbits : foldedOutput (k := k) (Q := Q) recorder.empty c.state = ((t36ExactFlags I).caseZero, station) :=
      ho.trans (twoBitRecorder_record _ _)
    rw [hbits]
    simpa only [caseZeroViaMasks_correct I] using flagsOfAnswers_correct I hc

end Agafonov.MatrixNormality.ClassifierMachine
