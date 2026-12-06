module
public import Agafonov.MatrixNormality.ClassifierMachine.StationaryEntries
public import Agafonov.MatrixNormality.ClassifierMachine.ClassifierComposition
public import Agafonov.MatrixNormality.ClassifierMachine.ClassifierTransfer
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section

/-! # A deterministic bit-machine implementation of Theorem 36

The native support reachability machine and the real-feasibility machine
have polynomial-space certificates on all binary input strings. Their two
answer bits are recorded by the resource-preserving work-tape simulation.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open Turing.MultiTapeTM
open LeanCanny
open Agafonov.MatrixNormality.ClassifierQueries

/-- A global polynomial resource bound is also bounded by an exponential
whose exponent is a polynomial, with no exception for small inputs. -/
theorem polynomialSpace_exponential (s : ℕ → ℕ) (hs : Cslib.PolynomiallyBounded s) :
    ∃ p : Polynomial ℕ, ∀ n, s n ≤ 2 ^ p.eval n := by
  obtain ⟨c, d, h⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  let p := Polynomial.C c * (Polynomial.X + 1)^d
  refine ⟨p, fun n => ?_⟩
  have hp : s n ≤ p.eval n := by simpa [p] using h n
  exact hp.trans ((show p.eval n < 2 ^ p.eval n from Nat.lt_two_pow_self).le)

end Agafonov.MatrixNormality.ClassifierMachine

namespace Agafonov.MatrixNormality.ClassifierQueries

open Agafonov.MatrixNormality.ClassifierMachine
open Turing.MultiTapeTM
open LeanCanny

/-- The uniform fixed deterministic machine halts and uses exponential
polynomial work space on every input word, and returns the exact three
classifier flags on every certified encoding. -/
theorem T36MachineEXPSPACE_holds : T36MachineEXPSPACE := by
  have hsource := twoAnswerOutput_computable nativeStationaryQuery_mem_FP
  obtain ⟨time, space, hpoly, hcomp, _⟩ := hsource
  obtain ⟨p, hp⟩ := polynomialSpace_exponential space hpoly
  obtain ⟨k, Q, hQ, tm, htm⟩ := hcomp
  let : Finite Q := hQ
  refine t36Machine_of_twoAnswerMachine tm p ?_ ?_ ?_
  · intro w
    refine ⟨twoAnswerOutput nativeStationaryQuery w, ?_⟩
    simpa only [encBits_apply] using (htm w).1
  · intro w
    have hs : tm.RunsInSpace w (space w.length) := by
      simpa only [encBits_apply] using (htm w).2.2
    exact hs.mono (hp w.length)
  · intro q m I
    refine ⟨(t36ExactFlags I).caseTwo, ?_, (t36EncodedReduction I).2.2⟩
    have he := twoAnswerOutput_inputBits
      (query := nativeStationaryQuery) (fun J => nativeStationaryQuery_inputBits J) I
    rw [← he]
    simpa only [encBits_apply] using (htm (inputBits I)).1

end Agafonov.MatrixNormality.ClassifierQueries
