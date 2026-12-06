module
public import Agafonov.Holzer.AdviceTheoremTwentySix
public import Agafonov.Holzer.AdviceTheoremTwentyFour
@[expose] public section

/-!
# Petersen, Theorem 1 (collapse form) and Corollary 1

H. Petersen, *The head hierarchy for oblivious finite automata with
polynomial advice collapses*, MFCS 1998, §3.

Theorem 1: `⋃ₖ DiDFA(k)/poly = DiDFA(5)/poly`.
Corollary 1: `L/poly = ⋃ₖ DiDFA(k)/poly` iff `DFA(2)/poly = DiDFA(5)/poly`.
Both follow from the proved Holzer Theorems 24 and 26.
-/

namespace Agafonov.Holzer

open Logspace

/-- Petersen, Theorem 1: the union of the advice classes of the
data-independent deterministic head classes equals the fifth level. -/
theorem petersenTheoremOne_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    {A | ∃ k : ℕ, 0 < k ∧
        A ∈ HolzerAdvicePoly (HolzerUniformDiClass Bool k true false mode)} =
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode) := by
  obtain ⟨_, h1, h2⟩ := holzerTheoremTwentySix_holds mode hm
  exact h1.symm.trans h2

/-- Petersen, Corollary 1. -/
theorem petersenCorollaryOne_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    (HolzerAdvicePoly LogspaceL =
        {A | ∃ k : ℕ, 0 < k ∧
          A ∈ HolzerAdvicePoly (HolzerUniformDiClass Bool k true false mode)}) ↔
      (HolzerAdvicePoly (HolzerUniformClass Bool 2 true false) =
        HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)) := by
  rw [petersenTheoremOne_holds mode hm,
    (HolzerTheoremTwentyFourStatement_holds).1]

end Agafonov.Holzer
