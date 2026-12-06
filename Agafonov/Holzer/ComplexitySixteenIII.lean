module
public import Agafonov.Holzer.ComplexityCorollaries
public import Agafonov.Holzer.AdviceClosure
public import Agafonov.Holzer.AdviceHeadCharacterization
@[expose] public section

/-!
# Corollary 16, third part, without the matrix-encoded premise

Holzer, Corollary 16: if the one-way two-head nondeterministic languages lie in the
union of the nonuniform deterministic head classes, then `L/poly = NL/poly`.  The frozen
statement `HolzerCorollarySixteenStatement` assumes that the adjacency-matrix encoding of
accessibility is in `1NFA(2)`.  Here the implication is proved from Lemma 7 (through
Corollary 25) with no such premise.
-/

namespace Agafonov.Holzer

open Logspace

/-- Holzer, Corollary 16, (iii) implies (i), unconditionally. -/
theorem holzerCorollarySixteen_iii_implies_i
    (hsub : HolzerUniformClass Bool 2 false true ⊆
      {L : Set (List Bool) | ∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuClass Bool k true false}) :
    HolzerPolySizeBPClass true = HolzerPolySizeBPClass false := by
  have hA : HolzerUniformClass Bool 2 false true ⊆
      HolzerAdvicePoly (HolzerUniformClass Bool 2 true false) := fun G hG =>
    holzerAdviceBPToHeads_holds true
      ((HolzerTheoremThirteenStatement_holds true G).2 (hsub hG))
  have h25 := holzerCorollaryTwentyFive_holds.2 hA
  have hth := HolzerTheoremTwentyFourStatement_holds
  have hbp := holzerAdviceLogspaceToBP_holds true
  simp only [ite_true] at hbp
  apply Set.Subset.antisymm holzerPolySize_det_subset
  intro L hL
  have h1 := holzerAdviceBPToHeads_holds false hL
  rw [hth.2] at h1
  rw [← h25] at h1
  exact hbp h1


end Agafonov.Holzer
