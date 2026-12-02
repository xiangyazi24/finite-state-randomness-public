import Agafonov.Holzer.ComplexitySixteenIII
import Agafonov.Holzer.SubsetSimulation

/-!
# Nonuniform comparisons with polynomial advice

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, Theorem 13 and Corollaries 15 and 16. The advice classes
use a literal prefix depending only on the unadvised input length.
-/

namespace Agafonov.Holzer

open Logspace

/-- The two advice classes in Theorem 13. -/
def HolzerSpaceAdvice (det : Bool) : HolzerBinaryClass :=
  HolzerAdvicePoly (if det then LogspaceL else LogspaceNL)

/-- Theorem 13 with the polynomial-advice formulation of logarithmic space. -/
def HolzerAdviceTheoremThirteenStatement : Prop :=
  ∀ det, HolzerSpaceAdvice det =
    {L | ∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuClass Bool k det false}

/-- Polynomial-size branching programs are equivalent to the advice classes in Theorem 13. -/
theorem holzerPolySize_eq_spaceAdvice (det : Bool) :
    HolzerPolySizeBPClass det = HolzerSpaceAdvice det := by
  apply Set.Subset.antisymm
  · intro L hL
    cases det
    · have h := holzerAdviceBPToHeads_holds false hL
      rw [HolzerTheoremTwentyFourStatement_holds.2] at h
      exact h
    · have h := holzerAdviceBPToHeads_holds true hL
      rw [HolzerTheoremTwentyFourStatement_holds.1] at h
      exact h
  · exact holzerAdviceLogspaceToBP_holds det

/-- Theorem 13 in its polynomial-advice form. -/
theorem holzerAdviceTheoremThirteen_holds : HolzerAdviceTheoremThirteenStatement := by
  intro det
  rw [← holzerPolySize_eq_spaceAdvice det]
  exact Set.ext (HolzerTheoremThirteenStatement_holds det)

/-- Corollary 15 with the advice classes and Definition 1 at defined times. -/
def HolzerAdviceCorollaryFifteenStatement : Prop :=
  ∀ det, HolzerNCOneClass = HolzerSpaceAdvice det ↔
    HolzerNuClass Bool 1 det false ⊆ HolzerNuDiClass Bool 1 true false .definedTime

/-- Corollary 15 with its deterministic target in both equivalences. -/
theorem holzerAdviceCorollaryFifteen_holds : HolzerAdviceCorollaryFifteenStatement := by
  intro det
  rw [← holzerPolySize_eq_spaceAdvice det]
  have h := HolzerCorollaryFifteenStatement_holds det .definedTime
  cases det
  · have htarget := (HolzerCorollaryFourStatement_holds Bool inferInstance
      inferInstance 1 Nat.one_pos .definedTime false).2
    rw [htarget]
    exact h
  · exact h

/-- All three conditions of Corollary 16 with the literal advice classes. -/
def HolzerAdviceCorollarySixteenStatement : Prop :=
  let deterministic : HolzerBinaryClass :=
    {L | ∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuClass Bool k true false}
  (HolzerSpaceAdvice true = HolzerSpaceAdvice false ↔
    HolzerNuClass Bool 1 false false ⊆ deterministic) ∧
  (HolzerSpaceAdvice true = HolzerSpaceAdvice false ↔
    HolzerUniformClass Bool 2 false true ⊆ deterministic)

/-- Corollary 16 follows from its two inclusion arguments and Theorem 13. -/
theorem holzerAdviceCorollarySixteen_holds : HolzerAdviceCorollarySixteenStatement := by
  unfold HolzerAdviceCorollarySixteenStatement
  rw [← holzerPolySize_eq_spaceAdvice true, ← holzerPolySize_eq_spaceAdvice false]
  exact ⟨HolzerCorollarySixteenStatement_holds.1,
    HolzerCorollarySixteenStatement_holds.2.1,
    holzerCorollarySixteen_iii_implies_i⟩

#print axioms holzerPolySize_eq_spaceAdvice
#print axioms holzerAdviceTheoremThirteen_holds
#print axioms holzerAdviceCorollaryFifteen_holds
#print axioms holzerAdviceCorollarySixteen_holds

end Agafonov.Holzer
