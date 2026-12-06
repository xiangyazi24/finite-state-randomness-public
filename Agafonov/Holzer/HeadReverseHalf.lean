module
public import Agafonov.Holzer.HeadLogspaceHeads
public import Agafonov.Holzer.HeadSpaceRound
public import Agafonov.Holzer.HeadStackPrograms
public import Agafonov.Holzer.HeadDigitPrograms
public import Agafonov.Holzer.HeadTapeActions
public import Agafonov.Holzer.HeadProgramNumbering
@[expose] public section

/-!
# Hartmanis' theorem, both halves

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Theorem 6: the log-space class
L equals the union of the 2DFA(k) languages, and NL the union of the 2NFA(k)
languages.  The forward half is `holzerHeadsToLogspace_holds`.  This module
discharges every premise of the reverse half: the work-tape stack identities of
one action, the agreement of the marked input with the machine's input
convention, and the arithmetic, round, acceptance and compiler results, and
assembles `holzerTheoremSix_holds`.
-/

namespace Agafonov.Holzer

/-- The marked input convention agrees with the machine's input reading. -/
theorem headInputRead_holds : HeadInputReadStatement := by
  intro w p
  obtain ⟨v, hv⟩ := p
  by_cases h0 : v = 0
  · subst h0
    simp [HolzerRead, headMarkInput, Logspace.readInput]
  · by_cases hr : v = w.length + 1
    · subst hr
      simp [HolzerRead, headMarkInput, Logspace.readInput]
    · obtain ⟨j, rfl⟩ : ∃ j, v = j + 1 := ⟨v - 1, by omega⟩
      have hj : j < w.length := by omega
      simp [HolzerRead, headMarkInput, Logspace.readInput, hj, hj.ne]

/-- The stack identities for one enabled action of a reachable
configuration, in the form used by the simulation round. -/
theorem headStackAction_holds : HeadStackActionStatement := by
  intro M g s C w t z a hr hz hblank hy ha y
  cases hm : a.workMove with
  | stay =>
      have hs : a.workMove = .stay ∨ (a.workMove = .left ∧ z.workHead = 0) :=
        Or.inl hm
      exact ⟨(headTapeMoveStay C w s z a hs).1, (headTapeMoveStay C w s z a hs).2,
        headTapeStaySymbol w z a hs⟩
  | right =>
      have hh : (M.execute w z a).workHead = z.workHead + 1 := by
        change a.workMove.apply z.workHead = z.workHead + 1
        simp [hm, Logspace.Move.apply]
      have hb : z.workHead + 1 < s := by
        rw [hh] at hy
        exact hy
      obtain ⟨h1, h2, h3⟩ := headTapeMoveRight C w s z a hm hb
      refine ⟨h1, h2, ?_⟩
      change (C.encode ((M.execute w z a).tape (M.execute w z a).workHead)).val = _
      rw [hh, headTapeWriteAway w z a _ (by omega)]
      exact h3
  | left =>
      by_cases hp : z.workHead = 0
      · have hs : a.workMove = .stay ∨ (a.workMove = .left ∧ z.workHead = 0) :=
          Or.inr ⟨hm, hp⟩
        rw [ite_eq_left hp]
        exact ⟨(headTapeMoveStay C w s z a hs).1, (headTapeMoveStay C w s z a hs).2,
          headTapeStaySymbol w z a hs⟩
      · have hh : (M.execute w z a).workHead = z.workHead - 1 := by
          change a.workMove.apply z.workHead = z.workHead - 1
          simp [hm, Logspace.Move.apply]
        rw [ite_eq_right hp]
        obtain ⟨h1, h2, h3⟩ := headTapeMoveLeft C w s z a hm (by omega) hz
        refine ⟨h1, h2, ?_⟩
        change (C.encode ((M.execute w z a).tape (M.execute w z a).workHead)).val = _
        rw [hh, headTapeWriteAway w z a _ (by omega)]
        exact h3

/-- Guarded register transfer, from the proved digit operations. -/
theorem headTransfer_holds : HeadTransferStatement :=
  headTransfer_of_digitOps headDigitOps_holds

/-- Push and pop on base-`g` stacks, from the proved digit operations. -/
theorem headStackOps_holds : HeadStackOpsStatement :=
  headStackOps_of_digitOps headDigitOps_holds

/-- One simulation round of the log-space machine. -/
theorem headRound_holds : HeadRoundStatement :=
  headRound_of_ops headDigitOps_holds headStackOps_holds headInputMove_holds
    headStackAction_holds headInputRead_holds headReachableSupport_holds
    headRepresentable_holds

/-- The simulation program of a log-space machine. -/
theorem headSpaceProgram_holds : HeadSpaceProgramStatement :=
  headSpaceProgram_of_round headRound_holds headAlphabet_holds headLayout_holds
    headRepresentable_holds

/-- Holzer, Theorem 6, reverse half: log space is contained in the head classes. -/
theorem holzerLogspaceToHeads_holds : HolzerLogspaceToHeadsStatement :=
  holzerLogspaceToHeads_of_supplier
    (headLogspaceSupplier_of_compile headSpaceProgram_holds headCompile_holds
      headCompiledAccept_holds)

/-- Holzer, Theorem 6 (Hartmanis): L is the union of the 2DFA(k) languages and
NL the union of the 2NFA(k) languages. -/
theorem holzerTheoremSix_holds : HolzerTheoremSixStatement :=
  holzerTheoremSix_of_halves holzerHeadsToLogspace_holds holzerLogspaceToHeads_holds

end Agafonov.Holzer
