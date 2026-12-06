module
public import Agafonov.Holzer.AdviceDagInterpreter
public import Agafonov.Holzer.AdviceClassBasics
public import Agafonov.Holzer.HeadsToLogspace
@[expose] public section

/-! # Polynomial advice and two-head automata
Holzer (2002), Theorem 24, deterministic and nondeterministic forms. -/
namespace Agafonov.Holzer

/-- Polynomial-size DAG programs have polynomial advice for fixed
two-head automata (Holzer, Theorem 24). -/
theorem holzerAdviceBPToHeads_holds : HolzerAdviceBPToHeadsStatement :=
  holzerDagInterpreter_implies_adviceBPToHeads holzerDagInterpreter_holds

/-- The two polynomial-advice class equalities (Holzer, Theorem 24). -/
theorem HolzerTheoremTwentyFourStatement_holds : HolzerTheoremTwentyFourStatement := by
  constructor
  · apply Set.Subset.antisymm
    · exact holzerAdvicePoly_mono (holzerHeadsToLogspace_holds.1 2 (by decide))
    · exact (holzerAdviceLogspaceToBP_holds true).trans (holzerAdviceBPToHeads_holds true)
  · apply Set.Subset.antisymm
    · exact holzerAdvicePoly_mono (holzerHeadsToLogspace_holds.2 2 (by decide))
    · exact (holzerAdviceLogspaceToBP_holds false).trans (holzerAdviceBPToHeads_holds false)

end Agafonov.Holzer

