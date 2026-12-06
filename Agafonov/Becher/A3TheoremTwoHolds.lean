module
public import Agafonov.Becher.A3TheoremTwo
public import Agafonov.Becher.A3GreedyLoss
public import Agafonov.Becher.A3GreedyTransfer
public import Agafonov.Becher.A3Computable
public import Agafonov.Becher.A3PropositionFourteen
@[expose] public section

/-!
# Theorem 2 of Alvarez, Becher and Carton

The greedy construction, the computability of its digits and the
normality of the good-horizon pairs together give Theorem 2.
-/

namespace Agafonov.Becher.A3

/-- The greedy construction has scaled loss and cylinder transfer. -/
theorem greedyConstructionStatement_holds : greedyConstructionStatement :=
  greedyConstruction_of_lemmas GreedyScaledLossStatement_holds
    GreedyCylinderTransferStatement_holds

/-- Theorem 2 of Alvarez, Becher and Carton. -/
theorem theoremTwoStatement_holds : theoremTwoStatement :=
  theoremTwo_of_lemmas ComputedDigitsStatement_holds goodHorizonNormal_holds
    greedyConstructionStatement_holds

end Agafonov.Becher.A3
