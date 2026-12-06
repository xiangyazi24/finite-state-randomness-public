module
public import Agafonov.Becher.A3TheoremOne
public import Agafonov.Becher.A3SerialRecode
public import Agafonov.Becher.A3RowClock
public import Agafonov.Becher.A3Records
public import Agafonov.Becher.A3RecordsBound
public import Agafonov.Becher.A3Defect
public import Agafonov.Becher.A3PathLaw
public import Agafonov.Becher.A3LineFair
@[expose] public section

/-!
# Theorem 1 of Alvarez, Becher and Carton, unconditionally

Every premise of `theoremOne_of_lemmas` is now a proved statement.
-/

namespace Agafonov.Becher.A3

/-- Theorem 1. -/
theorem theoremOneStatement_holds : theoremOneStatement :=
  theoremOne_of_lemmas commonSerialRatioStatement_holds
    stateEdgeFairStatement_holds ImbalanceCodingStatement_holds
    BalancedCodingStatement_holds AlignedPathLawStatement_holds
    ProductiveSelectionDefectStatement_holds EmissionBalanceStatement_holds

end Agafonov.Becher.A3
