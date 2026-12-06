module
public import Agafonov.MatrixNormality.ClassifierMachine.SupportSemantics
public import Agafonov.MatrixNormality.ClassifierQueries.ClassifierInput
public import LeanCanny.ETR.CoercivePSPACE
@[expose] public section

/-! # Composition of the support and real-feasibility machines -/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny Turing.MultiTapeTM
open Agafonov.MatrixNormality.ClassifierQueries

/-- The real-feasibility flag of the endpoint machine, following an input query writer. -/
noncomputable def stationaryDecision (query : List Bool → List Bool) (bits : List Bool) : Bool :=
  @decide (query bits ∈ LeanCanny.ETR.language) (Classical.propDecidable _)

/-- Actual machine composition with the upstream native Canny decider. -/
theorem stationaryDecision_computable {query : List Bool → List Bool} (hq : query ∈ FP) :
    ComputableInPolySpace (stationaryDecision query) encBits encBool :=
  (LeanCanny.Computation.SpaceDecider.ofPSPACE LeanCanny.ETR.etr_mem_PSPACE).computable.comp
    (.of_tidyPolyTime (FP.computable hq))

/-- Convert the typed pair to two literal answer bits, with no pair delimiters. -/
def twoAnswerBits (p : Bool × Bool) : List Bool := [p.1, p.2]

theorem twoAnswerBits_computable :
    ComputableTidilyInPolyTime twoAnswerBits (encPair encBool encBool) encBits :=
  ComputableTidilyInPolyTime.of_finite _

/-- The two decision machines followed by the finite raw-bit output writer. -/
noncomputable def twoAnswerOutput (query : List Bool → List Bool) (bits : List Bool) : List Bool :=
  twoAnswerBits (supportReachable bits, stationaryDecision query bits)

theorem twoAnswerOutput_computable {query : List Bool → List Bool} (hq : query ∈ FP) :
    ComputableInPolySpace (twoAnswerOutput query) encBits encBits :=
  (ComputableInPolySpace.of_tidyPolyTime twoAnswerBits_computable).comp
    (supportReachable_computable.prod (stationaryDecision_computable hq))

theorem twoAnswerOutput_inputBits {query : List Bool → List Bool}
    (hQuery : ∀ {q m : ℕ} (I : T36InputCode q m),
      query (inputBits I) ∈ LeanCanny.ETR.language ↔
        stationaryQueryBits I ∈ Canny.ETR.language)
    {q m : ℕ} (I : T36InputCode q m) :
    twoAnswerOutput query (inputBits I) =
      [(t36ExactFlags I).caseZero, (t36ExactFlags I).caseTwo] := by
  have hs : stationaryDecision query (inputBits I) = (t36ExactFlags I).caseTwo := by
    apply Bool.eq_iff_iff.mpr
    exact (@decide_eq_true_iff (query (inputBits I) ∈ LeanCanny.ETR.language)
      (Classical.propDecidable _)).trans
        ((hQuery I).trans (t36EncodedReduction I).2.2.symm)
  simp only [twoAnswerOutput, twoAnswerBits, supportReachable_inputBits, hs]

end Agafonov.MatrixNormality.ClassifierMachine
