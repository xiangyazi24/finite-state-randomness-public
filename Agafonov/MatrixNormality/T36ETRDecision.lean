import Agafonov.MatrixNormality.T36ETRDecisionInterface
import Agafonov.MatrixNormality.T36ETRExistentialSentences
import Agafonov.MatrixNormality.T36ETRSentence

/-!
# Conditional Theorem 36 decision correctness in the existential fragment

Theorem 36 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1, pp. 33--34) reduces the case
classification to finite support tests and existential-real
sentences. The support table, Case 0 flag, bottom-component
certificate, pair enumeration, and pair clauses are ordinary
computable definitions reading the certified algebraic sign tags.
Finite formula assembly is now an ordinary computable definition:
polynomial constraints are expression trees and support clauses
are computed from certified sign tables. The existential-positive
oracle remains abstract, with correctness assumed on the certified
fragment. No oracle is constructed and no PSPACE or EXPSPACE bound
is proved.
-/

namespace Agafonov

/-- Under a correct existential-real oracle the generated
Case 0, Case 1 and Case 2 flags agree with their finite
mathematical specifications (Theorem 36). -/
theorem t36_decision_correct {q m : ℕ}
    (O : T36ExistentialETROracle) (I : T36InputCode q m) :
    ((t36DecideCases O I (t36CaseOneETR I) (t36CaseTwoETR I)
        (t36CaseOneETR_existentialPositive I)
        (t36CaseTwoETR_existentialPositive I)).caseZero =
          true ↔ T36CaseZeroSentence I) ∧
    ((t36DecideCases O I (t36CaseOneETR I) (t36CaseTwoETR I)
        (t36CaseOneETR_existentialPositive I)
        (t36CaseTwoETR_existentialPositive I)).caseOne =
          true ↔ T36CaseOneSentence I) ∧
    ((t36DecideCases O I (t36CaseOneETR I) (t36CaseTwoETR I)
        (t36CaseOneETR_existentialPositive I)
        (t36CaseTwoETR_existentialPositive I)).caseTwo =
          true ↔ T36CaseTwoSentence I) := by
  obtain ⟨hZero, hOne, hTwo⟩ :=
    t36_decide_correct O I (t36CaseOneETR I) (t36CaseTwoETR I)
      (t36CaseOneETR_existentialPositive I)
      (t36CaseTwoETR_existentialPositive I)
  exact ⟨hZero, hOne.trans (t36_caseOne_etr_correct I),
    hTwo.trans (t36_caseTwo_etr_correct I)⟩


/-- Assemble the complete computable Theorem 36 frontend from the
support-table test and the two existential-positive ETR sentences. -/
def t36DecisionFrontend {q m : ℕ}
    (O : T36ExistentialETROracle) (I : T36InputCode q m) :
    T36CaseFlags :=
  t36DecideCases O I
    (t36CaseOneETR I) (t36CaseTwoETR I)
    (t36CaseOneETR_existentialPositive I)
    (t36CaseTwoETR_existentialPositive I)

/-- Relative to a correct existential-positive oracle, the
computable frontend agrees with all three finite cases
in Theorem 36. -/
theorem t36DecisionFrontend_correct {q m : ℕ}
    (O : T36ExistentialETROracle) (I : T36InputCode q m) :
    ((t36DecisionFrontend O I).caseZero = true ↔
      T36CaseZeroSentence I) ∧
    ((t36DecisionFrontend O I).caseOne = true ↔
      T36CaseOneSentence I) ∧
    ((t36DecisionFrontend O I).caseTwo = true ↔
      T36CaseTwoSentence I) := by
  exact t36_decision_correct O I

end Agafonov

#print axioms Agafonov.t36_decision_correct
#print axioms Agafonov.t36DecisionFrontend_correct
