import Agafonov.MatrixNormality.T36ETRExistential
import Agafonov.MatrixNormality.T36CaseZeroTable

/-!
# Conditional decision interface restricted to existential real formulas

Theorem 36 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1, pp. 33--34) uses the existential
theory of the reals. The abstract oracle below is only
required to decide formulas certified to belong to that
fragment. It is not constructed here and no complexity bound is proved.
The Case 0 flag instead uses the executable sign-table test of
Theorem 36 (arXiv:2604.12457v1, pp. 33--35).
-/

namespace Agafonov

/-- An abstract correct solver for existential-positive closed
real formulas, in the sense used in Theorem 36. -/
structure T36ExistentialETROracle where
  /-- Decide a closed formula certified as existential-positive. -/
  decide : (φ : T36ETRFormula 0) →
    T36ETRExistentialPositive φ → Bool
  /-- Correctness on the restricted existential fragment. -/
  correct : ∀ (φ : T36ETRFormula 0)
      (h : T36ETRExistentialPositive φ),
    decide φ h = true ↔ T36ETRSatisfiable φ

/-- The three case flags of Theorem 36. Different flags may
hold together; this type asserts no exclusivity. -/
structure T36CaseFlags where
  /-- The finite support-automaton Case 0 test. -/
  caseZero : Bool
  /-- The positive-defect Case 1 test. -/
  caseOne : Bool
  /-- The zero-defect Case 2 test. -/
  caseTwo : Bool

/-- The finite Case 0 flag, computed from the certified sign tags
of the algebraic matrix family (Theorem 36, p. 33). -/
def t36CaseZeroBool {q m : ℕ}
    (I : T36InputCode q m) : Bool :=
  t36CaseZeroBoolOfTable (t36PositiveTable I.entries.entries)

/-- The table-based Case 0 test agrees with the finite
mathematical sentence of Theorem 36. -/
theorem t36CaseZeroBool_correct {q m : ℕ}
    (I : T36InputCode q m) :
    t36CaseZeroBool I = true ↔ T36CaseZeroSentence I :=
  t36CaseZeroBoolOfTable_sentence_correct I

/-- The Case 1 oracle invocation requires a fragment certificate. -/
def t36DecideCaseOne (O : T36ExistentialETROracle)
    (φ : T36ETRFormula 0)
    (hφ : T36ETRExistentialPositive φ) : Bool :=
  O.decide φ hφ

/-- The Case 1 oracle agrees with real satisfiability on the
existential fragment, as required by Theorem 36. -/
theorem t36DecideCaseOne_correct (O : T36ExistentialETROracle)
    (φ : T36ETRFormula 0)
    (hφ : T36ETRExistentialPositive φ) :
    t36DecideCaseOne O φ hφ = true ↔ T36ETRSatisfiable φ :=
  O.correct φ hφ

/-- The Case 2 oracle invocation requires a fragment certificate. -/
def t36DecideCaseTwo (O : T36ExistentialETROracle)
    (φ : T36ETRFormula 0)
    (hφ : T36ETRExistentialPositive φ) : Bool :=
  O.decide φ hφ

/-- The Case 2 oracle agrees with real satisfiability on the
existential fragment, as required by Theorem 36. -/
theorem t36DecideCaseTwo_correct (O : T36ExistentialETROracle)
    (φ : T36ETRFormula 0)
    (hφ : T36ETRExistentialPositive φ) :
    t36DecideCaseTwo O φ hφ = true ↔ T36ETRSatisfiable φ :=
  O.correct φ hφ

/-- Assemble the three flags with a computed Case 0 test and
both ETR calls restricted to certified existential sentences. -/
def t36DecideCases {q m : ℕ}
    (O : T36ExistentialETROracle) (I : T36InputCode q m)
    (φOne φTwo : T36ETRFormula 0)
    (hOne : T36ETRExistentialPositive φOne)
    (hTwo : T36ETRExistentialPositive φTwo) :
    T36CaseFlags :=
  ⟨t36CaseZeroBool I, t36DecideCaseOne O φOne hOne,
    t36DecideCaseTwo O φTwo hTwo⟩

/-- Conditional correctness of the three flags for supplied
existential-positive ETR sentences (Theorem 36). -/
theorem t36_decide_correct {q m : ℕ}
    (O : T36ExistentialETROracle) (I : T36InputCode q m)
    (φOne φTwo : T36ETRFormula 0)
    (hOne : T36ETRExistentialPositive φOne)
    (hTwo : T36ETRExistentialPositive φTwo) :
    ((t36DecideCases O I φOne φTwo hOne hTwo).caseZero =
        true ↔ T36CaseZeroSentence I) ∧
    ((t36DecideCases O I φOne φTwo hOne hTwo).caseOne =
        true ↔ T36ETRSatisfiable φOne) ∧
    ((t36DecideCases O I φOne φTwo hOne hTwo).caseTwo =
        true ↔ T36ETRSatisfiable φTwo) := by
  exact ⟨t36CaseZeroBool_correct I,
    t36DecideCaseOne_correct O φOne hOne,
    t36DecideCaseTwo_correct O φTwo hTwo⟩

end Agafonov

#print axioms Agafonov.t36CaseZeroBool_correct
#print axioms Agafonov.t36DecideCaseOne_correct
#print axioms Agafonov.t36DecideCaseTwo_correct
#print axioms Agafonov.t36_decide_correct
