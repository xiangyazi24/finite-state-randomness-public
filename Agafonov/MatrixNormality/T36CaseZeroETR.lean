module
public import Agafonov.MatrixNormality.T36ETRSyntax
public import Agafonov.MatrixNormality.T36ETRFold
public import Agafonov.MatrixNormality.T36CaseZeroTable
@[expose] public section

/-!
# Computable constant formula for Case 0 of Theorem 36

Theorem 36 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1, pp. 33--35) reduces Case 0 to a finite
support-automaton test. The certified algebraic sign table makes
that test executable. Its result is represented by one closed
quantifier-free true or false formula, without classical enumeration.
-/

namespace Agafonov

/-- The Case 0 formula is the constant determined by its computable
support-table Boolean. -/
def t36CaseZeroETR {q m : ℕ}
    (I : T36InputCode q m) : T36ETRFormula 0 :=
  if t36CaseZeroBoolOfTable (t36PositiveTable I.entries.entries) = true then
    t36ConstTrue 0
  else
    t36ConstFalse 0

/-- The computed constant formula is satisfiable exactly when the
finite Case 0 sentence of Theorem 36 holds. -/
theorem t36_caseZero_etr_correct {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRSatisfiable (t36CaseZeroETR I) ↔
      T36CaseZeroSentence I := by
  change T36ETREval
    (if t36CaseZeroBoolOfTable
        (t36PositiveTable I.entries.entries) = true then
      t36ConstTrue 0
    else
      t36ConstFalse 0) (Fin.elim0) ↔ T36CaseZeroSentence I
  by_cases h :
      t36CaseZeroBoolOfTable
        (t36PositiveTable I.entries.entries) = true
  · rw [ite_eq_left h]
    constructor
    · intro _hEval
      exact (t36CaseZeroBoolOfTable_sentence_correct I).mp h
    · intro _hCase
      exact t36ConstTrue_eval Fin.elim0
  · rw [ite_eq_right h]
    constructor
    · intro hEval
      exact False.elim ((t36ConstFalse_eval Fin.elim0) hEval)
    · intro hCase
      exact False.elim
        (h ((t36CaseZeroBoolOfTable_sentence_correct I).mpr hCase))

end Agafonov
