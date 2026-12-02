import Agafonov.MatrixNormality.T36ETRDefectPoly
import Agafonov.MatrixNormality.T36ETRFold
import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.T36PolynomialConditions

/-!
# Computable finite defect formulas for Theorem 36

Case 1 of Bienvenu--Cifuentes--Gimbert, Theorem 36
(arXiv:2604.12457v1, pp. 33--35), is a finite
disjunction of strict positive defects. Case 2 is the
conjunction that all short-word defects vanish. Both
formulas use executable expression-tree arithmetic.
-/

namespace Agafonov

/-- Case 1 tests whether some short-word defect is positive,
represented as a strictly negative negated defect. -/
def t36CaseOneDefectFormula {q m : ℕ}
    (W : List (Fin q) → Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m))) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36OrList ((t36DefectPairList (q := q) (m := m)).map fun p =>
    T36ETRFormula.ltZero
      (T36Poly.neg (t36DefectPoly (W p.1.1) p.2)))

/-- Case 2 tests whether every short-word defect vanishes. -/
def t36CaseTwoDefectFormula {q m : ℕ}
    (W : List (Fin q) → Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m))) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AndList ((t36DefectPairList (q := q) (m := m)).map fun p =>
    T36ETRFormula.eqZero (t36DefectPoly (W p.1.1) p.2))

/-- The Case 1 formula is equivalent to the finite existential
positive-defect predicate under the decoded assignments. -/
theorem t36CaseOneDefectFormula_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (W : List (Fin q) → Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i)
    (hEntries : T36EntryVariableAssignment C v)
    (hW : ∀ w : List (Fin q),
      (W w).map (fun p => p.eval v) =
        wordMatrixList (decodeAlgebraicMatrixFamily C) w) :
    T36ETREval (t36CaseOneDefectFormula W) v ↔
      CaseOnePolynomialConditions (decodeAlgebraicMatrixFamily C) x := by
  unfold t36CaseOneDefectFormula
  rw [t36OrList_eval]
  constructor
  · rintro ⟨φ, hφ, hφeval⟩
    rcases List.mem_map.mp hφ with ⟨⟨w, a⟩, _hp, rfl⟩
    have hpoly :=
      t36DefectPolynomial_eval C w.1 v (W w.1) (hW w.1)
        x hx hEntries a
    change (T36Poly.neg (t36DefectPoly (W w.1) a)).eval v < 0
      at hφeval
    rw [t36PolyEval_neg, hpoly] at hφeval
    exact ⟨w, a, neg_lt_zero.mp hφeval⟩
  · rintro ⟨w, a, hpos⟩
    refine ⟨T36ETRFormula.ltZero
        (T36Poly.neg (t36DefectPoly (W w.1) a)), ?_, ?_⟩
    · apply List.mem_map.mpr
      exact ⟨(w, a), t36DefectPairList_contains w a, rfl⟩
    · change (T36Poly.neg (t36DefectPoly (W w.1) a)).eval v < 0
      rw [t36PolyEval_neg,
        t36DefectPolynomial_eval C w.1 v (W w.1) (hW w.1)
          x hx hEntries a]
      exact neg_lt_zero.mpr hpos

/-- The Case 2 formula is equivalent to vanishing of every
short-word defect under the decoded assignments. -/
theorem t36CaseTwoDefectFormula_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (W : List (Fin q) → Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i)
    (hEntries : T36EntryVariableAssignment C v)
    (hW : ∀ w : List (Fin q),
      (W w).map (fun p => p.eval v) =
        wordMatrixList (decodeAlgebraicMatrixFamily C) w) :
    T36ETREval (t36CaseTwoDefectFormula W) v ↔
      CaseTwoPolynomialConditions (decodeAlgebraicMatrixFamily C) x := by
  unfold t36CaseTwoDefectFormula
  rw [t36AndList_eval]
  constructor
  · intro hall w a
    have hmem :
        T36ETRFormula.eqZero (t36DefectPoly (W w.1) a) ∈
          (t36DefectPairList (q := q) (m := m)).map fun p =>
            T36ETRFormula.eqZero (t36DefectPoly (W p.1.1) p.2) := by
      apply List.mem_map.mpr
      exact ⟨(w, a), t36DefectPairList_contains w a, rfl⟩
    have hEval := hall _ hmem
    change (t36DefectPoly (W w.1) a).eval v = 0 at hEval
    rw [t36DefectPolynomial_eval C w.1 v (W w.1)
      (hW w.1) x hx hEntries a] at hEval
    exact hEval
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨⟨w, a⟩, _hp, rfl⟩
    change (t36DefectPoly (W w.1) a).eval v = 0
    rw [t36DefectPolynomial_eval C w.1 v (W w.1)
      (hW w.1) x hx hEntries a]
    exact h w a

end Agafonov

#print axioms Agafonov.t36CaseOneDefectFormula_eval
#print axioms Agafonov.t36CaseTwoDefectFormula_eval
