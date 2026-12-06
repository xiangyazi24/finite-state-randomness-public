module
public import Agafonov.MatrixNormality.ClassifierMachine.StationaryWriters
public import Agafonov.MatrixNormality.ClassifierMachine.InputShape
public import Agafonov.MatrixNormality.T36StationaryETR
@[expose] public section

/-! # Polynomial-time stationary linear-algebra clauses

The five dimension-generated families use the exact indexing of the original
stationary sentence. Integer coefficients suffice for these clauses. The
native range sums may associate additions differently, but their real
evaluation agrees with the defining finite sums.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.ETR LeanCanny.Encoding.Brackets
open Agafonov.MatrixNormality.ClassifierQueries
open NatWriter TermWriter FormulaWriter
open scoped BigOperators

@[simp] theorem natWriter_const_value (n : ℕ) (z : Word) :
    (NatWriter.constant n).value z = n := rfl
@[simp] theorem natWriter_add_value (a b : NatWriter) (z : Word) :
    (a+b).value z = a.value z + b.value z := rfl
@[simp] theorem natWriter_mul_value (a b : NatWriter) (z : Word) :
    (a*b).value z = a.value z * b.value z := rfl

def stationaryEntryIndexWriter (depth : ℕ) (a i j : NatWriter) : NatWriter :=
  let m := dimensions depth
  a * (m * m) + i * m + j

def stationaryOriginalBlockWriter (depth : ℕ) : NatWriter :=
  letters depth * dimensions depth * dimensions depth + dimensions depth + NatWriter.constant 1

/-- Original matrix-entry coordinates. -/
def matrixEntry (depth : ℕ) (a i j : NatWriter) : TermWriter :=
  TermWriter.var (stationaryEntryIndexWriter depth a i j)

/-- Stationary row coordinates. -/
def rowCoordinate (depth : ℕ) (i : NatWriter) : TermWriter :=
  TermWriter.var (stationaryOriginalBlockWriter depth + i)

/-- Spanning matrix coordinates. -/
def spanningCoordinate (depth : ℕ) (i j : NatWriter) : TermWriter :=
  TermWriter.var (stationaryOriginalBlockWriter depth + dimensions depth + (i * dimensions depth + j))

/-- Induced letter-action coordinates. -/
def actionCoordinate (depth : ℕ) (a i j : NatWriter) : TermWriter :=
  let m := dimensions depth
  TermWriter.var (stationaryOriginalBlockWriter depth + m + m*m + stationaryEntryIndexWriter depth a i j)

/-- Defect-column coordinates. -/
def defectCoordinate (depth : ℕ) (a i : NatWriter) : TermWriter :=
  let q := letters depth
  let m := dimensions depth
  TermWriter.var (stationaryOriginalBlockWriter depth + m + m*m + q*m*m + (a*m+i))

/-- One row-stationarity equation, with the column in the last input field. -/
def stationaryRowEquation : FormulaWriter :=
  eqZero (natural (letters 1) * rowCoordinate 1 (coordinate 0) -
    rangeSum (letters 1) (rangeSum (dimensions 2)
      (rowCoordinate 3 (coordinate 0) *
        matrixEntry 3 (coordinate 1) (coordinate 0) (coordinate 2))))

/-- Unit row mass. -/
def stationaryMassEquation : FormulaWriter :=
  eqZero (rangeSum (dimensions 0) (rowCoordinate 1 (coordinate 0)) -
    TermWriter.constant 1)

/-- One invariant-subspace equation, with letter, row and column in the input. -/
def stationaryInvariantEquation : FormulaWriter :=
  eqZero
    (rangeSum (dimensions 3)
      (matrixEntry 4 (coordinate 3) (coordinate 2) (coordinate 0) *
        spanningCoordinate 4 (coordinate 0) (coordinate 1)) -
    rangeSum (dimensions 3)
      (spanningCoordinate 4 (coordinate 2) (coordinate 0) *
        actionCoordinate 4 (coordinate 3) (coordinate 0) (coordinate 1)))

/-- One defect-membership equation, with letter and row in the input. -/
def stationaryDefectEquation : FormulaWriter :=
  eqZero ((TermWriter.constant 1 -
    rangeSum (dimensions 2) (matrixEntry 3 (coordinate 2) (coordinate 1) (coordinate 0))) -
    rangeSum (dimensions 2)
      (spanningCoordinate 3 (coordinate 1) (coordinate 0) *
        defectCoordinate 3 (coordinate 2) (coordinate 0)))

/-- One row-annihilator equation, with the column in the input. -/
def stationaryAnnihilatorEquation : FormulaWriter :=
  eqZero (rangeSum (dimensions 1)
    (rowCoordinate 2 (coordinate 0) * spanningCoordinate 2 (coordinate 0) (coordinate 1)))

def stationaryRows : FormulaWriter :=
  rangeConj (dimensions 0) stationaryRowEquation

def stationaryInvariants : FormulaWriter :=
  rangeConj (letters 0) (rangeConj (dimensions 1)
    (rangeConj (dimensions 2) stationaryInvariantEquation))

def stationaryDefects : FormulaWriter :=
  rangeConj (letters 0) (rangeConj (dimensions 1) stationaryDefectEquation)

def stationaryAnnihilators : FormulaWriter :=
  rangeConj (dimensions 0) stationaryAnnihilatorEquation

def stationaryLinearClauses : FormulaWriter :=
  conj stationaryRows (conj stationaryMassEquation
    (conj stationaryInvariants (conj stationaryDefects stationaryAnnihilators)))

/-- The linear-algebra portion is a uniform, total polynomial-time writer. -/
theorem stationaryLinearClauses_mem_FP :
    (fun z => (stationaryLinearClauses.value z).encode) ∈ FP :=
  stationaryLinearClauses.certified

private theorem stationEntry_val {q m : ℕ} (a : Fin q) (i j : Fin m) :
    (t36StationaryEntryVar a i j).val = a.val * (m*m) + i.val*m+j.val := rfl

private theorem stationPi_val {q m : ℕ} (i : Fin m) :
    (t36StationaryPiVar (q := q) i).val = q*m*m+m+1+i.val := rfl

private theorem stationB_val {q m : ℕ} (i j : Fin m) :
    (t36StationaryBVar (q := q) i j).val = q*m*m+m+1+m+(i.val*m+j.val) := by
  change q*m*m+m+1+(m+(i.val*m+j.val)) = _
  omega

private theorem stationC_val {q m : ℕ} (a : Fin q) (i j : Fin m) :
    (t36StationaryCVar a i j).val = q*m*m+m+1+m+m*m+
      (a.val*(m*m)+i.val*m+j.val) := by
  change q*m*m+m+1+(m+(m*m+(a.val*(m*m)+i.val*m+j.val))) = _
  omega

private theorem stationD_val {q m : ℕ} (a : Fin q) (i : Fin m) :
    (t36StationaryDVar a i).val = q*m*m+m+1+m+m*m+q*m*m+(a.val*m+i.val) := by
  change q*m*m+m+1+(m+(m*m+(q*m*m+(a.val*m+i.val)))) = _
  omega

/-- Eliminate the dependent range type after evaluating its bound. -/
private theorem holds_range_count (n : NatWriter) (f : FormulaWriter)
    (z : Word) (v : ℕ → ℝ) {k : ℕ} (h : n.value z = k) :
    ((rangeConj n f).value z).Holds v ↔
      ∀ i : Fin k, (f.value (pair z (List.replicate i.val true))).Holds v := by
  rw [holds_rangeConj]
  exact Iff.intro (fun H i => H (Fin.cast h.symm i)) (fun H i => H (Fin.cast h i))

/-- Similarly choose the finite summation type before simplifying its summands. -/
private theorem eval_range_count (n : NatWriter) (f : TermWriter)
    (z : Word) (v : ℕ → ℝ) {k : ℕ} (h : n.value z = k) :
    ((rangeSum n f).value z).eval v =
      ∑ i : Fin k, (f.value (pair z (List.replicate i.val true))).eval v := by
  rw [eval_rangeSum]
  exact congrArg (fun k : ℕ => ∑ i : Fin k,
    (f.value (pair z (List.replicate i.val true))).eval v) h

private theorem holds_dimensions0 {q m : ℕ} (I : T36InputCode q m)
    (f : FormulaWriter) (v : ℕ → ℝ) :
    ((rangeConj (dimensions 0) f).value (inputBits I)).Holds v ↔
      ∀ i : Fin m, (f.value (pair (inputBits I) (List.replicate i.val true))).Holds v :=
  holds_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem holds_letters0 {q m : ℕ} (I : T36InputCode q m)
    (f : FormulaWriter) (v : ℕ → ℝ) :
    ((rangeConj (letters 0) f).value (inputBits I)).Holds v ↔
      ∀ i : Fin q, (f.value (pair (inputBits I) (List.replicate i.val true))).Holds v :=
  holds_range_count _ _ _ _ (by simp [letters, ancestor])

private theorem holds_dimensions1 {q m : ℕ} (I : T36InputCode q m) (z0 : Word)
    (f : FormulaWriter) (v : ℕ → ℝ) :
    ((rangeConj (dimensions 1) f).value (pair (inputBits I) z0)).Holds v ↔
      ∀ i : Fin m, (f.value (pair (pair (inputBits I) z0) (List.replicate i.val true))).Holds v :=
  holds_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem holds_dimensions2 {q m : ℕ} (I : T36InputCode q m) (z0 z1 : Word)
    (f : FormulaWriter) (v : ℕ → ℝ) :
    ((rangeConj (dimensions 2) f).value (pair (pair (inputBits I) z0) z1)).Holds v ↔
      ∀ i : Fin m, (f.value (pair (pair (pair (inputBits I) z0) z1) (List.replicate i.val true))).Holds v :=
  holds_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem eval_dimensions0 {q m : ℕ} (I : T36InputCode q m)
    (f : TermWriter) (v : ℕ → ℝ) :
    ((rangeSum (dimensions 0) f).value (inputBits I)).eval v =
      ∑ i : Fin m, (f.value (pair (inputBits I) (List.replicate i.val true))).eval v :=
  eval_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem eval_dimensions1 {q m : ℕ} (I : T36InputCode q m) (z0 : Word)
    (f : TermWriter) (v : ℕ → ℝ) :
    ((rangeSum (dimensions 1) f).value (pair (inputBits I) z0)).eval v =
      ∑ i : Fin m, (f.value (pair (pair (inputBits I) z0) (List.replicate i.val true))).eval v :=
  eval_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem eval_dimensions2 {q m : ℕ} (I : T36InputCode q m) (z0 z1 : Word)
    (f : TermWriter) (v : ℕ → ℝ) :
    ((rangeSum (dimensions 2) f).value (pair (pair (inputBits I) z0) z1)).eval v =
      ∑ i : Fin m, (f.value (pair (pair (pair (inputBits I) z0) z1) (List.replicate i.val true))).eval v :=
  eval_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem eval_dimensions3 {q m : ℕ} (I : T36InputCode q m) (z0 z1 z2 : Word)
    (f : TermWriter) (v : ℕ → ℝ) :
    ((rangeSum (dimensions 3) f).value (pair (pair (pair (inputBits I) z0) z1) z2)).eval v =
      ∑ i : Fin m, (f.value (pair (pair (pair (pair (inputBits I) z0) z1) z2) (List.replicate i.val true))).eval v :=
  eval_range_count _ _ _ _ (by simp [dimensions, ancestor])

private theorem eval_letters1 {q m : ℕ} (I : T36InputCode q m) (z0 : Word)
    (f : TermWriter) (v : ℕ → ℝ) :
    ((rangeSum (letters 1) f).value (pair (inputBits I) z0)).eval v =
      ∑ i : Fin q, (f.value (pair (pair (inputBits I) z0) (List.replicate i.val true))).eval v :=
  eval_range_count _ _ _ _ (by simp [letters, ancestor])

/-- Each generated clause has exactly the original stationary-row semantics. -/
theorem stationaryRows_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryRows.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryRowEquations q m) (fun i => v i.val) := by
  simp only [stationaryRows, stationaryRowEquation, holds_dimensions0, holds_eqZero,
    eval_sub, eval_mul, eval_letters1, eval_dimensions2]
  simp [rowCoordinate, matrixEntry,
    stationaryOriginalBlockWriter, stationaryEntryIndexWriter, letters, dimensions, coordinate, ancestor,
    t36StationaryRowEquations, t36StationaryAndFin_eval, T36ETREval,
    t36StationaryRowPoly, T36Poly.eval_sub, T36Poly.eval_mul, T36Poly.eval_sumFin,
    T36Poly.eval_const, T36Poly.eval_var, stationEntry_val, stationPi_val]

theorem stationaryMass_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryMassEquation.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryMassEquation q m) (fun i => v i.val) := by
  simp only [stationaryMassEquation, holds_eqZero, eval_sub, eval_dimensions0]
  simp [rowCoordinate, stationaryOriginalBlockWriter, letters,
    dimensions, coordinate, ancestor, t36StationaryMassEquation, T36ETREval,
    t36StationaryMassPoly, T36Poly.eval_sub, T36Poly.eval_sumFin,
    T36Poly.eval_const, T36Poly.eval_var, stationPi_val]

theorem stationaryInvariants_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryInvariants.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryInvariantEquations q m) (fun i => v i.val) := by
  simp only [stationaryInvariants, stationaryInvariantEquation, holds_letters0,
    holds_dimensions1, holds_dimensions2, holds_eqZero, eval_sub, eval_dimensions3]
  simp [matrixEntry,
    spanningCoordinate, actionCoordinate, stationaryOriginalBlockWriter, stationaryEntryIndexWriter, letters,
    dimensions, coordinate, ancestor, t36StationaryInvariantEquations,
    t36StationaryAndFin_eval, T36ETREval, t36StationaryInvariantPoly,
    T36Poly.eval_sub, T36Poly.eval_mul, T36Poly.eval_sumFin, T36Poly.eval_var,
    stationEntry_val, stationB_val, stationC_val]

theorem stationaryDefects_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryDefects.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryDefectEquations q m) (fun i => v i.val) := by
  simp only [stationaryDefects, stationaryDefectEquation, holds_letters0, holds_dimensions1,
    holds_eqZero, eval_sub, eval_dimensions2]
  simp [matrixEntry,
    spanningCoordinate, defectCoordinate, stationaryOriginalBlockWriter, stationaryEntryIndexWriter, letters,
    dimensions, coordinate, ancestor, t36StationaryDefectEquations,
    t36StationaryAndFin_eval, T36ETREval, t36StationaryDefectPoly,
    T36Poly.eval_sub, T36Poly.eval_mul, T36Poly.eval_sumFin,
    T36Poly.eval_const, T36Poly.eval_var, stationEntry_val, stationB_val, stationD_val]

theorem stationaryAnnihilators_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryAnnihilators.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryAnnihilatorEquations q m) (fun i => v i.val) := by
  simp only [stationaryAnnihilators, stationaryAnnihilatorEquation, holds_dimensions0,
    holds_eqZero, eval_dimensions1]
  simp [rowCoordinate, spanningCoordinate, stationaryOriginalBlockWriter, letters, dimensions,
    coordinate, ancestor, t36StationaryAnnihilatorEquations,
    t36StationaryAndFin_eval, T36ETREval, t36StationaryAnnihilatorPoly,
    T36Poly.eval_mul, T36Poly.eval_sumFin, T36Poly.eval_var, stationPi_val, stationB_val]

end Agafonov.MatrixNormality.ClassifierMachine
