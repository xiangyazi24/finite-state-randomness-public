import Agafonov.MatrixNormality.T36SymbolicMatrix
import Agafonov.MatrixNormality.T36SemanticElimination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-!
# Symbolic stationary rows for Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36,
arXiv:2604.12457v1.

This module lifts the finite stationary system to rational
coefficient arrays. Matrix products, word products, averages, and
defect columns are formed by folds over finite lists. The average
uses the rational constant inverse of the alphabet cardinality;
no inverse of a selected algebraic real is used. Evaluation at the
certified packet root recovers the real matrices and, finally, the
literal affine equation list of Theorem 36, Case 2.
-/

namespace Agafonov.T36Exact

open Agafonov
open T36RationalPolynomialArray
open scoped BigOperators

/-- Evaluate every entry of a symbolic matrix at a real argument. -/
noncomputable def t36SymbolicMatrixEval {m : ℕ}
    (A : T36RPMatrix m) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => evalReal (A i j) x

private theorem foldr_eval_add (l : List (Fin n))
    (f : Fin n → RatPolyArray) (x : ℝ) :
    evalReal (l.foldr (fun i acc => add (f i) acc) []) x =
      l.foldr (fun i acc => evalReal (f i) x + acc) 0 := by
  induction l with
  | nil => rfl
  | cons i is ih =>
      simp only [List.foldr_cons, evalReal_add, ih]

private theorem foldr_finRange_eq_sum {β : Type*}
    [AddCommMonoid β] :
    ∀ {n : ℕ} (f : Fin n → β),
      (List.finRange n).foldr (fun i acc => f i + acc) 0 =
        ∑ i : Fin n, f i := by
  intro n
  induction n with
  | zero =>
      intro f
      simp
  | succ n ih =>
      intro f
      rw [List.finRange_succ]
      simp only [List.foldr_cons, List.foldr_map]
      rw [ih (fun i : Fin n => f i.succ), Fin.sum_univ_succ]

private theorem evalReal_finRangeFold (f : Fin n → RatPolyArray)
    (x : ℝ) :
    evalReal
        ((List.finRange n).foldr
          (fun i acc => add (f i) acc) []) x =
      ∑ i : Fin n, evalReal (f i) x := by
  rw [foldr_eval_add, foldr_finRange_eq_sum]

/-- Finite-list convolution for symbolic matrix multiplication. -/
def t36SymbolicMatrixMul {m : ℕ}
    (A B : T36RPMatrix m) : T36RPMatrix m :=
  fun i k =>
    (List.finRange m).foldr
      (fun j acc => add (mul (A i j) (B j k)) acc) []

/-- The evaluated entry of a symbolic matrix product is the finite
sum defining the corresponding real matrix product. -/
theorem t36SymbolicMatrixMul_entry_eval {m : ℕ}
    (A B : T36RPMatrix m) (x : ℝ) (i k : Fin m) :
    evalReal (t36SymbolicMatrixMul A B i k) x =
      ∑ j : Fin m, evalReal (A i j) x * evalReal (B j k) x := by
  change evalReal
    ((List.finRange m).foldr
      (fun j acc => add (mul (A i j) (B j k)) acc) []) x = _
  rw [evalReal_finRangeFold]
  apply Finset.sum_congr rfl
  intro j hj
  exact evalReal_mul (A i j) (B j k) x

/-- Symbolic multiplication evaluates to ordinary matrix multiplication. -/
theorem t36SymbolicMatrixMul_eval {m : ℕ}
    (A B : T36RPMatrix m) (x : ℝ) :
    t36SymbolicMatrixEval (t36SymbolicMatrixMul A B) x =
      t36SymbolicMatrixEval A x * t36SymbolicMatrixEval B x := by
  ext i k
  have h := t36SymbolicMatrixMul_entry_eval A B x i k
  simp only [t36SymbolicMatrixEval, Matrix.mul_apply]
  exact h

/-- The identity matrix in the coefficient-array representation
evaluates to the real identity matrix. -/
theorem t36SymbolicIdentity_eval (m : ℕ) (x : ℝ) :
    t36SymbolicMatrixEval (t36SymbolicIdentity m) x = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [t36SymbolicMatrixEval, t36SymbolicIdentity, evalReal, evalHorner]
  · simp [t36SymbolicMatrixEval, t36SymbolicIdentity, h,
      evalReal, evalHorner]

/-- The symbolic product associated with a word, in the same
left-to-right letter order as the stationary word product. -/
def t36SymbolicWordMatrix {q m : ℕ}
    (P : CommonRootPacket q m) (w : List (Fin q)) : T36RPMatrix m :=
  (w.map (t36SymbolicLetterMatrix P)).foldr
    t36SymbolicMatrixMul (t36SymbolicIdentity m)

private theorem t36SymbolicLetterMatrix_matrix_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) (a : Fin q) :
    t36SymbolicMatrixEval (t36SymbolicLetterMatrix V.val a)
        (packetTheta V) =
      (decodeAlgebraicMatrixFamily I.entries.entries) a := by
  ext i j
  exact t36SymbolicLetterMatrix_eval V a i j

/-- Evaluation of the symbolic word product is the committed real
word product, entry by entry and in the same order. -/
theorem t36SymbolicWordMatrix_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (w : List (Fin q)) :
    t36SymbolicMatrixEval (t36SymbolicWordMatrix V.val w)
        (packetTheta V) =
      t36StationaryWordMatrix
        (decodeAlgebraicMatrixFamily I.entries.entries) w := by
  induction w with
  | nil =>
      simp [t36SymbolicWordMatrix, t36StationaryWordMatrix,
        t36SymbolicIdentity_eval]
  | cons a w ih =>
      have h1 : t36SymbolicWordMatrix V.val (a :: w) =
          t36SymbolicMatrixMul (t36SymbolicLetterMatrix V.val a)
            (t36SymbolicWordMatrix V.val w) := rfl
      rw [h1, t36SymbolicMatrixMul_eval,
        t36SymbolicLetterMatrix_matrix_eval V, ih]
      simp only [t36StationaryWordMatrix, List.map_cons, List.prod_cons]

/-- Sum the symbolic letter matrices using a computable finite fold. -/
def t36SymbolicMatrixSum {q m : ℕ}
    (P : CommonRootPacket q m) : T36RPMatrix m :=
  fun i j =>
    (List.finRange q).foldr
      (fun a acc => add (t36SymbolicLetterMatrix P a i j) acc) []

/-- The symbolic average uses the rational scalar inverse of q. -/
def t36SymbolicAverage {q m : ℕ}
    (P : CommonRootPacket q m) : T36RPMatrix m :=
  t36SymbolicMatrixScale ((q : ℚ)⁻¹) (t36SymbolicMatrixSum P)

/-- The symbolic letter sum evaluates to the decoded real letter sum. -/
theorem t36SymbolicMatrixSum_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) :
    t36SymbolicMatrixEval (t36SymbolicMatrixSum V.val)
        (packetTheta V) =
      ∑ a : Fin q, decodeAlgebraicMatrixFamily I.entries.entries a := by
  ext i j
  change evalReal
    ((List.finRange q).foldr
      (fun a acc =>
        add (t36SymbolicLetterMatrix V.val a i j) acc) [])
      (packetTheta V) = _
  rw [evalReal_finRangeFold, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  exact t36SymbolicLetterMatrix_eval V a i j

/-- Evaluation of the rationally scaled symbolic average is exactly
the normalized real average used by the stationary system. -/
theorem t36SymbolicAverage_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) :
    t36SymbolicMatrixEval (t36SymbolicAverage V.val)
        (packetTheta V) =
      t36StationaryAverage
        (decodeAlgebraicMatrixFamily I.entries.entries) := by
  have hcast :
      (((q : ℚ)⁻¹ : ℚ) : ℝ) = (q : ℝ)⁻¹ :=
    map_inv₀ (algebraMap ℚ ℝ) (q : ℚ)
  ext i j
  change evalReal
      (scale ((q : ℚ)⁻¹) (t36SymbolicMatrixSum V.val i j))
      (packetTheta V) = _
  rw [evalReal_scale]
  have hsum : evalReal (t36SymbolicMatrixSum V.val i j) (packetTheta V) =
      (∑ a : Fin q, decodeAlgebraicMatrixFamily I.entries.entries a) i j :=
    congrFun (congrFun (t36SymbolicMatrixSum_eval V) i) j
  rw [hsum, hcast]
  simp only [t36StationaryAverage, Matrix.smul_apply, smul_eq_mul]

/-- The symbolic one-letter defect vector (I-Mₐ)1. -/
def t36SymbolicDefectVector {q m : ℕ}
    (P : CommonRootPacket q m) (a : Fin q) : Fin m → RatPolyArray :=
  fun i =>
    sub [1] ((List.finRange m).foldr
      (fun j acc => add (t36SymbolicLetterMatrix P a i j) acc) [])

/-- The symbolic word-extended defect column M_w (I-Mₐ)1. -/
def t36SymbolicDefectColumn {q m : ℕ}
    (P : CommonRootPacket q m) (w : List (Fin q)) (a : Fin q) :
    Fin m → RatPolyArray :=
  fun i =>
    (List.finRange m).foldr
      (fun j acc =>
        add
          (mul (t36SymbolicWordMatrix P w i j)
            (t36SymbolicDefectVector P a j)) acc) []

/-- The symbolic one-letter defect vector evaluates to (I-Mₐ)1. -/
theorem t36SymbolicDefectVector_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) (a : Fin q) :
    ∀ i : Fin m,
      evalReal (t36SymbolicDefectVector V.val a i)
          (packetTheta V) =
        1 - ∑ j : Fin m,
          (decodeAlgebraicMatrixFamily I.entries.entries) a i j := by
  intro i
  change evalReal
    (sub [1] ((List.finRange m).foldr
      (fun j acc => add (t36SymbolicLetterMatrix V.val a i j) acc) []))
      (packetTheta V) = _
  rw [evalReal_sub, evalReal_finRangeFold]
  have hsum :
      (∑ j : Fin m,
        evalReal (t36SymbolicLetterMatrix V.val a i j) (packetTheta V)) =
      ∑ j : Fin m,
        (decodeAlgebraicMatrixFamily I.entries.entries) a i j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact t36SymbolicLetterMatrix_eval V a i j
  rw [hsum]
  simp [evalReal, evalHorner]

/-- Evaluation of the symbolic defect column is the committed
real matrix-vector defect column. -/
theorem t36SymbolicDefectColumn_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (w : List (Fin q)) (a : Fin q) :
    ∀ i : Fin m,
      evalReal (t36SymbolicDefectColumn V.val w a i)
          (packetTheta V) =
        t36StationaryDefectColumn
          (decodeAlgebraicMatrixFamily I.entries.entries) w a i := by
  intro i
  change evalReal
    ((List.finRange m).foldr
      (fun j acc =>
        add
          (mul (t36SymbolicWordMatrix V.val w i j)
            (t36SymbolicDefectVector V.val a j)) acc) [])
      (packetTheta V) = _
  rw [evalReal_finRangeFold]
  simp only [evalReal_mul]
  calc
    (∑ j : Fin m,
        evalReal (t36SymbolicWordMatrix V.val w i j) (packetTheta V) *
          evalReal (t36SymbolicDefectVector V.val a j) (packetTheta V)) =
      ∑ j : Fin m,
        (t36StationaryWordMatrix
            (decodeAlgebraicMatrixFamily I.entries.entries) w i j) *
          (1 - ∑ k : Fin m,
            decodeAlgebraicMatrixFamily I.entries.entries a j k) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hw :
            evalReal (t36SymbolicWordMatrix V.val w i j) (packetTheta V) =
              t36StationaryWordMatrix
                (decodeAlgebraicMatrixFamily I.entries.entries) w i j := by
          change (t36SymbolicMatrixEval
            (t36SymbolicWordMatrix V.val w) (packetTheta V)) i j = _
          exact congrFun (congrFun (t36SymbolicWordMatrix_eval V w) i) j
        rw [hw, t36SymbolicDefectVector_eval V a j]
    _ = t36StationaryDefectColumn
          (decodeAlgebraicMatrixFamily I.entries.entries) w a i := by
        simp [t36StationaryDefectColumn, Matrix.mulVec, dotProduct]

/-- The first block of symbolic stationary rows: columns of the
average matrix minus the identity, with zero right-hand side. -/
def t36StationaryColumnRowsRP {q m : ℕ}
    (P : CommonRootPacket q m) : List (RPRow m) :=
  (List.finRange m).map (fun j =>
    ((fun i =>
      sub (t36SymbolicAverage P i j)
        (if i = j then [1] else [])), []))

/-- The unit-mass row has all-one coefficients and right-hand side one. -/
def t36StationaryMassRowRP (m : ℕ) : RPRow m :=
  ((fun _ : Fin m => [1]), [1])

/-- The symbolic affine system is listed in exactly the order of
the committed real stationary equations. -/
def t36StationaryRowsRP {q m : ℕ}
    (P : CommonRootPacket q m) : List (RPRow m) :=
  t36StationaryColumnRowsRP P ++
    [t36StationaryMassRowRP m] ++
    (t36WordsUpTo (q := q) (m - 1)).flatMap (fun w =>
      (List.finRange q).map (fun a =>
        ((fun i => t36SymbolicDefectColumn P w a i), [])))

private theorem t36StationaryColumnRowsRP_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) :
    (t36StationaryColumnRowsRP V.val).map
        (RPRow.eval (packetTheta V)) =
      (List.finRange m).map (fun j =>
        ((fun i =>
          t36StationaryAverage
              (decodeAlgebraicMatrixFamily I.entries.entries) i j -
            (if i = j then (1 : ℝ) else 0)), (0 : ℝ))) := by
  unfold t36StationaryColumnRowsRP
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply]
  apply Prod.ext
  · funext i
    change evalReal
        (sub (t36SymbolicAverage V.val i j)
          (if i = j then [1] else [])) (packetTheta V) = _
    rw [evalReal_sub]
    have havg : evalReal (t36SymbolicAverage V.val i j) (packetTheta V) =
        t36StationaryAverage
          (decodeAlgebraicMatrixFamily I.entries.entries) i j :=
      congrFun (congrFun (t36SymbolicAverage_eval V) i) j
    rw [havg]
    by_cases h : i = j <;>
      simp [h, evalReal, evalHorner]
  · rfl

private theorem t36StationaryMassRowRP_eval {m : ℕ} (x : ℝ) :
    [RPRow.eval x (t36StationaryMassRowRP m)] =
      [((fun _ : Fin m => (1 : ℝ)), (1 : ℝ))] := by
  simp [RPRow.eval, t36StationaryMassRowRP, evalReal, evalHorner]

private theorem t36StationaryDefectRowsRP_eval_word {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (w : List (Fin q)) :
    ((List.finRange q).map (fun a =>
      ((fun i => t36SymbolicDefectColumn V.val w a i), []))).map
        (RPRow.eval (packetTheta V)) =
      (List.finRange q).map (fun a =>
        ((fun i =>
          t36StationaryDefectColumn
            (decodeAlgebraicMatrixFamily I.entries.entries) w a i),
          (0 : ℝ))) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply]
  apply Prod.ext
  · funext i
    change evalReal (t36SymbolicDefectColumn V.val w a i)
      (packetTheta V) =
      t36StationaryDefectColumn
        (decodeAlgebraicMatrixFamily I.entries.entries) w a i
    exact t36SymbolicDefectColumn_eval V w a i
  · rfl

private theorem t36StationaryDefectRowsRP_eval_words {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (words : List (List (Fin q))) :
    ((words.flatMap (fun w =>
      (List.finRange q).map (fun a =>
        ((fun i => t36SymbolicDefectColumn V.val w a i), [])))).map
        (RPRow.eval (packetTheta V))) =
      words.flatMap (fun w =>
        (List.finRange q).map (fun a =>
          ((fun i =>
            t36StationaryDefectColumn
              (decodeAlgebraicMatrixFamily I.entries.entries) w a i),
            (0 : ℝ)))) := by
  rw [List.map_flatMap]
  induction words with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.flatMap_cons]
      rw [t36StationaryDefectRowsRP_eval_word V w, ih]

/-- Literal list alignment: evaluating every symbolic row at the
packet root gives exactly the real stationary equations, in order. -/
theorem t36StationaryRowsRP_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) :
    (t36StationaryRowsRP V.val).map
        (RPRow.eval (packetTheta V)) =
      t36StationaryEquations
        (decodeAlgebraicMatrixFamily I.entries.entries) := by
  simp only [t36StationaryRowsRP, t36StationaryEquations,
    List.map_append, List.map_cons, List.map_nil]
  rw [t36StationaryColumnRowsRP_eval V,
    t36StationaryMassRowRP_eval (packetTheta V),
    t36StationaryDefectRowsRP_eval_words V
      (t36WordsUpTo (q := q) (m - 1))]

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.t36SymbolicMatrixMul_entry_eval
#print axioms Agafonov.T36Exact.t36SymbolicMatrixMul_eval
#print axioms Agafonov.T36Exact.t36SymbolicIdentity_eval
#print axioms Agafonov.T36Exact.t36SymbolicWordMatrix_eval
#print axioms Agafonov.T36Exact.t36SymbolicMatrixSum_eval
#print axioms Agafonov.T36Exact.t36SymbolicAverage_eval
#print axioms Agafonov.T36Exact.t36SymbolicDefectVector_eval
#print axioms Agafonov.T36Exact.t36SymbolicDefectColumn_eval
#print axioms Agafonov.T36Exact.t36StationaryRowsRP_eval
