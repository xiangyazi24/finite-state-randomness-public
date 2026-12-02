import Agafonov.MatrixNormality.T36CommonRootPacket
import Agafonov.MatrixNormality.T36StationaryFinite
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Symbolic letter matrices for Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36,
arXiv:2604.12457v1.

A certified common-root packet stores every matrix entry as a
constant-first rational polynomial. Evaluating those entries at the
packet's selected common root recovers the decoded algebraic matrix
family. This file establishes that coefficient-level interface,
which is the first layer needed to construct the exact stationary
linear system without inverting an algebraic number.
-/

namespace Agafonov.T36Exact

open Agafonov
open T36RationalPolynomialArray

/-- A matrix whose entries are rational coefficient arrays. -/
abbrev T36RPMatrix (m : ℕ) := Matrix (Fin m) (Fin m) RatPolyArray

/-- The symbolic matrix attached to one letter of a common-root packet. -/
def t36SymbolicLetterMatrix {q m : ℕ}
    (P : CommonRootPacket q m) (a : Fin q) : T36RPMatrix m :=
  fun i j => P.coord a i j

/-- Every symbolic letter matrix evaluates to the corresponding
decoded algebraic matrix at the selected packet root. -/
theorem t36SymbolicLetterMatrix_eval {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) (a : Fin q) :
    ∀ i j : Fin m,
      evalReal (t36SymbolicLetterMatrix V.val a i j)
        (packetTheta V) =
      (decodeAlgebraicMatrixFamily I.entries.entries) a i j := by
  intro i j
  exact packetCoord_correct V a i j

/-- Pointwise addition of symbolic matrices. -/
def t36SymbolicMatrixAdd {m : ℕ}
    (A B : T36RPMatrix m) : T36RPMatrix m :=
  fun i j => add (A i j) (B i j)

/-- Pointwise rational scaling of a symbolic matrix. -/
def t36SymbolicMatrixScale {m : ℕ}
    (c : ℚ) (A : T36RPMatrix m) : T36RPMatrix m :=
  fun i j => scale c (A i j)

/-- Evaluation commutes with pointwise symbolic matrix addition. -/
theorem t36SymbolicMatrixAdd_eval {m : ℕ}
    (A B : T36RPMatrix m) (x : ℝ) (i j : Fin m) :
    evalReal (t36SymbolicMatrixAdd A B i j) x =
      evalReal (A i j) x + evalReal (B i j) x := by
  exact evalReal_add (A i j) (B i j) x

/-- Evaluation commutes with pointwise rational scaling. -/
theorem t36SymbolicMatrixScale_eval {m : ℕ}
    (c : ℚ) (A : T36RPMatrix m) (x : ℝ) (i j : Fin m) :
    evalReal (t36SymbolicMatrixScale c A i j) x =
      (c : ℝ) * evalReal (A i j) x := by
  exact evalHorner_scale (algebraMap ℚ ℝ) x c (A i j)

/-- The identity matrix in the rational-polynomial coefficient layer. -/
def t36SymbolicIdentity (m : ℕ) : T36RPMatrix m :=
  fun i j => if i = j then [1] else []

/-- The symbolic letter matrix is definitionally the stored packet
coordinate polynomial; this bridge is useful when building rows. -/
theorem t36SymbolicLetterMatrix_apply {q m : ℕ}
    (P : CommonRootPacket q m) (a : Fin q) (i j : Fin m) :
    t36SymbolicLetterMatrix P a i j = P.coord a i j := rfl

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.t36SymbolicLetterMatrix_eval
#print axioms Agafonov.T36Exact.t36SymbolicMatrixAdd_eval
#print axioms Agafonov.T36Exact.t36SymbolicMatrixScale_eval
#print axioms Agafonov.T36Exact.t36SymbolicLetterMatrix_apply
