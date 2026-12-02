import Agafonov.MatrixNormality.T36Poly
import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.T36PolynomialConditions
import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.StableCapitalGeometry
import Mathlib.Data.Matrix.Mul

/-!
# Computable polynomial expressions for finite eigenrow tests

Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 33--35, uses rational-polynomial
residuals for a left eigenrow and its unit mass. This file
constructs the residuals as computable expression trees
and proves that their real evaluations retain the original
equations.
-/

namespace Agafonov

open scoped BigOperators

/-- The eigenrow coordinate immediately after the matrix-entry
variables in the variable layout of Theorem 36. -/
def t36EigenrowVar {q m : ℕ} (i : Fin m) :
    Fin (T36MatrixEntryVars q m) :=
  ⟨q * m * m + i.val, by
    dsimp [T36MatrixEntryVars]
    omega⟩

/-- The eigenvalue coordinate immediately after the eigenrow block
in the variable layout of Theorem 36. -/
def t36EigenvalueVar {q m : ℕ} :
    Fin (T36MatrixEntryVars q m) :=
  ⟨q * m * m + m, by
    dsimp [T36MatrixEntryVars]
    omega⟩

/-- The expression tree for column j of x W - rho x.
The ordered sum is over matrix rows, as required by the
left-eigenrow equation in Theorem 36. -/
def t36EigenrowResidualPoly {q m : ℕ}
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (j : Fin m) :
    T36Poly (T36MatrixEntryVars q m) :=
  T36Poly.sub
    (T36Poly.sumFin m (fun k =>
      T36Poly.mul (W k j) (.var (t36EigenrowVar k))))
    (T36Poly.mul (.var t36EigenvalueVar)
      (.var (t36EigenrowVar j)))

/-- The tree residual evaluates to the real left-eigenrow residual
when the word matrix, row coordinates, and eigenvalue are
assigned their decoded values (Theorem 36). -/
theorem t36EigenrowResidualPoly_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (hW : W.map (fun p => p.eval v) =
      wordMatrixList (decodeAlgebraicMatrixFamily C) w)
    (x : Fin m → ℝ)
    (hx : ∀ k, v (t36EigenrowVar k) = x k)
    (ρ : ℝ)
    (hρ : v t36EigenvalueVar = ρ)
    (j : Fin m) :
    (t36EigenrowResidualPoly W j).eval v =
      Matrix.vecMul x (wordMatrixList (decodeAlgebraicMatrixFamily C) w) j -
        ρ * x j := by
  have hW' (k l : Fin m) :
      (W k l).eval v =
        wordMatrixList (decodeAlgebraicMatrixFamily C) w k l := by
    have h := congrArg
      (fun A : Matrix (Fin m) (Fin m) ℝ => A k l) hW
    simpa using h
  calc
    (t36EigenrowResidualPoly W j).eval v =
        (∑ k : Fin m, (W k j).eval v * v (t36EigenrowVar k)) -
          v t36EigenvalueVar * v (t36EigenrowVar j) := by
      simp only [t36EigenrowResidualPoly, T36Poly.eval_sub,
        T36Poly.eval_sumFin, T36Poly.eval_mul, T36Poly.eval_var]
    _ = (∑ k : Fin m,
        wordMatrixList (decodeAlgebraicMatrixFamily C) w k j * x k) -
          ρ * x j := by
      simp only [hW', hx, hρ]
    _ = Matrix.vecMul x
          (wordMatrixList (decodeAlgebraicMatrixFamily C) w) j -
          ρ * x j := by
      congr 1
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- The expression tree requiring that the candidate eigenrow
has unit mass, used in Theorem 36. -/
def t36MassPoly {q m : ℕ} :
    T36Poly (T36MatrixEntryVars q m) :=
  T36Poly.sub
    (T36Poly.sumFin m (fun i => .var (t36EigenrowVar i)))
    (.const 1)

/-- The mass tree evaluates to RowMass x - 1 whenever its eigenrow
variables are assigned the row x (Theorem 36). -/
theorem t36MassPoly_eval {q m : ℕ}
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i) :
    (t36MassPoly : T36Poly (T36MatrixEntryVars q m)).eval v =
      RowMass x - 1 := by
  simp [t36MassPoly, T36Poly.eval_sub,
    T36Poly.eval_sumFin, hx, RowMass]

end Agafonov

#print axioms Agafonov.t36EigenrowResidualPoly_eval
#print axioms Agafonov.t36MassPoly_eval
