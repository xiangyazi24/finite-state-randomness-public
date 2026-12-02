import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Computable polynomial expressions for Theorem 36

The polynomial equations and inequalities in the existential-real
reduction of Bienvenu--Cifuentes--Gimbert, Theorem 36, are built as
expression trees. Arithmetic on trees does not require normalization
of multivariate polynomials. The map to MvPolynomial is used only
to relate the tree semantics to the usual polynomial semantics.
-/

namespace Agafonov

open scoped BigOperators

/-- Rational polynomial expressions with n indexed variables. -/
inductive T36Poly (n : ℕ) where
  | const : ℚ → T36Poly n
  | var : Fin n → T36Poly n
  | add : T36Poly n → T36Poly n → T36Poly n
  | mul : T36Poly n → T36Poly n → T36Poly n
  | neg : T36Poly n → T36Poly n
  deriving DecidableEq

namespace T36Poly

/-- Evaluate an expression using the direct rational-to-real cast. -/
def eval {n : ℕ} : T36Poly n → (Fin n → ℝ) → ℝ
  | .const c, _ => (c : ℝ)
  | .var i, v => v i
  | .add p q, v => p.eval v + q.eval v
  | .mul p q, v => p.eval v * q.eval v
  | .neg p, v => -p.eval v

@[simp] theorem eval_const {n : ℕ} (c : ℚ) (v : Fin n → ℝ) :
    (const c).eval v = (c : ℝ) := rfl

@[simp] theorem eval_var {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    (var i).eval v = v i := rfl

@[simp] theorem eval_add {n : ℕ} (p q : T36Poly n)
    (v : Fin n → ℝ) :
    (add p q).eval v = p.eval v + q.eval v := rfl

@[simp] theorem eval_mul {n : ℕ} (p q : T36Poly n)
    (v : Fin n → ℝ) :
    (mul p q).eval v = p.eval v * q.eval v := rfl

@[simp] theorem eval_neg {n : ℕ} (p : T36Poly n)
    (v : Fin n → ℝ) :
    (neg p).eval v = -p.eval v := rfl

/-- Subtraction is addition of a negated expression. -/
def sub {n : ℕ} (p q : T36Poly n) : T36Poly n :=
  .add p (.neg q)

@[simp] theorem eval_sub {n : ℕ} (p q : T36Poly n)
    (v : Fin n → ℝ) :
    (sub p q).eval v = p.eval v - q.eval v := by
  change p.eval v + -q.eval v = p.eval v - q.eval v
  rw [sub_eq_add_neg]

/-- An ordered finite sum in the expression language. -/
def sumFin {n : ℕ} (m : ℕ) (f : Fin m → T36Poly n) :
    T36Poly n :=
  (List.finRange m).foldr (fun i acc => .add (f i) acc) (.const 0)

/-- Evaluation commutes with the tree-valued right fold. -/
private theorem eval_foldr {n m : ℕ} (l : List (Fin m))
    (f : Fin m → T36Poly n) (v : Fin n → ℝ) :
    (l.foldr (fun i (acc : T36Poly n) => T36Poly.add (f i) acc)
      (T36Poly.const 0)).eval v =
      (l.map (fun i => (f i).eval v)).sum := by
  induction l with
  | nil =>
      simp
  | cons i l ih =>
      simp only [List.foldr_cons, eval_add, List.map_cons,
        List.sum_cons, ih]

/-- The ordered expression sum evaluates to the usual finite sum. -/
theorem eval_sumFin {n : ℕ} (m : ℕ)
    (f : Fin m → T36Poly n) (v : Fin n → ℝ) :
    (sumFin m f).eval v = ∑ i : Fin m, (f i).eval v := by
  have hset :
      (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext i
    simp
  calc
    (sumFin m f).eval v =
        ((List.finRange m).map (fun i => (f i).eval v)).sum :=
      eval_foldr (List.finRange m) f v
    _ = ((List.finRange m).toFinset).sum
        (fun i => (f i).eval v) :=
      (List.sum_toFinset (fun i : Fin m => (f i).eval v)
        (List.nodup_finRange m)).symm
    _ = ∑ i : Fin m, (f i).eval v := by rw [hset]

/-- The identity matrix in the expression language. -/
def matrixOne {n m : ℕ} :
    Matrix (Fin m) (Fin m) (T36Poly n) :=
  fun i j => if i = j then .const 1 else .const 0

/-- Matrix multiplication with explicit ordered expression sums. -/
def matrixMul {n m : ℕ}
    (A B : Matrix (Fin m) (Fin m) (T36Poly n)) :
    Matrix (Fin m) (Fin m) (T36Poly n) :=
  fun i j => sumFin m (fun k => .mul (A i k) (B k j))

/-- The expression-valued identity evaluates to the real identity. -/
theorem eval_matrixOne {n m : ℕ} (v : Fin n → ℝ) :
    (matrixOne (n := n) (m := m)).map (fun p => p.eval v) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [matrixOne]
  · simp [matrixOne, hij]

/-- Evaluation of an expression matrix product is real matrix multiplication. -/
theorem eval_matrixMul {n m : ℕ} (v : Fin n → ℝ)
    (A B : Matrix (Fin m) (Fin m) (T36Poly n)) :
    (matrixMul A B).map (fun p => p.eval v) =
      A.map (fun p => p.eval v) * B.map (fun p => p.eval v) := by
  ext i j
  change
    (sumFin m (fun k => .mul (A i k) (B k j))).eval v =
      ∑ k : Fin m, (A i k).eval v * (B k j).eval v
  rw [eval_sumFin]
  simp only [eval_mul]

/-- Interpret an expression in the usual multivariate polynomial ring.
This map is used for proofs, never for executable formula assembly. -/
noncomputable def toMvPolynomial {n : ℕ} :
    T36Poly n → MvPolynomial (Fin n) ℚ
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .add p q => p.toMvPolynomial + q.toMvPolynomial
  | .mul p q => p.toMvPolynomial * q.toMvPolynomial
  | .neg p => -p.toMvPolynomial

/-- The proof-only interpretation preserves evaluation at every real valuation. -/
theorem eval_toMvPolynomial {n : ℕ} (p : T36Poly n)
    (v : Fin n → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) v p.toMvPolynomial =
      p.eval v := by
  induction p with
  | const c =>
      simp [toMvPolynomial]
  | var i =>
      simp [toMvPolynomial]
  | add p q hp hq =>
      change MvPolynomial.eval₂ (algebraMap ℚ ℝ) v
          (p.toMvPolynomial + q.toMvPolynomial) =
        p.eval v + q.eval v
      rw [MvPolynomial.eval₂_add, hp, hq]
  | mul p q hp hq =>
      change MvPolynomial.eval₂ (algebraMap ℚ ℝ) v
          (p.toMvPolynomial * q.toMvPolynomial) =
        p.eval v * q.eval v
      rw [MvPolynomial.eval₂_mul, hp, hq]
  | neg p hp =>
      change (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) v)
          (-p.toMvPolynomial) = -(p.eval v)
      rw [map_neg]
      exact congrArg Neg.neg hp

end T36Poly

end Agafonov

#print axioms Agafonov.T36Poly.eval_const
#print axioms Agafonov.T36Poly.eval_var
#print axioms Agafonov.T36Poly.eval_add
#print axioms Agafonov.T36Poly.eval_mul
#print axioms Agafonov.T36Poly.eval_neg
#print axioms Agafonov.T36Poly.eval_sub
#print axioms Agafonov.T36Poly.eval_sumFin
#print axioms Agafonov.T36Poly.eval_matrixOne
#print axioms Agafonov.T36Poly.eval_matrixMul
#print axioms Agafonov.T36Poly.eval_toMvPolynomial
