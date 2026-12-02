import Agafonov.MatrixNormality.AlgebraicRealEncoding
import Agafonov.MatrixNormality.T36Poly

/-!
# Computable existential-real syntax for Theorem 36

Atoms contain rational polynomial expression trees. An existential
quantifier adds its new variable in position zero by Fin.cons.
Algebraic matrix entries are constrained by integer-polynomial
root equations and rational isolating intervals. This is the
finite-input encoding of Bienvenu--Cifuentes--Gimbert,
Theorem 36 (arXiv:2604.12457v1, pp. 33--35).
-/

namespace Agafonov

/-- Formulas indexed by their number of free real variables. -/
inductive T36ETRFormula : ℕ → Type where
  | eqZero {n : ℕ} : T36Poly n → T36ETRFormula n
  | ltZero {n : ℕ} : T36Poly n → T36ETRFormula n
  | and {n : ℕ} : T36ETRFormula n → T36ETRFormula n → T36ETRFormula n
  | or {n : ℕ} : T36ETRFormula n → T36ETRFormula n → T36ETRFormula n
  | not {n : ℕ} : T36ETRFormula n → T36ETRFormula n
  | exists {n : ℕ} : T36ETRFormula (n + 1) → T36ETRFormula n
  deriving DecidableEq

/-- Real semantics of expression-tree formulas. -/
def T36ETREval : {n : ℕ} → T36ETRFormula n → (Fin n → ℝ) → Prop
  | _, .eqZero p, v => p.eval v = 0
  | _, .ltZero p, v => p.eval v < 0
  | _, .and φ ψ, v => T36ETREval φ v ∧ T36ETREval ψ v
  | _, .or φ ψ, v => T36ETREval φ v ∨ T36ETREval ψ v
  | _, .not φ, v => ¬ T36ETREval φ v
  | _, .exists φ, v => ∃ r : ℝ, T36ETREval φ (Fin.cons r v)

/-- A closed formula is evaluated at the unique empty valuation. -/
def T36ETRSatisfiable (φ : T36ETRFormula 0) : Prop :=
  T36ETREval φ Fin.elim0

/-- Conjunction has its ordinary propositional semantics. -/
theorem T36ETREval_and {n : ℕ} (φ ψ : T36ETRFormula n)
    (v : Fin n → ℝ) :
    T36ETREval (.and φ ψ) v ↔
      T36ETREval φ v ∧ T36ETREval ψ v :=
  Iff.rfl

/-- Disjunction has its ordinary propositional semantics. -/
theorem T36ETREval_or {n : ℕ} (φ ψ : T36ETRFormula n)
    (v : Fin n → ℝ) :
    T36ETREval (.or φ ψ) v ↔
      T36ETREval φ v ∨ T36ETREval ψ v :=
  Iff.rfl

/-- Negation has its ordinary propositional semantics. -/
theorem T36ETREval_not {n : ℕ} (φ : T36ETRFormula n)
    (v : Fin n → ℝ) :
    T36ETREval (.not φ) v ↔ ¬ T36ETREval φ v :=
  Iff.rfl

/-- An existential binder extends the valuation in position zero. -/
theorem T36ETREval_exists {n : ℕ} (φ : T36ETRFormula (n + 1))
    (v : Fin n → ℝ) :
    T36ETREval (.exists φ) v ↔
      ∃ r : ℝ, T36ETREval φ (Fin.cons r v) :=
  Iff.rfl

/-- Variables for matrix entries, eigenrow coordinates, and eigenvalue. -/
def T36MatrixEntryVars (q m : ℕ) : ℕ :=
  q * m * m + m + 1

/-- Embed a matrix-entry variable into the full variable space. -/
def t36EntryVar {q m : ℕ} (idx : Fin (q * m * m)) :
    Fin (T36MatrixEntryVars q m) :=
  Fin.castLE (by dsimp [T36MatrixEntryVars]; omega) idx

/-- Encode integer-polynomial syntax in the computable rational tree. -/
def t36IntegerPolynomialPoly {n : ℕ} :
    IntegerPolynomial → Fin n → T36Poly n
  | .constant c, _ => .const (c : ℚ)
  | .indeterminate, i => .var i
  | .add p r, i =>
      .add (t36IntegerPolynomialPoly p i)
        (t36IntegerPolynomialPoly r i)
  | .multiply p r, i =>
      .mul (t36IntegerPolynomialPoly p i)
        (t36IntegerPolynomialPoly r i)
  | .negate p, i => .neg (t36IntegerPolynomialPoly p i)

/-- The rational expression represents the integer polynomial at its variable. -/
theorem t36IntegerPolynomialPoly_eval {n : ℕ}
    (p : IntegerPolynomial) (i : Fin n) (v : Fin n → ℝ) :
    (t36IntegerPolynomialPoly p i).eval v = p.eval (v i) := by
  induction p with
  | constant c =>
      change ((c : ℚ) : ℝ) = (c : ℝ)
      exact_mod_cast rfl
  | indeterminate =>
      rfl
  | add p r hp hr =>
      change (t36IntegerPolynomialPoly p i).eval v +
          (t36IntegerPolynomialPoly r i).eval v =
        p.eval (v i) + r.eval (v i)
      rw [hp, hr]
  | multiply p r hp hr =>
      change (t36IntegerPolynomialPoly p i).eval v *
          (t36IntegerPolynomialPoly r i).eval v =
        p.eval (v i) * r.eval (v i)
      rw [hp, hr]
  | negate p hp =>
      change -(t36IntegerPolynomialPoly p i).eval v =
        -p.eval (v i)
      rw [hp]

/-- Root equation, strict lower bound, and strict upper bound. -/
def t36EntryEncoding {q m : ℕ} (C : AlgebraicRealCode)
    (idx : Fin (q * m * m)) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  let i := t36EntryVar idx
  .and
    (.and
      (.eqZero (t36IntegerPolynomialPoly C.polynomial i))
      (.ltZero (T36Poly.sub (.const C.lower) (.var i))))
    (.ltZero (T36Poly.sub (.var i) (.const C.upper)))

/-- A satisfying valuation assigns the unique isolated root to its variable. -/
theorem t36EntryEncoding_sound {q m : ℕ}
    (C : AlgebraicRealCode) (idx : Fin (q * m * m))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (h : T36ETREval (t36EntryEncoding C idx) v) :
    v (t36EntryVar idx) = C.decode := by
  have h' := h
  simp only [t36EntryEncoding, T36ETREval,
    t36IntegerPolynomialPoly_eval, T36Poly.eval_sub,
    T36Poly.eval_const, T36Poly.eval_var] at h'
  rcases h' with ⟨⟨hroot, hlower⟩, hupper⟩
  apply C.root_eq_decode
  exact ⟨sub_lt_zero.mp hlower, sub_lt_zero.mp hupper, hroot⟩

/-- The decoded isolated root satisfies its entry constraints. -/
theorem t36EntryEncoding_complete {q m : ℕ}
    (C : AlgebraicRealCode) (idx : Fin (q * m * m))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (hv : v (t36EntryVar idx) = C.decode) :
    T36ETREval (t36EntryEncoding C idx) v := by
  let i := t36EntryVar idx
  have hroot : C.polynomial.eval (v i) = 0 := by
    rw [hv]
    exact C.decode_isRoot.2.2
  have hlower : (C.lower : ℝ) < v i := by
    rw [hv]
    exact C.decode_isRoot.1
  have hupper : v i < (C.upper : ℝ) := by
    rw [hv]
    exact C.decode_isRoot.2.1
  change
    ((t36IntegerPolynomialPoly C.polynomial i).eval v = 0 ∧
      (T36Poly.sub (.const C.lower) (.var i)).eval v < 0) ∧
    (T36Poly.sub (.var i) (.const C.upper)).eval v < 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [t36IntegerPolynomialPoly_eval]
    exact hroot
  · simp only [T36Poly.eval_sub, T36Poly.eval_const, T36Poly.eval_var]
    exact sub_lt_zero.mpr hlower
  · simp only [T36Poly.eval_sub, T36Poly.eval_const, T36Poly.eval_var]
    exact sub_lt_zero.mpr hupper

/-- Assigning the decoded root gives a satisfying full valuation. -/
theorem t36EntryEncoding_satisfiable {q m : ℕ}
    (C : AlgebraicRealCode) (idx : Fin (q * m * m)) :
    ∃ v : Fin (T36MatrixEntryVars q m) → ℝ,
      T36ETREval (t36EntryEncoding C idx) v := by
  refine ⟨fun j => if j = t36EntryVar idx then C.decode else 0, ?_⟩
  apply t36EntryEncoding_complete
  simp

end Agafonov

#print axioms Agafonov.T36ETREval_and
#print axioms Agafonov.T36ETREval_or
#print axioms Agafonov.T36ETREval_not
#print axioms Agafonov.T36ETREval_exists
#print axioms Agafonov.t36IntegerPolynomialPoly_eval
#print axioms Agafonov.t36EntryEncoding_sound
#print axioms Agafonov.t36EntryEncoding_complete
#print axioms Agafonov.t36EntryEncoding_satisfiable
