module
public import Agafonov.MatrixNormality.ClassifierQueries.Canny.Syntax
public import Agafonov.MatrixNormality.T36Poly
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Clearing denominators in rational ETR terms

The stationary feasibility reduction for Bienvenu, Cifuentes and Gimbert,
Theorem 36 (arXiv:2604.12457v1), uses rational expression trees.
Represent each expression by two integer trees, with a positive denominator,
so equality and strict inequality against zero can use the numerator.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

open Canny.ETR

/-- A pair of integer expression trees for the numerator and denominator. -/
structure RationalTerm where
  numerator : Term
  denominator : Term

/-- Clear rational denominators without expanding products into monomials. -/
def integerTerms {n : ℕ} : T36Poly n → RationalTerm
  | .const r => ⟨.const r.num, .const r.den⟩
  | .var i => ⟨.var i.val, .const 1⟩
  | .add p q =>
    let a := integerTerms p
    let b := integerTerms q
    ⟨.add (.mul a.numerator b.denominator) (.mul b.numerator a.denominator),
      .mul a.denominator b.denominator⟩
  | .mul p q =>
    let a := integerTerms p
    let b := integerTerms q
    ⟨.mul a.numerator b.numerator, .mul a.denominator b.denominator⟩
  | .neg p =>
    let a := integerTerms p
    ⟨.mul (.const (-1)) a.numerator, a.denominator⟩

/-- The constructed denominator is positive at every valuation. -/
theorem integerTerms_denominator_pos {n : ℕ} (p : T36Poly n) (v : ℕ → ℝ) :
    0 < (integerTerms p).denominator.eval v := by
  induction p with
  | const r =>
    simpa [integerTerms, Term.eval] using (show (0 : ℝ) < r.den by exact_mod_cast r.den_pos)
  | var _ => norm_num [integerTerms, Term.eval]
  | add _ _ ihp ihq => exact mul_pos ihp ihq
  | mul _ _ ihp ihq => exact mul_pos ihp ihq
  | neg _ ih => exact ih

/-- The numerator evaluates to the original term times the positive denominator. -/
theorem integerTerms_numerator_eval {n : ℕ} (p : T36Poly n) (v : ℕ → ℝ) :
    (integerTerms p).numerator.eval v =
      p.eval (fun i => v i.val) * (integerTerms p).denominator.eval v := by
  induction p with
  | const r =>
    simp only [integerTerms, Term.eval, T36Poly.eval_const, Int.cast_natCast]
    rw [Rat.cast_def]
    exact (div_mul_cancel₀ _ (ne_of_gt (by exact_mod_cast r.den_pos))).symm
  | var i => simp [integerTerms, Term.eval]
  | add p q ihp ihq =>
    simp only [integerTerms, Term.eval, T36Poly.eval_add]
    rw [ihp, ihq]
    ring
  | mul p q ihp ihq =>
    simp only [integerTerms, Term.eval, T36Poly.eval_mul]
    rw [ihp, ihq]
    ring
  | neg p ih =>
    simp [integerTerms, Term.eval, ih]

end Agafonov.MatrixNormality.ClassifierQueries
