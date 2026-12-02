import Agafonov.MatrixNormality.T36Poly
import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.T36ETRFold

/-!
# The existential fragment of the real formula language

Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 33--34, uses the existential
theory of the reals. Quantifier-free formulas may contain
Boolean negations, but an existential-positive formula
may not negate a formula containing a quantifier.
The atomic polynomials are computable expression trees.
-/

namespace Agafonov

/-- A polynomial formula without real quantifiers. The finite tests
of Theorem 36 allow negation inside this quantifier-free fragment. -/
inductive T36ETRQuantifierFree :
    {n : ℕ} → T36ETRFormula n → Prop where
  | eqZero {n : ℕ} (p : T36Poly n) :
      T36ETRQuantifierFree (.eqZero p)
  | ltZero {n : ℕ} (p : T36Poly n) :
      T36ETRQuantifierFree (.ltZero p)
  | conj {n : ℕ} {φ ψ : T36ETRFormula n} :
      T36ETRQuantifierFree φ →
      T36ETRQuantifierFree ψ →
      T36ETRQuantifierFree (.and φ ψ)
  | disj {n : ℕ} {φ ψ : T36ETRFormula n} :
      T36ETRQuantifierFree φ →
      T36ETRQuantifierFree ψ →
      T36ETRQuantifierFree (.or φ ψ)
  | neg {n : ℕ} {φ : T36ETRFormula n} :
      T36ETRQuantifierFree φ →
      T36ETRQuantifierFree (.not φ)

/-- The positive existential fragment used by Theorem 36:
quantifier-free formulas, conjunctions, disjunctions, and
existential closures, without negation of quantified formulas. -/
inductive T36ETRExistentialPositive :
    {n : ℕ} → T36ETRFormula n → Prop where
  | qfree {n : ℕ} {φ : T36ETRFormula n} :
      T36ETRQuantifierFree φ →
      T36ETRExistentialPositive φ
  | conj {n : ℕ} {φ ψ : T36ETRFormula n} :
      T36ETRExistentialPositive φ →
      T36ETRExistentialPositive ψ →
      T36ETRExistentialPositive (.and φ ψ)
  | disj {n : ℕ} {φ ψ : T36ETRFormula n} :
      T36ETRExistentialPositive φ →
      T36ETRExistentialPositive ψ →
      T36ETRExistentialPositive (.or φ ψ)
  | ex {n : ℕ} {φ : T36ETRFormula (n + 1)} :
      T36ETRExistentialPositive φ →
      T36ETRExistentialPositive (.exists φ)

/-- Every quantifier-free formula belongs to the existential-positive
fragment used by Theorem 36. -/
theorem t36QuantifierFree_existentialPositive {n : ℕ}
    {φ : T36ETRFormula n} (hφ : T36ETRQuantifierFree φ) :
    T36ETRExistentialPositive φ :=
  .qfree hφ

/-- The true fold constant is quantifier-free. -/
theorem t36ConstTrue_quantifierFree (n : ℕ) :
    T36ETRQuantifierFree (t36ConstTrue n) := by
  unfold t36ConstTrue
  exact .neg (.ltZero _)

/-- The false fold constant is quantifier-free. -/
theorem t36ConstFalse_quantifierFree (n : ℕ) :
    T36ETRQuantifierFree (t36ConstFalse n) := by
  unfold t36ConstFalse
  exact .ltZero _

/-- A finite conjunction of quantifier-free formulas remains
quantifier-free (Theorem 36, finite tests). -/
theorem t36AndList_quantifierFree {n : ℕ}
    (xs : List (T36ETRFormula n)) :
    (∀ φ ∈ xs, T36ETRQuantifierFree φ) →
      T36ETRQuantifierFree (t36AndList xs) := by
  induction xs with
  | nil =>
      intro _hxs
      change T36ETRQuantifierFree (t36ConstTrue n)
      exact t36ConstTrue_quantifierFree n
  | cons φ xs ih =>
      intro hxs
      change T36ETRQuantifierFree (.and φ (t36AndList xs))
      apply T36ETRQuantifierFree.conj
      · exact hxs φ (by simp)
      · apply ih
        intro ψ hψ
        exact hxs ψ (by simp [hψ])

/-- A finite disjunction of quantifier-free formulas remains
quantifier-free (Theorem 36, finite tests). -/
theorem t36OrList_quantifierFree {n : ℕ}
    (xs : List (T36ETRFormula n)) :
    (∀ φ ∈ xs, T36ETRQuantifierFree φ) →
      T36ETRQuantifierFree (t36OrList xs) := by
  induction xs with
  | nil =>
      intro _hxs
      change T36ETRQuantifierFree (t36ConstFalse n)
      exact t36ConstFalse_quantifierFree n
  | cons φ xs ih =>
      intro hxs
      change T36ETRQuantifierFree (.or φ (t36OrList xs))
      apply T36ETRQuantifierFree.disj
      · exact hxs φ (by simp)
      · apply ih
        intro ψ hψ
        exact hxs ψ (by simp [hψ])

/-- A finite conjunction of existential-positive formulas remains
in the fragment of Theorem 36. -/
theorem t36AndList_existentialPositive {n : ℕ}
    (xs : List (T36ETRFormula n)) :
    (∀ φ ∈ xs, T36ETRExistentialPositive φ) →
      T36ETRExistentialPositive (t36AndList xs) := by
  induction xs with
  | nil =>
      intro _hxs
      change T36ETRExistentialPositive (t36ConstTrue n)
      exact .qfree (t36ConstTrue_quantifierFree n)
  | cons φ xs ih =>
      intro hxs
      change T36ETRExistentialPositive (.and φ (t36AndList xs))
      apply T36ETRExistentialPositive.conj
      · exact hxs φ (by simp)
      · apply ih
        intro ψ hψ
        exact hxs ψ (by simp [hψ])

/-- A finite disjunction of existential-positive formulas remains
in the fragment of Theorem 36. -/
theorem t36OrList_existentialPositive {n : ℕ}
    (xs : List (T36ETRFormula n)) :
    (∀ φ ∈ xs, T36ETRExistentialPositive φ) →
      T36ETRExistentialPositive (t36OrList xs) := by
  induction xs with
  | nil =>
      intro _hxs
      change T36ETRExistentialPositive (t36ConstFalse n)
      exact .qfree (t36ConstFalse_quantifierFree n)
  | cons φ xs ih =>
      intro hxs
      change T36ETRExistentialPositive (.or φ (t36OrList xs))
      apply T36ETRExistentialPositive.disj
      · exact hxs φ (by simp)
      · apply ih
        intro ψ hψ
        exact hxs ψ (by simp [hψ])

end Agafonov

#print axioms Agafonov.t36QuantifierFree_existentialPositive
#print axioms Agafonov.t36ConstTrue_quantifierFree
#print axioms Agafonov.t36ConstFalse_quantifierFree
#print axioms Agafonov.t36AndList_quantifierFree
#print axioms Agafonov.t36OrList_quantifierFree
#print axioms Agafonov.t36AndList_existentialPositive
#print axioms Agafonov.t36OrList_existentialPositive
