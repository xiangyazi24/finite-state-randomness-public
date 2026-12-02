import Agafonov.WeightedStateFrequencies
import Agafonov.WeightedGamblerRate

/-!
# Capital as a product over state-letter counts

Huang, Lutz, Mayordomo and Stull, *Asymptotic divergences and strong
dichotomy* (IEEE TIT 2021), proof of Theorem III.1, Eq. (21) and (22).
The capital of a finite-state gambler on a prefix of length `n` is the
product, over pre-read state-letter pairs `(r, a)`, of `factor r a` raised
to the number of visits of `(r, a)`. The printed proof takes logarithms
directly; here the identity is proved for all nonnegative factors, the
capital vanishes exactly when a zero factor was used on a visited pair,
and the logarithmic form (22) holds whenever the capital is nonzero.
-/

namespace Agafonov

open scoped BigOperators

namespace WeightedGambler

variable {b : ℕ} {α : LetterDistribution b} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Raising exactly the exponent of one pair `(s, c)` by one multiplies the
nested product by `f s c`. -/
private theorem prod_indicator_pow (f : Q → Fin b → ℝ) (s : Q) (c : Fin b) :
    (∏ r : Q, ∏ a : Fin b, f r a ^ (if s = r ∧ c = a then 1 else 0)) = f s c := by
  classical
  rw [Finset.prod_eq_single s]
  · rw [Finset.prod_eq_single c]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · intro r _ hr
    apply Finset.prod_eq_one
    intro a _
    simp [Ne.symm hr]
  · simp

/-- Eq. (21): the capital on a prefix is the product of the factors raised to
the state-letter visit counts, for arbitrary nonnegative factors. -/
theorem capital_prefix_eq_count_prod (G : WeightedGambler α Q)
    (q : Q) (x : ℕ → Fin b) (n : ℕ) :
    G.capital q (prefixList x n) =
      ∏ r : Q, ∏ a : Fin b,
        G.factor r a ^ (G.machine.stateLetterCount x q r a n) := by
  induction n with
  | zero =>
      simp [prefixList, capital, Selector.stateLetterCount]
  | succ n ih =>
      rw [capital_prefix_succ, ih]
      simp only [Selector.stateLetterCount_succ, pow_add]
      rw [Finset.prod_congr rfl (fun r _ => Finset.prod_mul_distrib),
        Finset.prod_mul_distrib, prod_indicator_pow]

/-- The capital on a prefix vanishes exactly when some visited state-letter
pair has a zero factor (the zero-wager branch of Eq. (21)). -/
theorem capital_prefix_eq_zero_iff (G : WeightedGambler α Q)
    (q : Q) (x : ℕ → Fin b) (n : ℕ) :
    G.capital q (prefixList x n) = 0 ↔
      ∃ r : Q, ∃ a : Fin b,
        0 < G.machine.stateLetterCount x q r a n ∧ G.factor r a = 0 := by
  rw [capital_prefix_eq_count_prod]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff', ne_eq]
  constructor
  · rintro ⟨r, a, h0, hk⟩
    exact ⟨r, a, Nat.pos_of_ne_zero hk, h0⟩
  · rintro ⟨r, a, hk, h0⟩
    exact ⟨r, a, h0, Nat.pos_iff_ne_zero.mp hk⟩

/-- Eq. (22): whenever the capital on a prefix is nonzero, its logarithm is
the count-weighted sum of the logarithms of the factors. No positivity of
the gambler is assumed; unvisited pairs contribute zero. -/
theorem log_capital_prefix_eq_count_sum (G : WeightedGambler α Q)
    (q : Q) (x : ℕ → Fin b) (n : ℕ)
    (hne : G.capital q (prefixList x n) ≠ 0) :
    Real.log (G.capital q (prefixList x n)) =
      ∑ r : Q, ∑ a : Fin b,
        (G.machine.stateLetterCount x q r a n : ℝ) * Real.log (G.factor r a) := by
  have hprod := capital_prefix_eq_count_prod G q x n
  rw [hprod] at hne ⊢
  have hrow : ∀ r ∈ (Finset.univ : Finset Q),
      ∏ a : Fin b, G.factor r a ^ (G.machine.stateLetterCount x q r a n) ≠ 0 :=
    fun r hr => (Finset.prod_ne_zero_iff.mp hne) r hr
  rw [Real.log_prod hrow]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hcell : ∀ a ∈ (Finset.univ : Finset (Fin b)),
      G.factor r a ^ (G.machine.stateLetterCount x q r a n) ≠ 0 :=
    fun a ha => (Finset.prod_ne_zero_iff.mp (hrow r hr)) a ha
  rw [Real.log_prod hcell]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Real.log_pow]

end WeightedGambler

#print axioms Agafonov.WeightedGambler.capital_prefix_eq_count_prod
#print axioms Agafonov.WeightedGambler.capital_prefix_eq_zero_iff
#print axioms Agafonov.WeightedGambler.log_capital_prefix_eq_count_sum

end Agafonov
