module
public import Agafonov.MatrixNormality.T36FiniteDecisionSpec
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Rational algebraic input codes for Theorem 36

A rational number is represented by the integer polynomial
`denominator * X - numerator`, isolated in an open rational interval.
Its certified sign is computed by decidable rational comparisons.

The resulting matrix-family codes give rational instances of the exact
input format for Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 32--35.
-/

namespace Agafonov

/-- A linear integer polynomial whose only real root is the rational `r`. -/
def t36RatLinearPolynomial (r : ℚ) : IntegerPolynomial :=
  .add (.multiply (.constant (r.den : ℤ)) .indeterminate)
    (.negate (.constant r.num))

private theorem t36RatLinearPolynomial_eval (r : ℚ) (x : ℝ) :
    (t36RatLinearPolynomial r).eval x =
      (r.den : ℝ) * x - (r.num : ℝ) := by
  simp [t36RatLinearPolynomial, IntegerPolynomial.eval, sub_eq_add_neg]

/-- The linear polynomial has exactly the prescribed rational real root. -/
theorem t36RatLinearPolynomial_root (r : ℚ) (x : ℝ) :
    (t36RatLinearPolynomial r).eval x = 0 ↔ x = (r : ℝ) := by
  rw [t36RatLinearPolynomial_eval]
  have hdenpos : 0 < (r.den : ℝ) := by
    exact_mod_cast r.den_pos
  have hden : (r.den : ℝ) ≠ 0 := ne_of_gt hdenpos
  have hmul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp [hden]
  constructor
  · intro h
    have heq : (r.den : ℝ) * x = (r.num : ℝ) :=
      sub_eq_zero.mp h
    have hzero : (r.den : ℝ) * (x - (r : ℝ)) = 0 := by
      rw [mul_sub, heq, hmul, sub_self]
    rcases mul_eq_zero.mp hzero with hbad | hgood
    · exact False.elim (hden hbad)
    · exact sub_eq_zero.mp hgood
  · intro h
    rw [h, hmul, sub_self]

/-- The open interval from `r - 1` to `r + 1` contains its root. -/
theorem t36RatCode_root (r : ℚ) :
    IsRootIn (t36RatLinearPolynomial r) (r - 1) (r + 1) (r : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : r - 1 < r := sub_lt_self r (by norm_num)
    exact_mod_cast h
  · have h : r < r + 1 := lt_add_of_pos_right r (by norm_num)
    exact_mod_cast h
  · exact (t36RatLinearPolynomial_root r (r : ℝ)).2 rfl

/-- The sign of a rational, computed using decidable rational comparisons. -/
def t36RatSign (r : ℚ) : AlgebraicRealSign :=
  if r < 0 then .negative else if r = 0 then .zero else .positive

theorem t36RatSign_correct (r : ℚ) :
    (t36RatSign r).HasSign (r : ℝ) := by
  by_cases hneg : r < 0
  · simp only [t36RatSign, ite_eq_left hneg, AlgebraicRealSign.HasSign]
    exact_mod_cast hneg
  · by_cases hzero : r = 0
    · simp only [t36RatSign, ite_eq_right hneg, ite_eq_left hzero,
        AlgebraicRealSign.HasSign]
      exact_mod_cast hzero
    · have hpos : (0 : ℚ) < r := by
        rcases eq_or_lt_of_le (le_of_not_gt hneg) with heq | hp
        · exact False.elim (hzero heq.symm)
        · exact hp
      simp only [t36RatSign, ite_eq_right hneg, ite_eq_right hzero,
        AlgebraicRealSign.HasSign]
      exact_mod_cast hpos

theorem t36RatSign_nonnegative (r : ℚ)
    (hr : 0 ≤ (r : ℝ)) :
    t36RatSign r = .zero ∨ t36RatSign r = .positive := by
  by_cases hneg : r < 0
  · have hnegReal : (r : ℝ) < 0 := by
      exact_mod_cast hneg
    exact False.elim ((not_lt_of_ge hr) hnegReal)
  · by_cases hzero : r = 0
    · left
      simp [t36RatSign, hzero]
    · right
      simp [t36RatSign, hneg, hzero]

/-- Encode a rational as a uniquely isolated root with its exact sign.
This is a computable instance of the algebraic-real input in Theorem 36. -/
def algebraicRealCodeOfRat (r : ℚ) : AlgebraicRealCode :=
  { polynomial := t36RatLinearPolynomial r
    lower := r - 1
    upper := r + 1
    interval_nonempty := by
      linarith
    root_exists := ⟨(r : ℝ), t36RatCode_root r⟩
    root_unique := by
      intro x y hx hy
      calc
        x = (r : ℝ) :=
          (t36RatLinearPolynomial_root r x).mp hx.2.2
        _ = y :=
          ((t36RatLinearPolynomial_root r y).mp hy.2.2).symm
    sign := t36RatSign r
    sign_correct := by
      intro x hx
      have hx' : x = (r : ℝ) :=
        (t36RatLinearPolynomial_root r x).mp hx.2.2
      rw [hx']
      exact t36RatSign_correct r }

/-- Decoding a rational algebraic-real code recovers that rational in ℝ. -/
theorem decode_algebraicRealCodeOfRat (r : ℚ) :
    (algebraicRealCodeOfRat r).decode = (r : ℝ) := by
  have hroot := (algebraicRealCodeOfRat r).decode_isRoot
  exact (t36RatLinearPolynomial_root r _).mp hroot.2.2

/-- Encode each rational entry of a finite family of square matrices. -/
def algebraicMatrixFamilyCodeOfRat {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℚ) :
    AlgebraicMatrixFamilyCode q m :=
  fun a i j => algebraicRealCodeOfRat (M a i j)

/-- Entrywise decoding of a rational matrix family is rational-to-real cast. -/
theorem decode_algebraicMatrixFamilyCodeOfRat {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℚ) :
    decodeAlgebraicMatrixFamily (algebraicMatrixFamilyCodeOfRat M) =
      (fun a i j => (M a i j : ℝ)) := by
  funext a i j
  exact decode_algebraicRealCodeOfRat (M a i j)

/-- A rational nonnegative, superfair, star-certified family is an exact
Theorem 36 input code. All computational data are rational syntax and signs;
the real inequalities and star property are proof fields. -/
def t36InputCodeOfRat {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℚ)
    (hM : ∀ a i j, 0 ≤ (M a i j : ℝ))
    (hsf : SuperfairRows (fun a i j => (M a i j : ℝ)))
    (hq : 0 < q)
    (hstar : StarCondition (fun a i j => (M a i j : ℝ))) :
    T36InputCode q m :=
  { entries :=
      { entries := algebraicMatrixFamilyCodeOfRat M
        entries_nonnegative := by
          intro a i j
          exact t36RatSign_nonnegative (M a i j) (hM a i j)
        superfair_entries := by
          rw [decode_algebraicMatrixFamilyCodeOfRat]
          exact (superfairRows_iff_superfairEntryCondition
            (fun a i j => (M a i j : ℝ))).mp hsf }
    alphabet_pos := hq
    star := by
      change StarCondition
        (decodeAlgebraicMatrixFamily (algebraicMatrixFamilyCodeOfRat M))
      rw [decode_algebraicMatrixFamilyCodeOfRat]
      exact hstar }

/-- The rational one-state, two-letter Case 1 control: multipliers 1/2, 3/2.
See the exact controls in the Theorem 36 fidelity review. -/
def t36RatCaseOneFamily : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ :=
  fun a _ _ => if a = 0 then (1 / 2 : ℚ) else (3 / 2 : ℚ)

theorem t36RatCaseOne_nonnegative :
    ∀ a i j, 0 ≤ (t36RatCaseOneFamily a i j : ℝ) := by
  intro a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [t36RatCaseOneFamily]

theorem t36RatCaseOne_superfair :
    SuperfairRows (fun a i j => (t36RatCaseOneFamily a i j : ℝ)) := by
  apply (superfairRows_iff_superfairEntryCondition
    (fun a i j => (t36RatCaseOneFamily a i j : ℝ))).2
  intro i
  fin_cases i
  norm_num [t36RatCaseOneFamily, Fin.sum_univ_two, Fin.sum_univ_one]

theorem t36RatCaseOne_star :
    StarCondition (fun a i j => (t36RatCaseOneFamily a i j : ℝ)) := by
  intro i j
  refine ⟨[0], ?_⟩
  have hp : 0 < t36RatCaseOneFamily (0 : Fin 2) i j := by
    fin_cases i
    fin_cases j
    norm_num [t36RatCaseOneFamily]
  have hm : wordMatrixList (fun a i j => (t36RatCaseOneFamily a i j : ℝ)) [0] =
      (fun i j => (t36RatCaseOneFamily 0 i j : ℝ)) := by
    unfold wordMatrixList
    exact List.prod_singleton
  rw [hm]
  exact (Rat.cast_pos (K := ℝ)).mpr hp

/-- Exact Theorem 36 input for the 1/2, 3/2 family (Case 1). -/
def t36RatCaseOneInput : T36InputCode 2 1 :=
  t36InputCodeOfRat t36RatCaseOneFamily
    t36RatCaseOne_nonnegative t36RatCaseOne_superfair
    (by decide) t36RatCaseOne_star

/-- The rational one-state, two-letter Case 2 control: both multipliers 1. -/
def t36RatCaseTwoFamily : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ :=
  fun _ _ _ => 1

theorem t36RatCaseTwo_nonnegative :
    ∀ a i j, 0 ≤ (t36RatCaseTwoFamily a i j : ℝ) := by
  intro _a _i _j
  norm_num [t36RatCaseTwoFamily]

theorem t36RatCaseTwo_superfair :
    SuperfairRows (fun a i j => (t36RatCaseTwoFamily a i j : ℝ)) := by
  apply (superfairRows_iff_superfairEntryCondition
    (fun a i j => (t36RatCaseTwoFamily a i j : ℝ))).2
  intro i
  fin_cases i
  norm_num [t36RatCaseTwoFamily, Fin.sum_univ_two, Fin.sum_univ_one]

theorem t36RatCaseTwo_star :
    StarCondition (fun a i j => (t36RatCaseTwoFamily a i j : ℝ)) := by
  intro i j
  refine ⟨[0], ?_⟩
  have hp : 0 < t36RatCaseTwoFamily (0 : Fin 2) i j := by
    norm_num [t36RatCaseTwoFamily]
  have hm : wordMatrixList (fun a i j => (t36RatCaseTwoFamily a i j : ℝ)) [0] =
      (fun i j => (t36RatCaseTwoFamily 0 i j : ℝ)) := by
    unfold wordMatrixList
    exact List.prod_singleton
  rw [hm]
  exact (Rat.cast_pos (K := ℝ)).mpr hp

/-- Exact Theorem 36 input for the 1, 1 family (Case 2). -/
def t36RatCaseTwoInput : T36InputCode 2 1 :=
  t36InputCodeOfRat t36RatCaseTwoFamily
    t36RatCaseTwo_nonnegative t36RatCaseTwo_superfair
    (by decide) t36RatCaseTwo_star

end Agafonov
