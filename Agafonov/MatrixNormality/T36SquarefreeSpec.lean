import Agafonov.MatrixNormality.T36RationalPolynomialGcdSpec
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Squarefree-part certificates for Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36.
The constant-first rational coefficient lists are unchanged.
Their Euclidean quotient is identified by uniqueness of division
with a remainder of smaller degree. A characteristic-zero
root-multiplicity argument then identifies the real zero sets,
including repeated and irrational real roots.
-/

namespace Agafonov
namespace T36RationalPolynomialArray

private theorem sf_trim_idempotent (p : RatPolyArray) :
    trim (trim p) = trim p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      by_cases h : trim as = [] ∧ a = 0
      · have hz : trim (a :: as) = [] := by
          change (if trim as = [] ∧ a = 0 then [] else a :: trim as) = []
          rw [if_pos h]
        rw [hz]
        rfl
      · have hc : trim (a :: as) = a :: trim as := by
          change (if trim as = [] ∧ a = 0 then [] else a :: trim as) =
            a :: trim as
          rw [if_neg h]
        rw [hc]
        change (if trim (trim as) = [] ∧ a = 0 then []
          else a :: trim (trim as)) = a :: trim as
        rw [ih, if_neg h]

private theorem sf_trim_nil_of_toPolynomial_zero :
    ∀ p : RatPolyArray, toPolynomial p = 0 → trim p = [] := by
  intro p
  induction p with
  | nil =>
      intro _
      rfl
  | cons a as ih =>
      intro hp
      have ha : a = 0 := by
        have he := congrArg (fun P : Polynomial ℚ => P.eval 0) hp
        simpa [toPolynomial] using he
      have htail : toPolynomial as = 0 := by
        have hprod : Polynomial.X * toPolynomial as = 0 := by
          simpa [toPolynomial, ha] using hp
        exact (mul_eq_zero.mp hprod).resolve_left Polynomial.X_ne_zero
      have ht : trim as = [] := ih htail
      simp [trim, ha, ht]

private theorem sf_trim_eq_of_toPolynomial_eq :
    ∀ p q : RatPolyArray,
      toPolynomial p = toPolynomial q → trim p = trim q := by
  intro p
  induction p with
  | nil =>
      intro q h
      have hq : toPolynomial q = 0 := by
        simpa [toPolynomial] using h.symm
      have ht := sf_trim_nil_of_toPolynomial_zero q hq
      simp [trim, ht]
  | cons a as ih =>
      intro q h
      cases q with
      | nil =>
          have hp : toPolynomial (a :: as) = 0 := by
            simpa [toPolynomial] using h
          have ht := sf_trim_nil_of_toPolynomial_zero (a :: as) hp
          simpa [trim] using ht
      | cons b bs =>
          have hab : a = b := by
            have he := congrArg (fun P : Polynomial ℚ => P.eval 0) h
            simpa [toPolynomial] using he
          have htails : toPolynomial as = toPolynomial bs := by
            have hmul :
                Polynomial.X * toPolynomial as =
                  Polynomial.X * toPolynomial bs := by
              simpa [toPolynomial, hab] using h
            exact mul_left_cancel₀ Polynomial.X_ne_zero hmul
          have htrim : trim as = trim bs := ih bs htails
          change (if trim as = [] ∧ a = 0 then []
            else a :: trim as) =
              (if trim bs = [] ∧ b = 0 then []
                else b :: trim bs)
          rw [htrim, hab]

/-- The degree of a list polynomial lies strictly below its raw length,
even when the list has trailing zero coefficients. -/
private theorem sf_degree_lt_length (p : RatPolyArray) :
    (toPolynomial p).degree < (p.length : WithBot ℕ) := by
  induction p with
  | nil =>
      simp [toPolynomial]
  | cons a as ih =>
      have hC : (Polynomial.C a).degree <
          ((as.length + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_C_le
          (WithBot.coe_lt_coe.mpr (Nat.succ_pos _))
      have hX : (Polynomial.X * toPolynomial as).degree <
          ((as.length + 1 : ℕ) : WithBot ℕ) := by
        rw [mul_comm, Polynomial.degree_mul_X]
        have hstrict := WithBot.add_lt_add_right
          (by simp : (1 : WithBot ℕ) ≠ ⊥) ih
        simpa only [Nat.cast_add, Nat.cast_one] using hstrict
      change (Polynomial.C a + Polynomial.X * toPolynomial as).degree <
        ((as.length + 1 : ℕ) : WithBot ℕ)
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hC hX)

/-- The last nonzero coefficient really is the leading coefficient,
and fixes the degree exactly. -/
private theorem sf_degree_leading_of_lead_ne_zero
    (p : RatPolyArray) (hp : lead p ≠ 0) :
    (toPolynomial p).degree =
      ((p.length - 1 : ℕ) : WithBot ℕ) ∧
    (toPolynomial p).leadingCoeff = lead p := by
  induction p with
  | nil =>
      exact False.elim (hp rfl)
  | cons a as ih =>
      cases as with
      | nil =>
          have ha : a ≠ 0 := by simpa [lead] using hp
          constructor
          · simp [toPolynomial, Polynomial.degree_C ha]
          · simp [toPolynomial, lead]
      | cons b bs =>
          have hlast :
              lead (a :: b :: bs) = lead (b :: bs) := by
            change (a :: b :: bs).getLast?.getD 0 =
              (b :: bs).getLast?.getD 0
            rw [List.getLast?_cons_of_ne_nil (by simp)]
          have hb : lead (b :: bs) ≠ 0 := by
            rw [hlast] at hp
            exact hp
          obtain ⟨hd, hl⟩ := ih hb
          have hX : (Polynomial.X * toPolynomial (b :: bs)).degree =
              (((b :: bs).length : ℕ) : WithBot ℕ) := by
            rw [mul_comm, Polynomial.degree_mul_X, hd]
            simp [List.length_cons, Nat.cast_add]
          have hpos : (0 : WithBot ℕ) <
              (((b :: bs).length : ℕ) : WithBot ℕ) := by
            exact_mod_cast Nat.succ_pos bs.length
          have hlt : (Polynomial.C a).degree <
              (Polynomial.X * toPolynomial (b :: bs)).degree :=
            Polynomial.degree_C_le.trans_lt (hX.symm ▸ hpos)
          constructor
          · change (Polynomial.C a +
                Polynomial.X * toPolynomial (b :: bs)).degree =
                (((a :: b :: bs).length - 1 : ℕ) : WithBot ℕ)
            rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hX]
            simp [List.length_cons]
          · change (Polynomial.C a +
                Polynomial.X * toPolynomial (b :: bs)).leadingCoeff =
                lead (a :: b :: bs)
            rw [Polynomial.leadingCoeff_add_of_degree_lt hlt,
              mul_comm, Polynomial.leadingCoeff_mul_X, hl]
            exact hlast.symm

/-- A monic array divisor gives the same quotient and remainder
as polynomial division with remainder by that monic divisor. -/
private theorem sf_divRem_remainder_zero_of_dvd
    (a d : RatPolyArray)
    (hlead : lead d = 1)
    (hdiv : toPolynomial d ∣ toPolynomial a) :
    toPolynomial (divRem a d).2 = 0 := by
  have hlead0 : lead d ≠ 0 := by rw [hlead]; norm_num
  obtain ⟨hdegree, htop⟩ := sf_degree_leading_of_lead_ne_zero d hlead0
  have hmonic : (toPolynomial d).Monic := by
    change (toPolynomial d).leadingCoeff = 1
    exact htop.trans hlead
  have hd : trim d ≠ [] := by
    intro he
    have hzero : toPolynomial d = 0 := by
      rw [← toPolynomial_trim d, he]
      rfl
    exact hmonic.ne_zero hzero
  let qr := divRem a d
  have hlen : qr.2.length < d.length :=
    (divRem_remainder_lt a d hd).trans_le (trim_length_le d)
  have hlenle : qr.2.length ≤ d.length - 1 := by omega
  have hdegreeR : (toPolynomial qr.2).degree <
      (toPolynomial d).degree := by
    rw [hdegree]
    exact (sf_degree_lt_length qr.2).trans_le
      (WithBot.coe_le_coe.mpr hlenle)
  have hdivpoly :
      toPolynomial a = toPolynomial qr.1 * toPolynomial d +
        toPolynomial qr.2 := by
    have hh := congrArg toPolynomial (divRem_identity a d hd)
    rw [toPolynomial_trim, toPolynomial_add, toPolynomial_mul] at hh
    exact hh
  have huni : toPolynomial a /ₘ toPolynomial d =
        toPolynomial qr.1 ∧
      toPolynomial a %ₘ toPolynomial d =
        toPolynomial qr.2 := by
    apply Polynomial.div_modByMonic_unique _ _ hmonic
    constructor
    · calc
        toPolynomial qr.2 + toPolynomial d * toPolynomial qr.1 =
            toPolynomial qr.1 * toPolynomial d +
              toPolynomial qr.2 := by ring
        _ = toPolynomial a := hdivpoly.symm
    · exact hdegreeR
  have hmod : toPolynomial a %ₘ toPolynomial d = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr hdiv
  exact huni.2.symm.trans hmod

/-- The checked extended GCD is exactly the divisor used by
the executable squarefree quotient; hence no nonzero remainder
is lost when forming the quotient. -/
theorem squarefreePart_divisibility
    (p : RatPolyArray) (hp : trim p ≠ []) :
    trim p =
      mul (gcd (trim p) (derivative (trim p))) (squarefreePart p) := by
  let a := trim p
  let d := gcd a (derivative a)
  let qr := divRem a d
  have hlead : lead d = 1 := by
    change lead (extendedGcd a (derivative a)).g = 1
    apply extendedGcd_monic a (derivative a)
    left
    change trim (trim p) ≠ []
    rw [sf_trim_idempotent]
    exact hp
  have hdpoly : toPolynomial d ∣ toPolynomial a := by
    let u := (extendedGcd a (derivative a)).quotientLeft
    refine ⟨toPolynomial u, ?_⟩
    have hh := congrArg toPolynomial
      (extendedGcd_divides_left a (derivative a))
    rw [toPolynomial_trim, toPolynomial_mul] at hh
    change toPolynomial a = toPolynomial u * toPolynomial d at hh
    exact hh.trans (mul_comm _ _)
  have hrem : toPolynomial qr.2 = 0 :=
    sf_divRem_remainder_zero_of_dvd a d hlead hdpoly
  have hdivpoly :
      toPolynomial a = toPolynomial qr.1 * toPolynomial d +
        toPolynomial qr.2 := by
    have hlead0 : lead d ≠ 0 := by rw [hlead]; norm_num
    have hmonic : (toPolynomial d).Monic := by
      change (toPolynomial d).leadingCoeff = 1
      exact (sf_degree_leading_of_lead_ne_zero d hlead0).2.trans hlead
    have hd : trim d ≠ [] := by
      intro h
      have hzero : toPolynomial d = 0 := by
        rw [← toPolynomial_trim d, h]
        rfl
      exact hmonic.ne_zero hzero
    have hh := congrArg toPolynomial (divRem_identity a d hd)
    rw [toPolynomial_trim, toPolynomial_add, toPolynomial_mul] at hh
    exact hh
  have hpoly :
      toPolynomial a = toPolynomial (mul d qr.1) := by
    rw [toPolynomial_mul]
    calc
      toPolynomial a =
          toPolynomial qr.1 * toPolynomial d + toPolynomial qr.2 :=
        hdivpoly
      _ = toPolynomial d * toPolynomial qr.1 := by
        rw [hrem]
        ring
  have hcanon := sf_trim_eq_of_toPolynomial_eq a (mul d qr.1) hpoly
  have ha : trim a = a := sf_trim_idempotent p
  have hc : trim (mul d qr.1) = mul d qr.1 := by
    change trim (trim (mulRaw d qr.1)) = trim (mulRaw d qr.1)
    exact sf_trim_idempotent _
  rw [ha, hc] at hcanon
  change trim p =
    mul (gcd (trim p) (derivative (trim p)))
      (if trim p = [] then [] else
        (divRem (trim p)
          (gcd (trim p) (derivative (trim p)))).1)
  rw [if_neg hp]
  exact hcanon

/-- The defining polynomial is nonzero whenever its trimmed
constant-first coefficient representation is nonempty. -/
private theorem sf_nonzero_polynomial (p : RatPolyArray)
    (hp : trim p ≠ []) : toPolynomial p ≠ 0 := by
  intro hz
  exact hp (sf_trim_nil_of_toPolynomial_zero p hz)

/-- The characteristic-zero derivative of a constant-first
coefficient list agrees with the derivative of its polynomial. -/
private theorem sf_toPolynomial_derivativeAux (k : ℕ) (p : RatPolyArray) :
    toPolynomial (derivativeAux k p) =
      Polynomial.C (k : ℚ) * toPolynomial p +
        Polynomial.X * (toPolynomial p).derivative := by
  induction p generalizing k with
  | nil =>
      simp [derivativeAux, toPolynomial]
  | cons a as ih =>
      change Polynomial.C ((k : ℚ) * a) +
          Polynomial.X * toPolynomial (derivativeAux (k + 1) as) =
        Polynomial.C (k : ℚ) *
          (Polynomial.C a + Polynomial.X * toPolynomial as) +
        Polynomial.X *
          (Polynomial.C a + Polynomial.X * toPolynomial as).derivative
      rw [ih (k + 1)]
      simp only [Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X,
        Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
      ring

private theorem sf_toPolynomial_derivative (p : RatPolyArray) :
    toPolynomial (derivative p) = (toPolynomial p).derivative := by
  cases p with
  | nil =>
      simp [derivative, toPolynomial, derivativeAux, trim]
  | cons a as =>
      change toPolynomial (trim (derivativeAux 1 as)) =
        (Polynomial.C a + Polynomial.X * toPolynomial as).derivative
      rw [toPolynomial_trim, sf_toPolynomial_derivativeAux]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X,
        Nat.cast_one, map_one, one_mul, zero_add]

/-- The root predicate is checked in the real polynomial obtained
by scalar extension along the rational-to-real map. -/
private noncomputable def sf_realPolynomial (p : RatPolyArray) :
    Polynomial ℝ := (toPolynomial p).map (algebraMap ℚ ℝ)

private theorem sf_realPolynomial_trim (p : RatPolyArray) :
    sf_realPolynomial (trim p) = sf_realPolynomial p := by
  unfold sf_realPolynomial
  rw [toPolynomial_trim]

private theorem sf_realPolynomial_mul (p q : RatPolyArray) :
    sf_realPolynomial (mul p q) =
      sf_realPolynomial p * sf_realPolynomial q := by
  unfold sf_realPolynomial
  rw [toPolynomial_mul, Polynomial.map_mul]

private theorem sf_realPolynomial_derivative (p : RatPolyArray) :
    sf_realPolynomial (derivative p) =
      (sf_realPolynomial p).derivative := by
  unfold sf_realPolynomial
  rw [sf_toPolynomial_derivative, Polynomial.derivative_map]

private theorem sf_evalReal_aeval (p : RatPolyArray) (x : ℝ) :
    evalReal p x = Polynomial.aeval x (toPolynomial p) := by
  induction p with
  | nil =>
      simp [evalReal, evalHorner, toPolynomial]
  | cons a as ih =>
      change (a : ℝ) + x * evalReal as x =
        Polynomial.aeval x
          (Polynomial.C a + Polynomial.X * toPolynomial as)
      rw [ih]
      simp

private theorem sf_realPolynomial_eval (p : RatPolyArray) (x : ℝ) :
    (sf_realPolynomial p).eval x = evalReal p x := by
  unfold sf_realPolynomial
  rw [Polynomial.eval_map_algebraMap]
  exact (sf_evalReal_aeval p x).symm

/-- A common divisor of a polynomial and its derivative cannot
contain the complete multiplicity of any nonzero polynomial root.
This lemma does not require the divisor itself to be a greatest
common divisor. -/
private theorem sf_root_of_common_derivative_divisor
    (P G S : Polynomial ℝ) (hP : P ≠ 0)
    (hFactor : P = G * S) (hDer : G ∣ P.derivative)
    (x : ℝ) (hx : P.IsRoot x) : S.IsRoot x := by
  by_contra hnot
  have hS : S.rootMultiplicity x = 0 :=
    Polynomial.rootMultiplicity_eq_zero hnot
  have hProd : G * S ≠ 0 := by
    rw [← hFactor]
    exact hP
  have hMul : P.rootMultiplicity x =
      G.rootMultiplicity x + S.rootMultiplicity x := by
    rw [hFactor, Polynomial.rootMultiplicity_mul hProd]
  have hDerNonzero : P.derivative ≠ 0 := by
    intro hz
    have hc : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_derivative_eq_zero hz
    have hrootC : (Polynomial.C (P.coeff 0)).eval x = 0 := by
      rw [← hc]
      exact hx
    have ha : P.coeff 0 = 0 := by simpa using hrootC
    exact hP (by rw [hc, ha]; simp)
  have hBound : G.rootMultiplicity x ≤
      P.derivative.rootMultiplicity x :=
    Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
      hDerNonzero hDer x
  have hDrop : P.derivative.rootMultiplicity x =
      P.rootMultiplicity x - 1 :=
    Polynomial.derivative_rootMultiplicity_of_root hx
  have hPos : 0 < P.rootMultiplicity x :=
    (Polynomial.rootMultiplicity_pos hP).mpr hx
  omega

/-- The executable quotient has precisely the same real roots as
the input polynomial, including repeated roots and nonrational roots. -/
theorem squarefreePart_real_roots
    (p : RatPolyArray) (hp : trim p ≠ []) (x : ℝ) :
    evalReal p x = 0 ↔ evalReal (squarefreePart p) x = 0 := by
  constructor
  · intro hroot
    let a := trim p
    let g := gcd a (derivative a)
    let s := squarefreePart p
    have hP : sf_realPolynomial a ≠ 0 := by
      unfold sf_realPolynomial
      apply (Polynomial.map_ne_zero_iff
        (FaithfulSMul.algebraMap_injective ℚ ℝ)).mpr
      apply sf_nonzero_polynomial
      change trim (trim p) ≠ []
      rw [sf_trim_idempotent]
      exact hp
    have hFactor : sf_realPolynomial a =
        sf_realPolynomial g * sf_realPolynomial s := by
      have hf := congrArg sf_realPolynomial (squarefreePart_divisibility p hp)
      rw [sf_realPolynomial_mul] at hf
      exact hf
    have hRight := extendedGcd_divides_right a (derivative a)
    have hDerFactor := congrArg sf_realPolynomial hRight
    rw [sf_realPolynomial_trim, sf_realPolynomial_mul,
      sf_realPolynomial_derivative] at hDerFactor
    have hDer : sf_realPolynomial g ∣
        (sf_realPolynomial a).derivative := by
      refine ⟨sf_realPolynomial
        (extendedGcd a (derivative a)).quotientRight, ?_⟩
      change (sf_realPolynomial a).derivative =
        sf_realPolynomial g *
          sf_realPolynomial
            (extendedGcd a (derivative a)).quotientRight
      calc
        (sf_realPolynomial a).derivative =
            sf_realPolynomial
              (extendedGcd a (derivative a)).quotientRight *
                sf_realPolynomial g := hDerFactor
        _ = _ := by ring
    have hIsRoot : (sf_realPolynomial a).IsRoot x := by
      change (sf_realPolynomial (trim p)).eval x = 0
      rw [sf_realPolynomial_eval, evalReal_trim]
      exact hroot
    have hResult := sf_root_of_common_derivative_divisor
      (sf_realPolynomial a) (sf_realPolynomial g)
      (sf_realPolynomial s) hP hFactor hDer x hIsRoot
    change (sf_realPolynomial s).eval x = 0 at hResult
    rw [sf_realPolynomial_eval] at hResult
    exact hResult
  · intro h
    exact evalReal_zero_of_squarefree_factor
      p (gcd (trim p) (derivative (trim p))) x
      (squarefreePart_divisibility p hp) h

/-- A nonzero polynomial cannot acquire the zero list as its
squarefree quotient. -/
theorem squarefreePart_nonempty
    (p : RatPolyArray) (hp : trim p ≠ []) :
    squarefreePart p ≠ [] := by
  intro hz
  have h := congrArg toPolynomial (squarefreePart_divisibility p hp)
  rw [toPolynomial_trim, toPolynomial_mul, hz] at h
  have hpoly : toPolynomial p = 0 := by
    simpa [toPolynomial] using h
  exact hp (sf_trim_nil_of_toPolynomial_zero p hpoly)

end T36RationalPolynomialArray
end Agafonov

#print axioms Agafonov.T36RationalPolynomialArray.squarefreePart_divisibility
#print axioms Agafonov.T36RationalPolynomialArray.squarefreePart_real_roots
#print axioms Agafonov.T36RationalPolynomialArray.squarefreePart_nonempty
