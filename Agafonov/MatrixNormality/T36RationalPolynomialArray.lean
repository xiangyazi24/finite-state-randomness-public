import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite

/-!
# Rational coefficient arrays for the exact backend of Theorem 36

For Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36
(arXiv:2604.12457v1), the common-root exact backend requires ordinary,
constant-first rational coefficient arrays. All arithmetic below uses
lists and rational arithmetic. The zero array is the empty list.

The Euclidean routines are structural in the dividend for one division
and well-founded in the length of the second argument for the gcd.
They never invoke a real-algebraic oracle or Polynomial in execution.
The polynomial mapping at the end is only a specification bridge.

This module contains the executable operations, the evaluation theorems for
addition, negation, scaling and multiplication, the termination measure of the
division and of the extended Euclidean algorithm, and the bridge to
`Polynomial ℚ`. The division identity, the Bezout identity and the
squarefree-part specification are proved in the next module of the backend.
-/

namespace Agafonov
namespace T36RationalPolynomialArray

abbrev RatPolyArray := List ℚ

/-- Remove zero coefficients at the high-degree end. -/
def trim : RatPolyArray → RatPolyArray
  | [] => []
  | a :: as =>
      let t := trim as
      if t = [] ∧ a = 0 then [] else a :: t

/-- The zero polynomial has degree zero by convention. -/
def degree (p : RatPolyArray) : ℕ := (trim p).length - 1

/-- Coefficient at a natural index, defaulting to zero. -/
def coeff (p : RatPolyArray) (i : ℕ) : ℚ := p.getD i 0

/-- Leading coefficient, defaulting to zero. -/
def lead (p : RatPolyArray) : ℚ := p.getLast?.getD 0

/-- Addition before trailing-zero normalization. -/
def addRaw : RatPolyArray → RatPolyArray → RatPolyArray
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addRaw xs ys

/-- Coefficientwise additive inverse. -/
def negRaw (p : RatPolyArray) : RatPolyArray := p.map (fun a => -a)

/-- Scalar multiplication before normalization. -/
def scaleRaw (c : ℚ) : RatPolyArray → RatPolyArray
  | [] => []
  | a :: as => (c * a) :: scaleRaw c as

/-- Addition in canonical constant-first representation. -/
def add (p q : RatPolyArray) : RatPolyArray := trim (addRaw p q)

/-- Negation in canonical constant-first representation. -/
def neg (p : RatPolyArray) : RatPolyArray := trim (negRaw p)

/-- Subtraction in canonical constant-first representation. -/
def sub (p q : RatPolyArray) : RatPolyArray := add p (neg q)

/-- Scalar multiplication in canonical constant-first representation. -/
def scale (c : ℚ) (p : RatPolyArray) : RatPolyArray :=
  trim (scaleRaw c p)

/-- Polynomial multiplication before normalization. -/
def mulRaw : RatPolyArray → RatPolyArray → RatPolyArray
  | [], _ => []
  | a :: as, b =>
      addRaw (scaleRaw a b) (0 :: mulRaw as b)

/-- Polynomial multiplication using only rational arithmetic. -/
def mul (p q : RatPolyArray) : RatPolyArray := trim (mulRaw p q)

/-- Ordinary Horner evaluation under a coefficient ring homomorphism. -/
def evalHorner {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) : RatPolyArray → R
  | [] => 0
  | a :: as => f a + x * evalHorner f x as

/-- Rational Horner evaluation. -/
def evalRat (p : RatPolyArray) (x : ℚ) : ℚ :=
  evalHorner (RingHom.id ℚ) x p

/-- Real Horner evaluation of a rational array. -/
noncomputable def evalReal (p : RatPolyArray) (x : ℝ) : ℝ :=
  evalHorner (algebraMap ℚ ℝ) x p

/-- Trimming preserves evaluation under any coefficient map. -/
theorem evalHorner_trim {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p : RatPolyArray) :
    evalHorner f x (trim p) = evalHorner f x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      change evalHorner f x
        (if trim as = [] ∧ a = 0 then [] else a :: trim as) =
          f a + x * evalHorner f x as
      by_cases h : trim as = [] ∧ a = 0
      · rw [if_pos h]
        rcases h with ⟨ht, ha⟩
        rw [ha, map_zero]
        simp only [zero_add]
        rw [← ih, ht]
        simp [evalHorner]
      · rw [if_neg h]
        change f a + x * evalHorner f x (trim as) =
          f a + x * evalHorner f x as
        rw [ih]

/-- Horner evaluation distributes over raw addition. -/
private theorem evalHorner_addRaw {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) :
    ∀ p q : RatPolyArray,
      evalHorner f x (addRaw p q) =
        evalHorner f x p + evalHorner f x q := by
  intro p
  induction p with
  | nil =>
      intro q
      simp [addRaw, evalHorner]
  | cons a as ih =>
      intro q
      cases q with
      | nil =>
          simp [addRaw, evalHorner]
      | cons b bs =>
          change f (a + b) + x * evalHorner f x (addRaw as bs) =
            (f a + x * evalHorner f x as) +
              (f b + x * evalHorner f x bs)
          rw [map_add, ih bs]
          ring

/-- Horner evaluation distributes over raw negation. -/
private theorem evalHorner_negRaw {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p : RatPolyArray) :
    evalHorner f x (negRaw p) = -evalHorner f x p := by
  induction p with
  | nil => simp [negRaw, evalHorner]
  | cons a as ih =>
      change f (-a) + x * evalHorner f x (negRaw as) =
        -(f a + x * evalHorner f x as)
      rw [map_neg, ih]
      ring

/-- Horner evaluation distributes over raw scalar multiplication. -/
private theorem evalHorner_scaleRaw {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (c : ℚ) (p : RatPolyArray) :
    evalHorner f x (scaleRaw c p) = f c * evalHorner f x p := by
  induction p with
  | nil => simp [scaleRaw, evalHorner]
  | cons a as ih =>
      change f (c * a) + x * evalHorner f x (scaleRaw c as) =
        f c * (f a + x * evalHorner f x as)
      rw [map_mul, ih]
      ring

/-- Horner evaluation distributes over raw multiplication. -/
private theorem evalHorner_mulRaw {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (q : RatPolyArray) :
    ∀ p : RatPolyArray,
      evalHorner f x (mulRaw p q) =
        evalHorner f x p * evalHorner f x q := by
  intro p
  induction p with
  | nil => simp [mulRaw, evalHorner]
  | cons a as ih =>
      change evalHorner f x
          (addRaw (scaleRaw a q) (0 :: mulRaw as q)) =
        (f a + x * evalHorner f x as) * evalHorner f x q
      rw [evalHorner_addRaw, evalHorner_scaleRaw]
      change f a * evalHorner f x q +
        (f 0 + x * evalHorner f x (mulRaw as q)) =
        (f a + x * evalHorner f x as) * evalHorner f x q
      rw [map_zero, zero_add, ih]
      ring

/-- Normalized addition has the expected evaluation. -/
theorem evalHorner_add {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p q : RatPolyArray) :
    evalHorner f x (add p q) =
      evalHorner f x p + evalHorner f x q := by
  rw [add, evalHorner_trim, evalHorner_addRaw]

/-- Normalized negation has the expected evaluation. -/
theorem evalHorner_neg {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p : RatPolyArray) :
    evalHorner f x (neg p) = -evalHorner f x p := by
  rw [neg, evalHorner_trim, evalHorner_negRaw]

/-- Normalized scalar multiplication has the expected evaluation. -/
theorem evalHorner_scale {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (c : ℚ) (p : RatPolyArray) :
    evalHorner f x (scale c p) = f c * evalHorner f x p := by
  rw [scale, evalHorner_trim, evalHorner_scaleRaw]

/-- Normalized subtraction has the expected evaluation. -/
theorem evalHorner_sub {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p q : RatPolyArray) :
    evalHorner f x (sub p q) =
      evalHorner f x p - evalHorner f x q := by
  rw [sub, evalHorner_add, evalHorner_neg]
  ring

/-- Normalized multiplication has the expected evaluation. -/
theorem evalHorner_mul {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p q : RatPolyArray) :
    evalHorner f x (mul p q) =
      evalHorner f x p * evalHorner f x q := by
  rw [mul, evalHorner_trim, evalHorner_mulRaw]

/-- Addition is sound for the real evaluation used by the exact backend. -/
theorem evalReal_add (p q : RatPolyArray) (x : ℝ) :
    evalReal (add p q) x = evalReal p x + evalReal q x :=
  evalHorner_add (algebraMap ℚ ℝ) x p q

/-- Negation is sound at every real input. -/
theorem evalReal_neg (p : RatPolyArray) (x : ℝ) :
    evalReal (neg p) x = -evalReal p x :=
  evalHorner_neg (algebraMap ℚ ℝ) x p

/-- Multiplication is sound at every real input. -/
theorem evalReal_mul (p q : RatPolyArray) (x : ℝ) :
    evalReal (mul p q) x = evalReal p x * evalReal q x :=
  evalHorner_mul (algebraMap ℚ ℝ) x p q

/-- Trimming does not change the real polynomial function. -/
theorem evalReal_trim (p : RatPolyArray) (x : ℝ) :
    evalReal (trim p) x = evalReal p x :=
  evalHorner_trim (algebraMap ℚ ℝ) x p

/-- The length of a trimmed array never exceeds the input length. -/
theorem trim_length_le (p : RatPolyArray) :
    (trim p).length ≤ p.length := by
  induction p with
  | nil => simp [trim]
  | cons a as ih =>
      change (if trim as = [] ∧ a = 0 then ([] : RatPolyArray)
        else a :: trim as).length ≤ (a :: as).length
      by_cases h : trim as = [] ∧ a = 0
      · rw [if_pos h]
        simp
      · rw [if_neg h]
        simp only [List.length_cons]
        omega

/-- Raw addition has the maximum of the two coefficient lengths. -/
private theorem addRaw_length (p q : RatPolyArray) :
    (addRaw p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addRaw]
  | cons a as ih =>
      cases q with
      | nil => simp [addRaw]
      | cons b bs =>
          simp only [addRaw, List.length_cons]
          rw [ih bs]
          omega

/-- Scalar multiplication preserves raw coefficient length. -/
private theorem scaleRaw_length (c : ℚ) (p : RatPolyArray) :
    (scaleRaw c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp [scaleRaw, ih]

/-- Canonical addition never increases the maximum coefficient length. -/
theorem add_length_le (p q : RatPolyArray) :
    (add p q).length ≤ max p.length q.length := by
  exact (trim_length_le (addRaw p q)).trans_eq (addRaw_length p q)

/-- Canonical scalar multiplication cannot increase coefficient length. -/
theorem scale_length_le (c : ℚ) (p : RatPolyArray) :
    (scale c p).length ≤ p.length := by
  exact (trim_length_le (scaleRaw c p)).trans_eq (scaleRaw_length c p)

/-- Canonical subtraction cannot increase the maximum coefficient length. -/
theorem sub_length_le (p q : RatPolyArray) :
    (sub p q).length ≤ max p.length q.length := by
  have hneg : (neg q).length ≤ q.length := by
    calc
      (neg q).length ≤ (negRaw q).length := trim_length_le _
      _ = q.length := by simp [negRaw]
  exact (add_length_le p (neg q)).trans
    (max_le_max le_rfl hneg)

/-- One index shift; this is multiplication by the indeterminate. -/
def shift (p : RatPolyArray) : RatPolyArray := 0 :: p

/-- A single-step reduction in a coefficientwise long division.
The high coefficient is removed by construction. -/
def divStep (d : RatPolyArray) (a : ℚ)
    (qr : RatPolyArray × RatPolyArray) :
    RatPolyArray × RatPolyArray :=
  let t := trim (a :: qr.2)
  if t.length < d.length then
    (trim (shift qr.1), t)
  else
    let k := lead t / lead d
    (add (shift qr.1) [k],
      sub t.dropLast (scale k d.dropLast))

/-- Long division by processing the dividend from highest coefficients
to lowest coefficients. This recursion is structural on the dividend. -/
def divRemAux (d : RatPolyArray) :
    RatPolyArray → RatPolyArray × RatPolyArray
  | [] => ([], [])
  | a :: as => divStep d a (divRemAux d as)

/-- Executable quotient and remainder. Division by the zero array
is totalized as quotient zero and remainder the original polynomial.
A nonzero divisor is first canonicalized. -/
def divRem (p d : RatPolyArray) : RatPolyArray × RatPolyArray :=
  let divisor := trim d
  if divisor = [] then
    ([], trim p)
  else
    let qr := divRemAux divisor p
    (trim qr.1, trim qr.2)

/-- Each division step retains a remainder shorter than a nonempty divisor,
provided the previous remainder was shorter. -/
private theorem divStep_remainder_lt (d : RatPolyArray) (hd : 0 < d.length)
    (a : ℚ) (qr : RatPolyArray × RatPolyArray)
    (hr : qr.2.length < d.length) :
    (divStep d a qr).2.length < d.length := by
  obtain ⟨t, htd⟩ : ∃ t, t = trim (a :: qr.2) := ⟨_, rfl⟩
  have hdiv : divStep d a qr =
      if t.length < d.length then (trim (shift qr.1), t) else
        (add (shift qr.1) [lead t / lead d],
          sub t.dropLast (scale (lead t / lead d) d.dropLast)) := by
    subst htd
    rfl
  have ht : t.length ≤ d.length := by
    have hh := trim_length_le (a :: qr.2)
    rw [← htd] at hh
    change t.length ≤ qr.2.length + 1 at hh
    omega
  rw [hdiv]
  by_cases h : t.length < d.length
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    dsimp only
    have hs : (sub t.dropLast
        (scale (lead t / lead d) d.dropLast)).length ≤
        max t.dropLast.length
          (scale (lead t / lead d) d.dropLast).length :=
      sub_length_le _ _
    have hc := scale_length_le (lead t / lead d) d.dropLast
    simp only [List.length_dropLast] at hs hc
    omega

/-- Every recursively computed remainder is shorter than a nonempty divisor. -/
theorem divRemAux_remainder_lt (d : RatPolyArray) (hd : 0 < d.length)
    (p : RatPolyArray) :
    (divRemAux d p).2.length < d.length := by
  induction p with
  | nil =>
      change 0 < d.length
      exact hd
  | cons a as ih =>
      change (divStep d a (divRemAux d as)).2.length < d.length
      exact divStep_remainder_lt d hd a (divRemAux d as) ih

/-- The output remainder is shorter than the canonical nonzero divisor. -/
theorem divRem_remainder_lt (p d : RatPolyArray)
    (hd : trim d ≠ []) :
    (divRem p d).2.length < (trim d).length := by
  have hdpos : 0 < (trim d).length := List.length_pos_of_ne_nil hd
  have hdiv : divRem p d =
      (trim (divRemAux (trim d) p).1, trim (divRemAux (trim d) p).2) := by
    unfold divRem
    simp only [if_neg hd]
  rw [hdiv]
  exact (trim_length_le (divRemAux (trim d) p).2).trans_lt
    (divRemAux_remainder_lt (trim d) hdpos p)

/-- The extended Euclidean tuple carries a monic candidate gcd,
Bézout cofactors and two candidate divisibility quotients. -/
structure GcdData where
  g : RatPolyArray
  u : RatPolyArray
  v : RatPolyArray
  quotientLeft : RatPolyArray
  quotientRight : RatPolyArray

/-- Extended Euclid. Its recursive call is justified by the strict
remainder-length theorem, not by an arbitrary fuel budget. -/
def extendedGcd (p q : RatPolyArray) : GcdData :=
  if trim q = [] then
    let a := trim p
    if a = [] then
      ⟨[], [], [], [], []⟩
    else
      let c := lead a
      ⟨scale c⁻¹ a, [c⁻¹], [], [c], []⟩
  else
    let qr := divRem p q
    let z := extendedGcd q qr.2
    { g := z.g
      u := z.v
      v := sub z.u (mul qr.1 z.v)
      quotientLeft := add (mul qr.1 z.quotientLeft) z.quotientRight
      quotientRight := z.quotientLeft }
termination_by (trim q).length
decreasing_by
  rename_i hq
  have hlt := divRem_remainder_lt p q hq
  exact lt_of_le_of_lt (trim_length_le (divRem p q).2) hlt

/-- The candidate monic gcd obtained from extended Euclid. -/
def gcd (p q : RatPolyArray) : RatPolyArray :=
  (extendedGcd p q).g

/-- A coefficientwise derivative, starting with the coefficient of X. -/
def derivativeAux (k : ℕ) : RatPolyArray → RatPolyArray
  | [] => []
  | a :: as => ((k : ℚ) * a) :: derivativeAux (k + 1) as

/-- Formal derivative of a constant-first rational coefficient array. -/
def derivative (p : RatPolyArray) : RatPolyArray :=
  trim (derivativeAux 1 p.tail)

/-- Quotient by the Euclidean gcd of a polynomial and its derivative.
The zero-polynomial branch returns the zero array. -/
def squarefreePart (p : RatPolyArray) : RatPolyArray :=
  let a := trim p
  if a = [] then [] else
    (divRem a (gcd a (derivative a))).1

/-- Proof-only mapping to Mathlib's polynomial representation.
None of the executable coefficient operations uses this type. -/
noncomputable def toPolynomial : RatPolyArray → Polynomial ℚ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * toPolynomial as

/-- The Mathlib bridge evaluates to the same rational Horner expression. -/
theorem toPolynomial_eval (p : RatPolyArray) (x : ℚ) :
    (toPolynomial p).eval x = evalRat p x := by
  induction p with
  | nil => simp [toPolynomial, evalRat, evalHorner]
  | cons a as ih =>
      simp [toPolynomial, evalRat, evalHorner, ih]

/-- Trimming is invisible to the Mathlib polynomial bridge. -/
theorem toPolynomial_trim (p : RatPolyArray) :
    toPolynomial (trim p) = toPolynomial p := by
  apply Polynomial.funext
  intro x
  rw [toPolynomial_eval, toPolynomial_eval]
  exact evalHorner_trim (RingHom.id ℚ) x p

/-- The bridge respects polynomial addition. -/
theorem toPolynomial_add (p q : RatPolyArray) :
    toPolynomial (add p q) = toPolynomial p + toPolynomial q := by
  apply Polynomial.funext
  intro x
  rw [toPolynomial_eval, Polynomial.eval_add,
    toPolynomial_eval, toPolynomial_eval]
  exact evalHorner_add (RingHom.id ℚ) x p q

/-- The bridge respects polynomial negation. -/
theorem toPolynomial_neg (p : RatPolyArray) :
    toPolynomial (neg p) = -toPolynomial p := by
  apply Polynomial.funext
  intro x
  rw [toPolynomial_eval, Polynomial.eval_neg, toPolynomial_eval]
  exact evalHorner_neg (RingHom.id ℚ) x p

/-- The bridge respects polynomial multiplication. -/
theorem toPolynomial_mul (p q : RatPolyArray) :
    toPolynomial (mul p q) = toPolynomial p * toPolynomial q := by
  apply Polynomial.funext
  intro x
  rw [toPolynomial_eval, Polynomial.eval_mul,
    toPolynomial_eval, toPolynomial_eval]
  exact evalHorner_mul (RingHom.id ℚ) x p q

end T36RationalPolynomialArray
end Agafonov

#print axioms Agafonov.T36RationalPolynomialArray.evalHorner_trim
#print axioms Agafonov.T36RationalPolynomialArray.evalHorner_add
#print axioms Agafonov.T36RationalPolynomialArray.evalHorner_neg
#print axioms Agafonov.T36RationalPolynomialArray.evalHorner_scale
#print axioms Agafonov.T36RationalPolynomialArray.evalHorner_sub
#print axioms Agafonov.T36RationalPolynomialArray.evalHorner_mul
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_add
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_neg
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_mul
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_trim
#print axioms Agafonov.T36RationalPolynomialArray.trim_length_le
#print axioms Agafonov.T36RationalPolynomialArray.add_length_le
#print axioms Agafonov.T36RationalPolynomialArray.scale_length_le
#print axioms Agafonov.T36RationalPolynomialArray.sub_length_le
#print axioms Agafonov.T36RationalPolynomialArray.divRemAux_remainder_lt
#print axioms Agafonov.T36RationalPolynomialArray.divRem_remainder_lt
#print axioms Agafonov.T36RationalPolynomialArray.toPolynomial_eval
#print axioms Agafonov.T36RationalPolynomialArray.toPolynomial_trim
#print axioms Agafonov.T36RationalPolynomialArray.toPolynomial_add
#print axioms Agafonov.T36RationalPolynomialArray.toPolynomial_neg
#print axioms Agafonov.T36RationalPolynomialArray.toPolynomial_mul
