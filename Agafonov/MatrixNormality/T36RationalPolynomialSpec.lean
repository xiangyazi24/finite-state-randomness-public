import Agafonov.MatrixNormality.T36RationalPolynomialArray

/-!
# Rational polynomial specifications for Theorem 36

For Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36
(arXiv:2604.12457v1), the executable rational coefficient arrays
are related to polynomial identities through Horner evaluation.
Long division is verified by a recursion invariant and uniqueness
of the trimmed constant-first coefficient representation.
The extended-Euclidean and squarefree multiplicity arguments
are listed as remaining obligations.
-/

namespace Agafonov
namespace T36RationalPolynomialArray

/-- Subtraction preserves evaluation over the reals. -/
theorem evalReal_sub (p q : RatPolyArray) (x : ℝ) :
    evalReal (sub p q) x = evalReal p x - evalReal q x :=
  evalHorner_sub (algebraMap ℚ ℝ) x p q

/-- Scalar multiplication preserves evaluation over the reals. -/
theorem evalReal_scale (c : ℚ) (p : RatPolyArray) (x : ℝ) :
    evalReal (scale c p) x = (c : ℝ) * evalReal p x :=
  evalHorner_scale (algebraMap ℚ ℝ) x c p

/-- Shifting the coefficient array multiplies its evaluation by X. -/
private theorem horner_shift {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p : RatPolyArray) :
    evalHorner f x (shift p) = x * evalHorner f x p := by
  simp [shift, evalHorner]

/-- Horner evaluation of a concatenation, retaining the degree offset. -/
private theorem horner_append {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) :
    ∀ p q : RatPolyArray,
      evalHorner f x (p ++ q) =
        evalHorner f x p + x ^ p.length * evalHorner f x q := by
  intro p
  induction p with
  | nil =>
      intro q
      simp [evalHorner]
  | cons a as ih =>
      intro q
      change f a + x * evalHorner f x (as ++ q) =
        (f a + x * evalHorner f x as) +
          x ^ (as.length + 1) * evalHorner f x q
      rw [ih q, pow_succ]
      ring

/-- Split off the highest-degree coefficient in Horner evaluation. -/
private theorem horner_dropLast {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (p : RatPolyArray) :
    evalHorner f x p =
      evalHorner f x p.dropLast +
        f (lead p) * x ^ p.dropLast.length := by
  by_cases hp : p = []
  · subst p
    simp [evalHorner, lead]
  · have hconcat : p.dropLast ++ [p.getLast hp] = p :=
      List.dropLast_concat_getLast hp
    have hlead : lead p = p.getLast hp := by
      simp [lead, List.getLast?_eq_some_getLast hp]
    calc
      evalHorner f x p =
          evalHorner f x (p.dropLast ++ [p.getLast hp]) := by
        rw [hconcat]
      _ = evalHorner f x p.dropLast +
            x ^ p.dropLast.length * evalHorner f x [p.getLast hp] :=
        horner_append f x p.dropLast [p.getLast hp]
      _ = evalHorner f x p.dropLast +
            f (lead p) * x ^ p.dropLast.length := by
        rw [hlead]
        simp only [evalHorner, mul_zero, add_zero]
        ring

/-- Normalization of an array is idempotent. -/
private theorem trim_idempotent (p : RatPolyArray) :
    trim (trim p) = trim p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      by_cases h : trim as = [] ∧ a = 0
      · have hzero : trim (a :: as) = [] := by
          change (if trim as = [] ∧ a = 0 then [] else a :: trim as) = []
          rw [if_pos h]
        rw [hzero]
        rfl
      · have hcons : trim (a :: as) = a :: trim as := by
          change (if trim as = [] ∧ a = 0 then [] else a :: trim as) =
            a :: trim as
          rw [if_neg h]
        rw [hcons]
        change (if trim (trim as) = [] ∧ a = 0 then []
          else a :: trim (trim as)) = a :: trim as
        rw [ih, if_neg h]

/-- A nonzero trimmed polynomial has nonzero leading coefficient. -/
private theorem lead_trim_ne_zero :
    ∀ p : RatPolyArray, trim p ≠ [] → lead (trim p) ≠ 0 := by
  intro p
  induction p with
  | nil =>
      intro h
      exact False.elim (h rfl)
  | cons a as ih =>
      intro hp
      by_cases h : trim as = [] ∧ a = 0
      · have hzero : trim (a :: as) = [] := by
          change (if trim as = [] ∧ a = 0 then [] else a :: trim as) = []
          rw [if_pos h]
        exact False.elim (hp hzero)
      · have hcons : trim (a :: as) = a :: trim as := by
          change (if trim as = [] ∧ a = 0 then [] else a :: trim as) =
            a :: trim as
          rw [if_neg h]
        rw [hcons]
        cases hs : trim as with
        | nil =>
            have ha : a ≠ 0 := by
              intro ha
              exact h ⟨hs, ha⟩
            simpa [lead, hs] using ha
        | cons b bs =>
            have htail : lead (trim as) ≠ 0 := ih (by rw [hs]; simp)
            rw [hs] at htail
            change (a :: b :: bs).getLast?.getD 0 ≠ 0
            rw [List.getLast?_cons_of_ne_nil (by simp)]
            exact htail

/-- The only arrays mapped to the zero polynomial have empty trim. -/
private theorem trim_nil_of_toPolynomial_zero :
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

/-- Polynomial equality implies equality of canonical coefficient arrays. -/
private theorem trim_eq_of_toPolynomial_eq :
    ∀ p q : RatPolyArray,
      toPolynomial p = toPolynomial q → trim p = trim q := by
  intro p
  induction p with
  | nil =>
      intro q h
      have hq : toPolynomial q = 0 := by
        simpa [toPolynomial] using h.symm
      have htrim := trim_nil_of_toPolynomial_zero q hq
      simp [trim, htrim]
  | cons a as ih =>
      intro q h
      cases q with
      | nil =>
          have hp : toPolynomial (a :: as) = 0 := by
            simpa [toPolynomial] using h
          have htrim := trim_nil_of_toPolynomial_zero (a :: as) hp
          simpa [trim] using htrim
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

/-- The quotient times divisor plus remainder is invariant under
one coefficientwise long-division step. -/
private theorem horner_divStep {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (d : RatPolyArray)
    (_hd : 0 < d.length) (hLead : lead d ≠ 0)
    (a : ℚ) (qr : RatPolyArray × RatPolyArray)
    (hr : qr.2.length < d.length) :
    evalHorner f x (divStep d a qr).1 * evalHorner f x d +
        evalHorner f x (divStep d a qr).2 =
      x * (evalHorner f x qr.1 * evalHorner f x d) +
        evalHorner f x (a :: qr.2) := by
  let t : RatPolyArray := trim (a :: qr.2)
  have ht : evalHorner f x t = evalHorner f x (a :: qr.2) :=
    evalHorner_trim f x (a :: qr.2)
  have hlen : t.length ≤ d.length := by
    have h := trim_length_le (a :: qr.2)
    change t.length ≤ qr.2.length + 1 at h
    omega
  by_cases hlt : t.length < d.length
  · have hstep :
        divStep d a qr = (trim (shift qr.1), t) := by
      change (if t.length < d.length then
        (trim (shift qr.1), t) else
        (add (shift qr.1) [lead t / lead d],
          sub t.dropLast (scale (lead t / lead d) d.dropLast))) =
          (trim (shift qr.1), t)
      rw [if_pos hlt]
    rw [hstep]
    change evalHorner f x (trim (shift qr.1)) *
        evalHorner f x d + evalHorner f x t =
      x * (evalHorner f x qr.1 * evalHorner f x d) +
        evalHorner f x (a :: qr.2)
    rw [evalHorner_trim, horner_shift, ht]
    ring
  · let k : ℚ := lead t / lead d
    have hstep :
        divStep d a qr =
          (add (shift qr.1) [k],
            sub t.dropLast (scale k d.dropLast)) := by
      change (if t.length < d.length then
        (trim (shift qr.1), t) else
        (add (shift qr.1) [lead t / lead d],
          sub t.dropLast (scale (lead t / lead d) d.dropLast))) =
          (add (shift qr.1) [k],
            sub t.dropLast (scale k d.dropLast))
      rw [if_neg hlt]
    have hpow : t.dropLast.length = d.dropLast.length := by
      simp only [List.length_dropLast]
      omega
    have hkRat : k * lead d = lead t := by
      dsimp [k]
      exact div_mul_cancel₀ _ hLead
    have hk : f k * f (lead d) = f (lead t) := by
      rw [← map_mul, hkRat]
    have htop :
        evalHorner f x (sub t.dropLast (scale k d.dropLast)) =
          evalHorner f x t - f k * evalHorner f x d := by
      rw [evalHorner_sub, evalHorner_scale]
      have htt := horner_dropLast f x t
      have hdd := horner_dropLast f x d
      rw [htt, hdd, hpow, ← hk]
      ring
    rw [hstep]
    change evalHorner f x (add (shift qr.1) [k]) *
        evalHorner f x d +
        evalHorner f x (sub t.dropLast (scale k d.dropLast)) =
      x * (evalHorner f x qr.1 * evalHorner f x d) +
        evalHorner f x (a :: qr.2)
    rw [evalHorner_add, horner_shift, htop, ← ht]
    have hsingle : evalHorner f x [k] = f k := by
      simp [evalHorner]
    rw [hsingle]
    ring

/-- Horner invariant for the whole structurally recursive division. -/
private theorem horner_divRemAux {R : Type*} [CommRing R]
    (f : ℚ →+* R) (x : R) (d : RatPolyArray)
    (hd : 0 < d.length) (hLead : lead d ≠ 0) :
    ∀ p : RatPolyArray,
      evalHorner f x p =
        evalHorner f x (divRemAux d p).1 * evalHorner f x d +
          evalHorner f x (divRemAux d p).2 := by
  intro p
  induction p with
  | nil =>
      simp [divRemAux, evalHorner]
  | cons a as ih =>
      have hstep := horner_divStep f x d hd hLead a
        (divRemAux d as) (divRemAux_remainder_lt d hd as)
      change evalHorner f x (a :: as) =
        evalHorner f x (divStep d a (divRemAux d as)).1 *
          evalHorner f x d +
          evalHorner f x (divStep d a (divRemAux d as)).2
      calc
        evalHorner f x (a :: as) =
            f a + x * evalHorner f x as := rfl
        _ = x * (evalHorner f x (divRemAux d as).1 *
              evalHorner f x d) +
              evalHorner f x (a :: (divRemAux d as).2) := by
          rw [ih]
          change f a + x * (_ + _) = x * _ + (f a + x * _)
          ring
        _ = evalHorner f x (divStep d a (divRemAux d as)).1 *
              evalHorner f x d +
              evalHorner f x (divStep d a (divRemAux d as)).2 :=
          hstep.symm

/-- The executable Euclidean division identity at a rational point. -/
theorem divRem_evalRat_identity (p d : RatPolyArray)
    (hd : trim d ≠ []) (x : ℚ) :
    evalRat p x =
      evalRat (divRem p d).1 x * evalRat d x +
        evalRat (divRem p d).2 x := by
  have hdpos : 0 < (trim d).length :=
    List.length_pos_of_ne_nil hd
  have hlead : lead (trim d) ≠ 0 := lead_trim_ne_zero d hd
  have haux := horner_divRemAux (RingHom.id ℚ) x
    (trim d) hdpos hlead p
  have hqr : divRem p d =
      (trim (divRemAux (trim d) p).1,
        trim (divRemAux (trim d) p).2) := by
    simp [divRem, hd]
  rw [hqr]
  change evalHorner (RingHom.id ℚ) x p =
    evalHorner (RingHom.id ℚ) x
        (trim (divRemAux (trim d) p).1) *
      evalHorner (RingHom.id ℚ) x d +
        evalHorner (RingHom.id ℚ) x
          (trim (divRemAux (trim d) p).2)
  rw [evalHorner_trim, evalHorner_trim,
    ← evalHorner_trim (RingHom.id ℚ) x d]
  exact haux

/-- Literal division identity between canonically trimmed arrays. -/
theorem divRem_identity (p d : RatPolyArray)
    (hd : trim d ≠ []) :
    trim p = add (mul (divRem p d).1 d) (divRem p d).2 := by
  have hpoly :
      toPolynomial p =
        toPolynomial (add (mul (divRem p d).1 d) (divRem p d).2) := by
    apply Polynomial.funext
    intro x
    rw [toPolynomial_eval, toPolynomial_eval]
    calc
      evalRat p x =
          evalRat (divRem p d).1 x * evalRat d x +
            evalRat (divRem p d).2 x :=
        divRem_evalRat_identity p d hd x
      _ = evalRat
            (add (mul (divRem p d).1 d) (divRem p d).2) x := by
        change evalHorner (RingHom.id ℚ) x (divRem p d).1 *
            evalHorner (RingHom.id ℚ) x d +
            evalHorner (RingHom.id ℚ) x (divRem p d).2 =
          evalHorner (RingHom.id ℚ) x
            (add (mul (divRem p d).1 d) (divRem p d).2)
        rw [evalHorner_add, evalHorner_mul]
  calc
    trim p =
        trim (add (mul (divRem p d).1 d) (divRem p d).2) :=
      trim_eq_of_toPolynomial_eq p
        (add (mul (divRem p d).1 d) (divRem p d).2) hpoly
    _ = add (mul (divRem p d).1 d) (divRem p d).2 := by
      unfold add
      exact trim_idempotent _

/-- The structural quotient and remainder also satisfy the literal
identity for a canonical nonzero divisor. -/
theorem divRemAux_identity (d p : RatPolyArray)
    (hcanon : trim d = d) (hne : d ≠ []) :
    trim p = add (mul (divRemAux d p).1 d) (divRemAux d p).2 := by
  have hdpos : 0 < d.length := List.length_pos_of_ne_nil hne
  have hlead : lead d ≠ 0 := by
    have hh := lead_trim_ne_zero d (by rw [hcanon]; exact hne)
    rw [hcanon] at hh
    exact hh
  have hpoly :
      toPolynomial p =
        toPolynomial
          (add (mul (divRemAux d p).1 d) (divRemAux d p).2) := by
    apply Polynomial.funext
    intro x
    rw [toPolynomial_eval, toPolynomial_eval]
    calc
      evalRat p x =
          evalRat (divRemAux d p).1 x * evalRat d x +
            evalRat (divRemAux d p).2 x :=
        horner_divRemAux (RingHom.id ℚ) x d hdpos hlead p
      _ = evalRat
            (add (mul (divRemAux d p).1 d) (divRemAux d p).2) x := by
        change evalHorner (RingHom.id ℚ) x (divRemAux d p).1 *
            evalHorner (RingHom.id ℚ) x d +
            evalHorner (RingHom.id ℚ) x (divRemAux d p).2 =
          evalHorner (RingHom.id ℚ) x
            (add (mul (divRemAux d p).1 d) (divRemAux d p).2)
        rw [evalHorner_add, evalHorner_mul]
  calc
    trim p =
        trim (add (mul (divRemAux d p).1 d) (divRemAux d p).2) :=
      trim_eq_of_toPolynomial_eq p
        (add (mul (divRemAux d p).1 d) (divRemAux d p).2) hpoly
    _ = add (mul (divRemAux d p).1 d) (divRemAux d p).2 := by
      unfold add
      exact trim_idempotent _

/-- The long-division identity holds at arbitrary real points. -/
theorem divRem_evalReal_identity (p d : RatPolyArray)
    (hd : trim d ≠ []) (x : ℝ) :
    evalReal p x =
      evalReal (divRem p d).1 x * evalReal d x +
        evalReal (divRem p d).2 x := by
  have h := congrArg (fun z : RatPolyArray => evalReal z x)
    (divRem_identity p d hd)
  rw [evalReal_trim, evalReal_add, evalReal_mul] at h
  exact h

/-- Division by the zero array returns the original dividend. -/
theorem divRem_zero_divisor (p d : RatPolyArray)
    (hd : trim d = []) :
    divRem p d = ([], trim p) := by
  simp [divRem, hd]

/-- If both inputs are zero, the extended gcd array is empty. -/
theorem extendedGcd_g_nil_of_both_nil
    (p q : RatPolyArray) (hp : trim p = [])
    (hq : trim q = []) :
    (extendedGcd p q).g = [] := by
  simp [extendedGcd, hp, hq]

/-- The zero polynomial has empty squarefree part. -/
theorem squarefreePart_nil_of_trim_nil (p : RatPolyArray)
    (hp : trim p = []) :
    squarefreePart p = [] := by
  simp [squarefreePart, hp]

/-- Bézout identities imply that common real roots vanish in the gcd. -/
theorem evalReal_gcd_zero_of_bezout
    (p q : RatPolyArray)
    (hBezout :
      add (mul (extendedGcd p q).u p)
        (mul (extendedGcd p q).v q) = (extendedGcd p q).g)
    (x : ℝ) (hp : evalReal p x = 0) (hq : evalReal q x = 0) :
    evalReal (extendedGcd p q).g x = 0 := by
  calc
    evalReal (extendedGcd p q).g x =
        evalReal
          (add (mul (extendedGcd p q).u p)
            (mul (extendedGcd p q).v q)) x :=
      congrArg (fun z : RatPolyArray => evalReal z x) hBezout.symm
    _ = evalReal (extendedGcd p q).u x * evalReal p x +
          evalReal (extendedGcd p q).v x * evalReal q x := by
      rw [evalReal_add, evalReal_mul, evalReal_mul]
    _ = 0 := by rw [hp, hq]; ring

/-- Exhibited left divisibility transfers gcd zeros to the dividend. -/
theorem evalReal_left_zero_of_gcd_divisibility
    (p q : RatPolyArray)
    (hLeft :
      trim p =
        mul (extendedGcd p q).quotientLeft (extendedGcd p q).g)
    (x : ℝ) (hg : evalReal (extendedGcd p q).g x = 0) :
    evalReal p x = 0 := by
  calc
    evalReal p x = evalReal (trim p) x := (evalReal_trim p x).symm
    _ = evalReal
        (mul (extendedGcd p q).quotientLeft (extendedGcd p q).g) x :=
      congrArg (fun z : RatPolyArray => evalReal z x) hLeft
    _ = evalReal (extendedGcd p q).quotientLeft x *
          evalReal (extendedGcd p q).g x := evalReal_mul _ _ x
    _ = 0 := by rw [hg, mul_zero]

/-- Exhibited right divisibility transfers gcd zeros to the dividend. -/
theorem evalReal_right_zero_of_gcd_divisibility
    (p q : RatPolyArray)
    (hRight :
      trim q =
        mul (extendedGcd p q).quotientRight (extendedGcd p q).g)
    (x : ℝ) (hg : evalReal (extendedGcd p q).g x = 0) :
    evalReal q x = 0 := by
  calc
    evalReal q x = evalReal (trim q) x := (evalReal_trim q x).symm
    _ = evalReal
        (mul (extendedGcd p q).quotientRight (extendedGcd p q).g) x :=
      congrArg (fun z : RatPolyArray => evalReal z x) hRight
    _ = evalReal (extendedGcd p q).quotientRight x *
          evalReal (extendedGcd p q).g x := evalReal_mul _ _ x
    _ = 0 := by rw [hg, mul_zero]

/-- The three GCD certificate equations imply the common-root
equivalence over the real numbers. -/
theorem evalReal_gcd_iff_of_certificates
    (p q : RatPolyArray)
    (hBezout :
      add (mul (extendedGcd p q).u p)
        (mul (extendedGcd p q).v q) = (extendedGcd p q).g)
    (hLeft :
      trim p =
        mul (extendedGcd p q).quotientLeft (extendedGcd p q).g)
    (hRight :
      trim q =
        mul (extendedGcd p q).quotientRight (extendedGcd p q).g)
    (x : ℝ) :
    evalReal (extendedGcd p q).g x = 0 ↔
      evalReal p x = 0 ∧ evalReal q x = 0 := by
  constructor
  · intro hg
    exact ⟨evalReal_left_zero_of_gcd_divisibility p q hLeft x hg,
      evalReal_right_zero_of_gcd_divisibility p q hRight x hg⟩
  · rintro ⟨hp, hq⟩
    exact evalReal_gcd_zero_of_bezout p q hBezout x hp hq

/-- Given a factorization, every root of the squarefree factor
is also a root of the input polynomial. -/
theorem evalReal_zero_of_squarefree_factor
    (p r : RatPolyArray) (x : ℝ)
    (hFactor : trim p = mul r (squarefreePart p))
    (hs : evalReal (squarefreePart p) x = 0) :
    evalReal p x = 0 := by
  calc
    evalReal p x = evalReal (trim p) x := (evalReal_trim p x).symm
    _ = evalReal (mul r (squarefreePart p)) x :=
      congrArg (fun z : RatPolyArray => evalReal z x) hFactor
    _ = evalReal r x * evalReal (squarefreePart p) x :=
      evalReal_mul _ _ x
    _ = 0 := by rw [hs, mul_zero]

end T36RationalPolynomialArray
end Agafonov

#print axioms Agafonov.T36RationalPolynomialArray.evalReal_sub
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_scale
#print axioms Agafonov.T36RationalPolynomialArray.divRem_evalRat_identity
#print axioms Agafonov.T36RationalPolynomialArray.divRem_identity
#print axioms Agafonov.T36RationalPolynomialArray.divRemAux_identity
#print axioms Agafonov.T36RationalPolynomialArray.divRem_evalReal_identity
#print axioms Agafonov.T36RationalPolynomialArray.divRem_zero_divisor
#print axioms Agafonov.T36RationalPolynomialArray.extendedGcd_g_nil_of_both_nil
#print axioms Agafonov.T36RationalPolynomialArray.squarefreePart_nil_of_trim_nil
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_gcd_zero_of_bezout
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_left_zero_of_gcd_divisibility
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_right_zero_of_gcd_divisibility
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_gcd_iff_of_certificates
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_zero_of_squarefree_factor
