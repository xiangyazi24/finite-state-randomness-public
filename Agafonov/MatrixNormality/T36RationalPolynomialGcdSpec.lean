import Agafonov.MatrixNormality.T36RationalPolynomialSpec

/-!
# Extended Euclidean certificates for Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36
(arXiv:2604.12457v1, pp. 33--35).

The extended Euclidean computation on rational coefficient lists
produces a Bézout pair and divisibility quotients. The argument
uses strong induction on the length of the trimmed second input.
A polynomial equality is converted back to a literal equality of
canonical coefficient arrays.
-/

namespace Agafonov
namespace T36RationalPolynomialArray

/-- Normalizing a polynomial array twice has no further effect. -/
private theorem gcd_trim_idempotent (p : RatPolyArray) :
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

/-- Trimming detects precisely the zero polynomial. -/
private theorem gcd_trim_nil_of_toPolynomial_zero :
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

/-- The polynomial bridge is injective after canonical trimming. -/
private theorem gcd_trim_eq_of_toPolynomial_eq :
    ∀ p q : RatPolyArray,
      toPolynomial p = toPolynomial q → trim p = trim q := by
  intro p
  induction p with
  | nil =>
      intro q h
      have hq : toPolynomial q = 0 := by
        simpa [toPolynomial] using h.symm
      have htrim := gcd_trim_nil_of_toPolynomial_zero q hq
      simp [trim, htrim]
  | cons a as ih =>
      intro q h
      cases q with
      | nil =>
          have hp : toPolynomial (a :: as) = 0 := by
            simpa [toPolynomial] using h
          have htrim := gcd_trim_nil_of_toPolynomial_zero (a :: as) hp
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

/-- Array scaling represents multiplication by a constant polynomial. -/
theorem gcd_toPolynomial_scale (c : ℚ) (p : RatPolyArray) :
    toPolynomial (scale c p) = Polynomial.C c * toPolynomial p := by
  apply Polynomial.funext
  intro x
  rw [toPolynomial_eval, Polynomial.eval_mul,
    Polynomial.eval_C, toPolynomial_eval]
  change evalHorner (RingHom.id ℚ) x (scale c p) =
    (RingHom.id ℚ) c * evalHorner (RingHom.id ℚ) x p
  exact evalHorner_scale (RingHom.id ℚ) x c p

/-- Array subtraction represents subtraction of polynomials. -/
theorem gcd_toPolynomial_sub (p q : RatPolyArray) :
    toPolynomial (sub p q) = toPolynomial p - toPolynomial q := by
  change toPolynomial (add p (neg q)) =
    toPolynomial p - toPolynomial q
  rw [toPolynomial_add, toPolynomial_neg]
  ring

/-- A one-coefficient array denotes the corresponding constant. -/
private theorem gcd_toPolynomial_singleton (c : ℚ) :
    toPolynomial [c] = Polynomial.C c := by
  simp [toPolynomial]

/-- A nonzero canonical list has a nonzero final coefficient. -/
private theorem gcd_lead_trim_ne_zero :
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

/-- Scaling preserves whether a coefficient array is empty. -/
private theorem gcd_scaleRaw_nil_iff (c : ℚ) (p : RatPolyArray) :
    scaleRaw c p = [] ↔ p = [] := by
  cases p with
  | nil => simp [scaleRaw]
  | cons a as => simp [scaleRaw]

/-- A nonzero rational scale commutes with canonical trimming. -/
private theorem gcd_trim_scaleRaw (c : ℚ) (hc : c ≠ 0)
    (p : RatPolyArray) :
    trim (scaleRaw c p) = scaleRaw c (trim p) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      change
        (if trim (scaleRaw c as) = [] ∧ c * a = 0 then []
          else c * a :: trim (scaleRaw c as)) =
          scaleRaw c (if trim as = [] ∧ a = 0 then []
            else a :: trim as)
      rw [ih]
      have hiff :
          (scaleRaw c (trim as) = [] ∧ c * a = 0) ↔
            (trim as = [] ∧ a = 0) := by
        constructor
        · rintro ⟨hs, ha⟩
          exact ⟨(gcd_scaleRaw_nil_iff c (trim as)).mp hs,
            (mul_eq_zero.mp ha).resolve_left hc⟩
        · rintro ⟨hs, ha⟩
          simp [hs, ha, scaleRaw]
      by_cases h : trim as = [] ∧ a = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
        rfl
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        rfl

/-- Raw scaling multiplies the final coefficient by the scalar. -/
private theorem gcd_lead_scaleRaw (c : ℚ) :
    ∀ p : RatPolyArray, lead (scaleRaw c p) = c * lead p := by
  intro p
  induction p with
  | nil => simp [lead, scaleRaw]
  | cons a as ih =>
      cases as with
      | nil =>
          simp [lead, scaleRaw]
      | cons b bs =>
          have hleft :
              (scaleRaw c (a :: b :: bs)).getLast? =
                (scaleRaw c (b :: bs)).getLast? := by
            change (c * a :: scaleRaw c (b :: bs)).getLast? =
              (scaleRaw c (b :: bs)).getLast?
            exact List.getLast?_cons_of_ne_nil (by simp [scaleRaw])
          have hright :
              (a :: b :: bs).getLast? = (b :: bs).getLast? :=
            List.getLast?_cons_of_ne_nil (by simp)
          change (scaleRaw c (a :: b :: bs)).getLast?.getD 0 =
            c * (a :: b :: bs).getLast?.getD 0
          rw [hleft, hright]
          exact ih

/-- Dividing by the nonzero leading coefficient makes the canonical
polynomial monic. -/
private theorem gcd_scale_inverse_monic (a : RatPolyArray)
    (ha : trim a = a) (hne : a ≠ []) :
    lead (scale (lead a)⁻¹ a) = 1 := by
  let c := lead a
  have hc : c ≠ 0 := by
    have hh := gcd_lead_trim_ne_zero a (by rw [ha]; exact hne)
    rw [ha] at hh
    exact hh
  change lead (trim (scaleRaw c⁻¹ a)) = 1
  rw [gcd_trim_scaleRaw c⁻¹ (inv_ne_zero hc) a, ha]
  rw [gcd_lead_scaleRaw]
  exact inv_mul_cancel₀ hc

/-- The polynomial form of the five extended-Euclidean certificates.
The last two conjuncts assert canonicality and monicity. -/
private def gcdPolySpec (p q : RatPolyArray) : Prop :=
  let z := extendedGcd p q
  (toPolynomial z.u * toPolynomial p +
      toPolynomial z.v * toPolynomial q = toPolynomial z.g) ∧
    (toPolynomial z.quotientLeft * toPolynomial z.g = toPolynomial p) ∧
    (toPolynomial z.quotientRight * toPolynomial z.g = toPolynomial q) ∧
    trim z.g = z.g ∧
    (trim p ≠ [] ∨ trim q ≠ [] → lead z.g = 1)

/-- Strong induction on the trimmed second operand proves the
polynomial Bézout and divisibility certificates simultaneously. -/
private theorem gcd_polySpec_aux (n : ℕ) :
    ∀ p q : RatPolyArray, (trim q).length = n →
      gcdPolySpec p q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro p q hn
      by_cases hq : trim q = []
      · by_cases hp : trim p = []
        · have hpzero : toPolynomial p = 0 := by
            rw [← toPolynomial_trim p, hp]
            rfl
          have hqzero : toPolynomial q = 0 := by
            rw [← toPolynomial_trim q, hq]
            rfl
          have hstep : extendedGcd p q =
              (⟨[], [], [], [], []⟩ : GcdData) := by
            simp [extendedGcd, hq, hp]
          unfold gcdPolySpec
          rw [hstep]
          simp [hpzero, hqzero, toPolynomial, trim, lead, hp, hq]
        · let a : RatPolyArray := trim p
          let c : ℚ := lead a
          have ha : a ≠ [] := hp
          have hcanon : trim a = a := gcd_trim_idempotent p
          have hc : c ≠ 0 := by
            have hh := gcd_lead_trim_ne_zero p hp
            exact hh
          have hpPoly : toPolynomial a = toPolynomial p :=
            toPolynomial_trim p
          have hqPoly : toPolynomial q = 0 := by
            rw [← toPolynomial_trim q, hq]
            rfl
          have hstep : extendedGcd p q =
              { g := scale c⁻¹ a, u := [c⁻¹], v := [],
                quotientLeft := [c], quotientRight := [] } := by
            simp [extendedGcd, hq, hp, a, c]
          unfold gcdPolySpec
          rw [hstep]
          dsimp only [GcdData.g, GcdData.u, GcdData.v,
            GcdData.quotientLeft, GcdData.quotientRight]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [gcd_toPolynomial_scale, ← hpPoly]
            simp [toPolynomial]
          · rw [gcd_toPolynomial_scale, ← hpPoly,
              gcd_toPolynomial_singleton]
            calc
              Polynomial.C c *
                  (Polynomial.C c⁻¹ * toPolynomial a) =
                Polynomial.C (c * c⁻¹) * toPolynomial a := by
                  rw [← mul_assoc, ← Polynomial.C_mul]
              _ = toPolynomial a := by
                rw [mul_inv_cancel₀ hc]
                simp
          · rw [hqPoly]
            simp [toPolynomial]
          · exact gcd_trim_idempotent _
          · intro _
            exact gcd_scale_inverse_monic a hcanon ha
      · let qr := divRem p q
        let z := extendedGcd q qr.2
        have hlt : (trim qr.2).length < n := by
          calc
            (trim qr.2).length ≤ qr.2.length := trim_length_le _
            _ < (trim q).length := divRem_remainder_lt p q hq
            _ = n := hn
        obtain ⟨hzBez, hzLeft, hzRight, hzCanon, hzMonic⟩ :=
          ih (trim qr.2).length hlt q qr.2 rfl
        have hDiv :
            toPolynomial p =
              toPolynomial qr.1 * toPolynomial q +
                toPolynomial qr.2 := by
          have hh := congrArg toPolynomial (divRem_identity p q hq)
          rw [toPolynomial_trim, toPolynomial_add,
            toPolynomial_mul] at hh
          exact hh
        have hstep : extendedGcd p q =
            { g := z.g
              u := z.v
              v := sub z.u (mul qr.1 z.v)
              quotientLeft := add (mul qr.1 z.quotientLeft) z.quotientRight
              quotientRight := z.quotientLeft } := by
          rw [extendedGcd]
          simp only [if_neg hq]
          rfl
        unfold gcdPolySpec
        rw [hstep]
        dsimp only [GcdData.g, GcdData.u, GcdData.v,
          GcdData.quotientLeft, GcdData.quotientRight]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · calc
            toPolynomial z.v * toPolynomial p +
                toPolynomial (sub z.u (mul qr.1 z.v)) *
                  toPolynomial q =
              toPolynomial z.u * toPolynomial q +
                toPolynomial z.v * toPolynomial qr.2 := by
                  rw [gcd_toPolynomial_sub, toPolynomial_mul, hDiv]
                  ring
            _ = toPolynomial z.g := hzBez
        · rw [toPolynomial_add, toPolynomial_mul]
          calc
            (toPolynomial qr.1 * toPolynomial z.quotientLeft +
                toPolynomial z.quotientRight) * toPolynomial z.g =
              toPolynomial qr.1 *
                  (toPolynomial z.quotientLeft * toPolynomial z.g) +
                toPolynomial z.quotientRight * toPolynomial z.g := by
                  ring
            _ = toPolynomial qr.1 * toPolynomial q +
                  toPolynomial qr.2 := by rw [hzLeft, hzRight]
            _ = toPolynomial p := hDiv.symm
        · exact hzLeft
        · exact hzCanon
        · intro _
          exact hzMonic (Or.inl hq)

/-- The extended Euclidean algorithm has polynomial Bézout,
divisibility, canonicality, and monicity certificates. -/
private theorem gcd_polySpec (p q : RatPolyArray) :
    gcdPolySpec p q :=
  gcd_polySpec_aux (trim q).length p q rfl

/-- The committed Bézout coefficients satisfy the literal
normalized rational-array identity. -/
theorem extendedGcd_bezout (p q : RatPolyArray) :
    add (mul (extendedGcd p q).u p)
      (mul (extendedGcd p q).v q) = (extendedGcd p q).g := by
  obtain ⟨hBez, _, _, hCanon, _⟩ := gcd_polySpec p q
  have hPoly :
      toPolynomial
        (add (mul (extendedGcd p q).u p)
          (mul (extendedGcd p q).v q)) =
        toPolynomial (extendedGcd p q).g := by
    rw [toPolynomial_add, toPolynomial_mul, toPolynomial_mul]
    exact hBez
  have hh := gcd_trim_eq_of_toPolynomial_eq
    (add (mul (extendedGcd p q).u p)
      (mul (extendedGcd p q).v q))
    (extendedGcd p q).g hPoly
  have hLeft :
      trim (add (mul (extendedGcd p q).u p)
        (mul (extendedGcd p q).v q)) =
      add (mul (extendedGcd p q).u p)
        (mul (extendedGcd p q).v q) := by
    unfold add
    exact gcd_trim_idempotent _
  rw [hLeft, hCanon] at hh
  exact hh

/-- The left input is the exhibited left quotient times the GCD. -/
theorem extendedGcd_divides_left (p q : RatPolyArray) :
    trim p =
      mul (extendedGcd p q).quotientLeft (extendedGcd p q).g := by
  obtain ⟨_, hDiv, _, _, _⟩ := gcd_polySpec p q
  have hPoly :
      toPolynomial p =
        toPolynomial
          (mul (extendedGcd p q).quotientLeft
            (extendedGcd p q).g) := by
    rw [toPolynomial_mul]
    exact hDiv.symm
  have hh := gcd_trim_eq_of_toPolynomial_eq p
    (mul (extendedGcd p q).quotientLeft (extendedGcd p q).g) hPoly
  calc
    trim p =
        trim (mul (extendedGcd p q).quotientLeft
          (extendedGcd p q).g) := hh
    _ = mul (extendedGcd p q).quotientLeft
          (extendedGcd p q).g := by
      unfold mul
      exact gcd_trim_idempotent _

/-- The right input is the exhibited right quotient times the GCD. -/
theorem extendedGcd_divides_right (p q : RatPolyArray) :
    trim q =
      mul (extendedGcd p q).quotientRight (extendedGcd p q).g := by
  obtain ⟨_, _, hDiv, _, _⟩ := gcd_polySpec p q
  have hPoly :
      toPolynomial q =
        toPolynomial
          (mul (extendedGcd p q).quotientRight
            (extendedGcd p q).g) := by
    rw [toPolynomial_mul]
    exact hDiv.symm
  have hh := gcd_trim_eq_of_toPolynomial_eq q
    (mul (extendedGcd p q).quotientRight (extendedGcd p q).g) hPoly
  calc
    trim q =
        trim (mul (extendedGcd p q).quotientRight
          (extendedGcd p q).g) := hh
    _ = mul (extendedGcd p q).quotientRight
          (extendedGcd p q).g := by
      unfold mul
      exact gcd_trim_idempotent _

/-- The nonzero computed GCD is monic. -/
theorem extendedGcd_monic (p q : RatPolyArray)
    (h : trim p ≠ [] ∨ trim q ≠ []) :
    lead (extendedGcd p q).g = 1 :=
  (gcd_polySpec p q).2.2.2.2 h

/-- The computed GCD has precisely the common real zero set. -/
theorem evalReal_gcd_iff (p q : RatPolyArray) (x : ℝ) :
    evalReal (extendedGcd p q).g x = 0 ↔
      evalReal p x = 0 ∧ evalReal q x = 0 :=
  evalReal_gcd_iff_of_certificates p q
    (extendedGcd_bezout p q)
    (extendedGcd_divides_left p q)
    (extendedGcd_divides_right p q) x

end T36RationalPolynomialArray
end Agafonov

#print axioms Agafonov.T36RationalPolynomialArray.gcd_toPolynomial_scale
#print axioms Agafonov.T36RationalPolynomialArray.gcd_toPolynomial_sub
#print axioms Agafonov.T36RationalPolynomialArray.extendedGcd_bezout
#print axioms Agafonov.T36RationalPolynomialArray.extendedGcd_divides_left
#print axioms Agafonov.T36RationalPolynomialArray.extendedGcd_divides_right
#print axioms Agafonov.T36RationalPolynomialArray.extendedGcd_monic
#print axioms Agafonov.T36RationalPolynomialArray.evalReal_gcd_iff
