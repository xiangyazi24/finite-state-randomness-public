import Agafonov.MatrixNormality.T36RationalPolynomialSpec
import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Common-root packets for Theorem 36

Theorem 36 of Bienvenu, Cifuentes, and Gimbert (2026),
arXiv:2604.12457v1. The packet checker works on constant-first
rational coefficient lists, while the proof layer relates its exact
interval arithmetic to the real roots certified by the input codes.
The input isolating intervals are open; interval evaluation uses closed
rectangles and their four corner products.
-/

namespace Agafonov.T36Exact
open T36RationalPolynomialArray

/-- Compile integer-polynomial syntax into rational coefficient lists. -/
def ofInteger : IntegerPolynomial → RatPolyArray
  | .constant c => [c]
  | .indeterminate => [0, 1]
  | .add p q => add (ofInteger p) (ofInteger q)
  | .multiply p q => mul (ofInteger p) (ofInteger q)
  | .negate p => neg (ofInteger p)

/-- Horner composition, without reliance on a polynomial oracle. -/
def compose : RatPolyArray → RatPolyArray → RatPolyArray
  | [], _ => []
  | c :: cs, b => add [c] (mul b (compose cs b))

theorem ofInteger_eval (p : IntegerPolynomial) (x : ℝ) :
    evalReal (ofInteger p) x = p.eval x := by
  induction p with
  | constant c =>
      simp [ofInteger, evalReal, evalHorner, IntegerPolynomial.eval]
  | indeterminate =>
      simp [ofInteger, evalReal, evalHorner, IntegerPolynomial.eval]
  | add p q hp hq =>
      simp only [ofInteger, evalReal_add, IntegerPolynomial.eval, hp, hq]
  | multiply p q hp hq =>
      simp only [ofInteger, evalReal_mul, IntegerPolynomial.eval, hp, hq]
  | negate p hp =>
      simp only [ofInteger, evalReal_neg, IntegerPolynomial.eval, hp]

theorem compose_eval (p q : RatPolyArray) (x : ℝ) :
    evalReal (compose p q) x = evalReal p (evalReal q x) := by
  induction p with
  | nil =>
      rfl
  | cons c cs ih =>
      change evalReal (add [c] (mul q (compose cs q))) x =
        evalReal (c :: cs) (evalReal q x)
      rw [evalReal_add, evalReal_mul, ih]
      simp [evalReal, evalHorner]

/-- A rational closed interval (not an input isolator). -/
structure QBounds where
  lo : ℚ
  hi : ℚ

def QBounds.excludesZero (b : QBounds) : Bool :=
  decide (b.hi < 0 ∨ 0 < b.lo)

private def mulBounds {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R × R) : R × R :=
  (min (min (a.1 * b.1) (a.1 * b.2))
       (min (a.2 * b.1) (a.2 * b.2)),
   max (max (a.1 * b.1) (a.1 * b.2))
       (max (a.2 * b.1) (a.2 * b.2)))

private def hornerBounds {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : ℚ →+* R) (b : R × R) : RatPolyArray → R × R
  | [] => (0, 0)
  | a :: as =>
      let t := mulBounds b (hornerBounds f b as)
      (f a + t.1, f a + t.2)

/-- Rational interval Horner, using all four endpoint products at each multiplication. -/
def intervalHorner (p : RatPolyArray) (b : QBounds) : QBounds :=
  let t := hornerBounds (RingHom.id ℚ) (b.lo, b.hi) p
  ⟨t.1, t.2⟩

/-- The proof-only real interval Horner map. -/
noncomputable def intervalHornerReal (p : RatPolyArray) :
    ℝ × ℝ → ℝ × ℝ :=
  fun b => hornerBounds (algebraMap ℚ ℝ) b p

private theorem mulBounds_sound (a b : ℝ × ℝ) (x y : ℝ)
    (hx : a.1 ≤ x ∧ x ≤ a.2) (hy : b.1 ≤ y ∧ y ≤ b.2) :
    (mulBounds a b).1 ≤ x * y ∧
      x * y ≤ (mulBounds a b).2 := by
  have hcornerLo (u : ℝ) (hu : u = a.1 ∨ u = a.2)
      (v : ℝ) (hv : v = b.1 ∨ v = b.2) :
      (mulBounds a b).1 ≤ u * v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hcornerHi (u : ℝ) (hu : u = a.1 ∨ u = a.2)
      (v : ℝ) (hv : v = b.1 ∨ v = b.2) :
      u * v ≤ (mulBounds a b).2 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hfixed (u : ℝ) (hu : u = a.1 ∨ u = a.2) :
      (mulBounds a b).1 ≤ u * y ∧
        u * y ≤ (mulBounds a b).2 := by
    by_cases hu0 : 0 ≤ u
    · exact ⟨(hcornerLo u hu b.1 (Or.inl rfl)).trans
          (mul_le_mul_of_nonneg_left hy.1 hu0),
        (mul_le_mul_of_nonneg_left hy.2 hu0).trans
          (hcornerHi u hu b.2 (Or.inr rfl))⟩
    · have hneg : u ≤ 0 := le_of_lt (lt_of_not_ge hu0)
      exact ⟨(hcornerLo u hu b.2 (Or.inr rfl)).trans
          (mul_le_mul_of_nonpos_left hy.2 hneg),
        (mul_le_mul_of_nonpos_left hy.1 hneg).trans
          (hcornerHi u hu b.1 (Or.inl rfl))⟩
  obtain ⟨haLo, haHi⟩ := hfixed a.1 (Or.inl rfl)
  obtain ⟨hbLo, hbHi⟩ := hfixed a.2 (Or.inr rfl)
  by_cases hy0 : 0 ≤ y
  · exact ⟨haLo.trans (mul_le_mul_of_nonneg_right hx.1 hy0),
      (mul_le_mul_of_nonneg_right hx.2 hy0).trans hbHi⟩
  · have hyneg : y ≤ 0 := le_of_lt (lt_of_not_ge hy0)
    exact ⟨hbLo.trans (mul_le_mul_of_nonpos_right hx.2 hyneg),
      (mul_le_mul_of_nonpos_right hx.1 hyneg).trans haHi⟩

private theorem hornerBounds_sound (p : RatPolyArray)
    (b : ℝ × ℝ) (x : ℝ) (hx : b.1 ≤ x ∧ x ≤ b.2) :
    let t := hornerBounds (algebraMap ℚ ℝ) b p
    t.1 ≤ evalReal p x ∧ evalReal p x ≤ t.2 := by
  induction p with
  | nil =>
      simp [hornerBounds, evalReal, evalHorner]
  | cons a as ih =>
      obtain ⟨hlo, hhi⟩ := ih
      have hp := mulBounds_sound b
        (hornerBounds (algebraMap ℚ ℝ) b as)
        x (evalReal as x) hx ⟨hlo, hhi⟩
      simpa only [hornerBounds, evalReal, evalHorner] using
        And.intro (add_le_add le_rfl hp.1)
          (add_le_add le_rfl hp.2)

private theorem mulBounds_continuous :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      mulBounds z.1 z.2) := by
  unfold mulBounds
  fun_prop

private theorem hornerBounds_continuous (p : RatPolyArray) :
    Continuous (fun b : ℝ × ℝ =>
      hornerBounds (algebraMap ℚ ℝ) b p) := by
  induction p with
  | nil =>
      change Continuous (fun _ : ℝ × ℝ => ((0 : ℝ), (0 : ℝ)))
      exact continuous_const
  | cons a as ih =>
      have hc : Continuous (fun b : ℝ × ℝ =>
          mulBounds b (hornerBounds (algebraMap ℚ ℝ) b as)) :=
        mulBounds_continuous.comp (continuous_id.prodMk ih)
      change Continuous (fun b : ℝ × ℝ =>
        (((a : ℝ) + (mulBounds b (hornerBounds (algebraMap ℚ ℝ) b as)).1),
         ((a : ℝ) + (mulBounds b (hornerBounds (algebraMap ℚ ℝ) b as)).2)))
      exact (continuous_const.add hc.fst).prodMk (continuous_const.add hc.snd)

theorem intervalHornerReal_continuous (p : RatPolyArray) :
    Continuous (intervalHornerReal p) :=
  hornerBounds_continuous p

private theorem hornerBounds_diag (p : RatPolyArray) (x : ℝ) :
    hornerBounds (algebraMap ℚ ℝ) (x, x) p =
      (evalReal p x, evalReal p x) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [hornerBounds, ih]
      simp [mulBounds, evalReal, evalHorner]

theorem intervalHornerReal_diag (p : RatPolyArray) (x : ℝ) :
    intervalHornerReal p (x, x) = (evalReal p x, evalReal p x) :=
  hornerBounds_diag p x

private theorem cast_min (a b : ℚ) :
    ((min a b : ℚ) : ℝ) = min (a : ℝ) b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

private theorem cast_max (a b : ℚ) :
    ((max a b : ℚ) : ℝ) = max (a : ℝ) b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]

private theorem mulBounds_cast (a b : ℚ × ℚ) :
    mulBounds ((a.1 : ℝ), (a.2 : ℝ))
      ((b.1 : ℝ), (b.2 : ℝ)) =
    (((mulBounds a b).1 : ℝ), ((mulBounds a b).2 : ℝ)) := by
  simp [mulBounds]

private theorem hornerBounds_cast (p : RatPolyArray) (b : ℚ × ℚ) :
    hornerBounds (algebraMap ℚ ℝ) ((b.1 : ℝ), (b.2 : ℝ)) p =
    (((hornerBounds (RingHom.id ℚ) b p).1 : ℝ),
     ((hornerBounds (RingHom.id ℚ) b p).2 : ℝ)) := by
  induction p with
  | nil => simp [hornerBounds]
  | cons a as ih =>
      change
        ((a : ℝ) +
          (mulBounds ((b.1 : ℝ), (b.2 : ℝ))
            (hornerBounds (algebraMap ℚ ℝ)
              ((b.1 : ℝ), (b.2 : ℝ)) as)).1,
         (a : ℝ) +
          (mulBounds ((b.1 : ℝ), (b.2 : ℝ))
            (hornerBounds (algebraMap ℚ ℝ)
              ((b.1 : ℝ), (b.2 : ℝ)) as)).2) =
        (((a + (mulBounds b (hornerBounds (RingHom.id ℚ) b as)).1 : ℚ) : ℝ),
         ((a + (mulBounds b (hornerBounds (RingHom.id ℚ) b as)).2 : ℚ) : ℝ))
      rw [ih, mulBounds_cast]
      simp only [Rat.cast_add]

theorem intervalHornerReal_rat (p : RatPolyArray) (b : QBounds) :
    intervalHornerReal p ((b.lo : ℝ), (b.hi : ℝ)) =
      (((intervalHorner p b).lo : ℝ),
       ((intervalHorner p b).hi : ℝ)) :=
  hornerBounds_cast p (b.lo, b.hi)

theorem intervalHorner_sound (p : RatPolyArray) (b : QBounds) (x : ℝ)
    (hx₁ : (b.lo : ℝ) ≤ x) (hx₂ : x ≤ (b.hi : ℝ)) :
    let t := intervalHorner p b
    (t.lo : ℝ) ≤ evalReal p x ∧ evalReal p x ≤ (t.hi : ℝ) := by
  have h := hornerBounds_sound p ((b.lo : ℝ), (b.hi : ℝ)) x ⟨hx₁, hx₂⟩
  change (hornerBounds (algebraMap ℚ ℝ)
    ((b.lo : ℝ), (b.hi : ℝ)) p).1 ≤ evalReal p x ∧
    evalReal p x ≤
      (hornerBounds (algebraMap ℚ ℝ)
        ((b.lo : ℝ), (b.hi : ℝ)) p).2 at h
  rw [hornerBounds_cast p (b.lo, b.hi)] at h
  change ((intervalHorner p b).lo : ℝ) ≤ evalReal p x ∧
    evalReal p x ≤ ((intervalHorner p b).hi : ℝ)
  exact h


private theorem evalReal_rat (p : RatPolyArray) (x : ℚ) :
    evalReal p (x : ℝ) = (evalRat p x : ℝ) := by
  induction p with
  | nil => simp [evalReal, evalRat, evalHorner]
  | cons a as ih =>
      change (a : ℝ) + (x : ℝ) * evalReal as x =
        ((a + x * evalRat as x : ℚ) : ℝ)
      rw [ih]
      push_cast
      ring

private theorem derivativeAux_polynomial (k : ℕ) (p : RatPolyArray) :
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
      simp only [Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X,
        zero_add, one_mul]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
      ring

theorem derivative_polynomial (p : RatPolyArray) :
    toPolynomial (derivative p) = (toPolynomial p).derivative := by
  cases p with
  | nil =>
      simp [derivative, toPolynomial, derivativeAux, trim]
  | cons a as =>
      change toPolynomial (trim (derivativeAux 1 as)) =
        (Polynomial.C a + Polynomial.X * toPolynomial as).derivative
      rw [toPolynomial_trim, derivativeAux_polynomial]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, zero_add, Nat.cast_one, map_one]

private theorem evalReal_polynomial (p : RatPolyArray) (x : ℝ) :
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

theorem evalReal_deriv (p : RatPolyArray) (x : ℝ) :
    deriv (fun y : ℝ => evalReal p y) x = evalReal (derivative p) x := by
  have hfun : (fun y : ℝ => evalReal p y) =
      (fun y : ℝ => Polynomial.aeval y (toPolynomial p)) := by
    funext y
    exact evalReal_polynomial p y
  rw [hfun, Polynomial.deriv_aeval, ← derivative_polynomial]
  exact (evalReal_polynomial (derivative p) x).symm

theorem evalReal_continuous (p : RatPolyArray) :
    Continuous (fun x : ℝ => evalReal p x) := by
  have hfun : (fun x : ℝ => evalReal p x) =
      (fun x : ℝ => Polynomial.aeval x (toPolynomial p)) := by
    funext x
    exact evalReal_polynomial p x
  rw [hfun]
  exact (toPolynomial p).continuous_aeval

/-- A selected rational isolator's lower and upper endpoint bounds
remain strict; intermediate interval arithmetic is closed. -/
structure CommonRootPacket (q m : ℕ) where
  f : RatPolyArray
  bracket : QBounds
  coord : Fin q → Fin m → Fin m → RatPolyArray

def checkCoord {q m : ℕ} (I : T36InputCode q m)
    (P : CommonRootPacket q m) (a : Fin q) (i j : Fin m) : Bool :=
  let c := I.entries.entries a i j
  let z := intervalHorner (P.coord a i j) P.bracket
  decide (c.lower < z.lo) &&
    decide (z.hi < c.upper) &&
    decide (trim
      (divRem (compose (ofInteger c.polynomial) (P.coord a i j)) P.f).2 = [])

def checkShape {q m : ℕ} (P : CommonRootPacket q m) : Bool :=
  decide (1 < (trim P.f).length) &&
    decide (lead (trim P.f) = 1) &&
    decide (P.bracket.lo < P.bracket.hi) &&
    decide (evalRat P.f P.bracket.lo * evalRat P.f P.bracket.hi < 0) &&
    (intervalHorner (derivative P.f) P.bracket).excludesZero

def checkCoordinates {q m : ℕ} (I : T36InputCode q m)
    (P : CommonRootPacket q m) : Bool :=
  (List.finRange q).all (fun a =>
    (List.finRange m).all (fun i =>
      (List.finRange m).all (fun j => checkCoord I P a i j)))

/-- A finite Boolean checker. It never evaluates a decoded real.
All decisions are exact rational arithmetic, list enumeration and
Euclidean remainders. -/
def checkCommonRoot {q m : ℕ} (I : T36InputCode q m)
    (P : CommonRootPacket q m) : Bool :=
  checkShape P && checkCoordinates I P

/-- A valid packet consists of raw syntax plus a Boolean check receipt. -/
abbrev ValidPacket {q m : ℕ} (I : T36InputCode q m) :=
  {P : CommonRootPacket q m // checkCommonRoot I P = true}

/-- Root of the packet modulus inside its selected open bracket. -/
def PacketRoot {q m : ℕ} (P : CommonRootPacket q m) (x : ℝ) : Prop :=
  (P.bracket.lo : ℝ) < x ∧
    x < (P.bracket.hi : ℝ) ∧ evalReal P.f x = 0

private theorem checkShape_props {q m : ℕ}
    (P : CommonRootPacket q m) (h : checkShape P = true) :
    1 < (trim P.f).length ∧
      lead (trim P.f) = 1 ∧
      P.bracket.lo < P.bracket.hi ∧
      evalRat P.f P.bracket.lo * evalRat P.f P.bracket.hi < 0 ∧
      (intervalHorner (derivative P.f) P.bracket).excludesZero = true := by
  simpa only [checkShape, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] using h

private theorem checkCoord_props {q m : ℕ} (I : T36InputCode q m)
    (P : CommonRootPacket q m) (a : Fin q) (i j : Fin m)
    (h : checkCoord I P a i j = true) :
    let c := I.entries.entries a i j
    let z := intervalHorner (P.coord a i j) P.bracket
    c.lower < z.lo ∧ z.hi < c.upper ∧
      trim (divRem
        (compose (ofInteger c.polynomial) (P.coord a i j)) P.f).2 = [] := by
  simpa only [checkCoord, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] using h

private theorem checkCommonRoot_shape {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true) :
    checkShape P = true := by
  simp only [checkCommonRoot, Bool.and_eq_true] at h
  exact h.1

private theorem checkCommonRoot_coord {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true)
    (a : Fin q) (i j : Fin m) :
    checkCoord I P a i j = true := by
  simp only [checkCommonRoot, Bool.and_eq_true] at h
  have hC : checkCoordinates I P = true := h.2
  simp [checkCoordinates, List.all_eq_true] at hC
  exact hC a i j

private theorem excludesZero_sound (b : QBounds)
    (h : b.excludesZero = true) (x : ℝ)
    (hl : (b.lo : ℝ) ≤ x) (hu : x ≤ (b.hi : ℝ)) :
    x ≠ 0 := by
  simp only [QBounds.excludesZero, decide_eq_true_eq] at h
  rcases h with h | h
  · have hr : (b.hi : ℝ) < 0 := by exact_mod_cast h
    exact ne_of_lt (lt_of_le_of_lt hu hr)
  · have hr : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast h
    exact ne_of_gt (lt_of_lt_of_le hr hl)

private theorem checkCommonRoot_deriv_nonzero {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true) (x : ℝ)
    (hl : (P.bracket.lo : ℝ) ≤ x)
    (hu : x ≤ (P.bracket.hi : ℝ)) :
    evalReal (derivative P.f) x ≠ 0 := by
  have hs := checkShape_props P (checkCommonRoot_shape I P h)
  obtain ⟨hlo, hhi⟩ :=
    intervalHorner_sound (derivative P.f) P.bracket x hl hu
  exact excludesZero_sound _ hs.2.2.2.2 _
    hlo hhi

private theorem checkCommonRoot_deriv_sign {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true) :
    (∀ x : ℝ, x ∈ Set.Icc (P.bracket.lo : ℝ)
      (P.bracket.hi : ℝ) → 0 < evalReal (derivative P.f) x) ∨
    (∀ x : ℝ, x ∈ Set.Icc (P.bracket.lo : ℝ)
      (P.bracket.hi : ℝ) → evalReal (derivative P.f) x < 0) := by
  let z := intervalHorner (derivative P.f) P.bracket
  have hs := checkShape_props P (checkCommonRoot_shape I P h)
  have hz : z.hi < 0 ∨ 0 < z.lo := by
    change (intervalHorner (derivative P.f) P.bracket).hi < 0 ∨
      0 < (intervalHorner (derivative P.f) P.bracket).lo
    simpa only [QBounds.excludesZero, decide_eq_true_eq] using
      hs.2.2.2.2
  rcases hz with hz | hz
  · right
    intro x hx
    have hv := intervalHorner_sound (derivative P.f)
      P.bracket x hx.1 hx.2
    have hzr : ((z.hi : ℝ) < 0) := by exact_mod_cast hz
    exact hv.2.trans_lt hzr
  · left
    intro x hx
    have hv := intervalHorner_sound (derivative P.f)
      P.bracket x hx.1 hx.2
    have hzr : (0 : ℝ) < (z.lo : ℝ) := by exact_mod_cast hz
    exact hzr.trans_le hv.1


private theorem checkCommonRoot_endpoints {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true) :
    (P.bracket.lo : ℝ) < (P.bracket.hi : ℝ) ∧
      evalReal P.f (P.bracket.lo : ℝ) *
        evalReal P.f (P.bracket.hi : ℝ) < 0 := by
  have hp := checkShape_props P (checkCommonRoot_shape I P h)
  constructor
  · exact_mod_cast hp.2.2.1
  · rw [evalReal_rat, evalReal_rat]
    exact_mod_cast hp.2.2.2.1

private theorem packetRoot_existence {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true) :
    ∃ x : ℝ, PacketRoot P x := by
  obtain ⟨hab, hprod⟩ := checkCommonRoot_endpoints I P h
  let a : ℝ := P.bracket.lo
  let b : ℝ := P.bracket.hi
  let f : ℝ → ℝ := fun x => evalReal P.f x
  have ha : f a ≠ 0 := (mul_ne_zero_iff.mp (ne_of_lt hprod)).1
  have hb : f b ≠ 0 := (mul_ne_zero_iff.mp (ne_of_lt hprod)).2
  have hfc : ContinuousOn f (Set.Icc a b) :=
    (evalReal_continuous P.f).continuousOn
  have hroot : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases (mul_neg_iff.mp hprod) with ⟨hap, hbn⟩ | ⟨han, hbp⟩
    · exact intermediate_value_Icc' hab.le hfc ⟨hbn.le, hap.le⟩
    · exact intermediate_value_Icc hab.le hfc ⟨han.le, hbp.le⟩
  obtain ⟨x, hx, hfx⟩ := hroot
  have hleft : a < x := by
    rcases lt_or_eq_of_le hx.1 with hlt | heq
    · exact hlt
    · exact False.elim (ha (by simpa [f, heq] using hfx))
  have hright : x < b := by
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · exact hlt
    · exact False.elim (hb (by simpa [f, ← heq] using hfx))
  exact ⟨x, hleft, hright, hfx⟩

private theorem packetRoot_monotone {q m : ℕ}
    (I : T36InputCode q m) (P : CommonRootPacket q m)
    (h : checkCommonRoot I P = true) :
    StrictMonoOn (fun x : ℝ => evalReal P.f x)
        (Set.Icc (P.bracket.lo : ℝ) (P.bracket.hi : ℝ)) ∨
      StrictAntiOn (fun x : ℝ => evalReal P.f x)
        (Set.Icc (P.bracket.lo : ℝ) (P.bracket.hi : ℝ)) := by
  rcases checkCommonRoot_deriv_sign I P h with hpos | hneg
  · left
    apply strictMonoOn_of_deriv_pos
      (convex_Icc _ _) (evalReal_continuous P.f).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [evalReal_deriv]
    exact hpos x ⟨hx.1.le, hx.2.le⟩
  · right
    apply strictAntiOn_of_deriv_neg
      (convex_Icc _ _) (evalReal_continuous P.f).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [evalReal_deriv]
    exact hneg x ⟨hx.1.le, hx.2.le⟩

/-- The checker certifies strict endpoint sign opposition for its modulus. -/
theorem packet_endpoint_product_neg {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) :
    evalRat V.val.f V.val.bracket.lo *
      evalRat V.val.f V.val.bracket.hi < 0 :=
  (checkShape_props V.val
    (checkCommonRoot_shape I V.val V.property)).2.2.2.1

/-- The rational certificate determines exactly one real zero in
the open packet bracket, without assuming the modulus irreducible. -/
theorem packetRoot_existsUnique {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) : ∃! x : ℝ, PacketRoot V.val x := by
  obtain ⟨x, hx⟩ := packetRoot_existence I V.val V.property
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hxmem : x ∈ Set.Icc (V.val.bracket.lo : ℝ)
      (V.val.bracket.hi : ℝ) := ⟨hx.1.le, hx.2.1.le⟩
  have hymem : y ∈ Set.Icc (V.val.bracket.lo : ℝ)
      (V.val.bracket.hi : ℝ) := ⟨hy.1.le, hy.2.1.le⟩
  have heval : evalReal V.val.f x = evalReal V.val.f y :=
    hx.2.2.trans hy.2.2.symm
  rcases packetRoot_monotone I V.val V.property with hm | hm
  · exact hm.injOn hymem hxmem heval.symm
  · exact hm.injOn hymem hxmem heval.symm

/-- The unique certified real root of a valid packet (proof-only accessor). -/
noncomputable def packetTheta {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) : ℝ :=
  Classical.choose (packetRoot_existsUnique V).exists

theorem packetTheta_root {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) : PacketRoot V.val (packetTheta V) :=
  Classical.choose_spec (packetRoot_existsUnique V).exists

/-- A packet's selected root is simple, including for reducible moduli. -/
theorem packetRoot_simple {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) {x : ℝ} (hx : PacketRoot V.val x) :
    evalReal (derivative V.val.f) x ≠ 0 :=
  checkCommonRoot_deriv_nonzero I V.val V.property x hx.1.le hx.2.1.le

private theorem evalReal_zero_of_trim_nil (p : RatPolyArray)
    (x : ℝ) (h : trim p = []) : evalReal p x = 0 := by
  have hp := evalReal_trim p x
  rw [h] at hp
  exact hp.symm

private theorem evalReal_zero_of_divRem {q m : ℕ}
    (P : CommonRootPacket q m) (x : ℝ)
    (hx : evalReal P.f x = 0)
    (p : RatPolyArray)
    (hf : trim P.f ≠ [])
    (hrem : trim (divRem p P.f).2 = []) :
    evalReal p x = 0 := by
  have hdiv := divRem_evalReal_identity p P.f hf x
  rw [hx, mul_zero, zero_add] at hdiv
  exact hdiv.trans (evalReal_zero_of_trim_nil _ x hrem)

private theorem packetCoord_range {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) (a : Fin q) (i j : Fin m) :
    let c := I.entries.entries a i j
    (c.lower : ℝ) < evalReal (V.val.coord a i j) (packetTheta V) ∧
      evalReal (V.val.coord a i j) (packetTheta V) < (c.upper : ℝ) := by
  have hr := packetTheta_root V
  obtain ⟨hl, hu, _⟩ := checkCoord_props I V.val a i j
    (checkCommonRoot_coord I V.val V.property a i j)
  obtain ⟨hvlo, hvhi⟩ := intervalHorner_sound (V.val.coord a i j)
    V.val.bracket (packetTheta V) hr.1.le hr.2.1.le
  have hleft : ((I.entries.entries a i j).lower : ℝ) <
      ((intervalHorner (V.val.coord a i j) V.val.bracket).lo : ℝ) := by
    exact_mod_cast hl
  have hright :
      ((intervalHorner (V.val.coord a i j) V.val.bracket).hi : ℝ) <
        ((I.entries.entries a i j).upper : ℝ) := by
    exact_mod_cast hu
  change ((I.entries.entries a i j).lower : ℝ) <
      evalReal (V.val.coord a i j) (packetTheta V) ∧
    evalReal (V.val.coord a i j) (packetTheta V) <
      ((I.entries.entries a i j).upper : ℝ)
  exact ⟨hleft.trans_le hvlo, hvhi.trans_lt hright⟩

/-- Every polynomial coordinate evaluates at the selected root to
the decoded entry of the original proof-carrying algebraic input. -/
theorem packetCoord_correct {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) (a : Fin q) (i j : Fin m) :
    evalReal (V.val.coord a i j) (packetTheta V) =
      (decodeAlgebraicMatrixFamily I.entries.entries) a i j := by
  let c := I.entries.entries a i j
  let g := V.val.coord a i j
  have hshape := checkShape_props V.val
    (checkCommonRoot_shape I V.val V.property)
  have hf : trim V.val.f ≠ [] := by
    intro he
    have hlen := hshape.1
    rw [he] at hlen
    simp at hlen
  obtain ⟨_hl, _hu, hrem⟩ := checkCoord_props I V.val a i j
    (checkCommonRoot_coord I V.val V.property a i j)
  have htheta := packetTheta_root V
  have hzero : evalReal (compose (ofInteger c.polynomial) g)
      (packetTheta V) = 0 :=
    evalReal_zero_of_divRem V.val (packetTheta V)
      htheta.2.2 _ hf hrem
  have hpolyzero : c.polynomial.eval (evalReal g (packetTheta V)) = 0 := by
    rw [← ofInteger_eval c.polynomial, ← compose_eval]
    exact hzero
  have hinside := packetCoord_range V a i j
  have hcert : IsRootIn c.polynomial c.lower c.upper
      (evalReal g (packetTheta V)) :=
    ⟨hinside.1, hinside.2, hpolyzero⟩
  exact c.root_eq_decode hcert

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.ofInteger_eval
#print axioms Agafonov.T36Exact.compose_eval
#print axioms Agafonov.T36Exact.intervalHornerReal_continuous
#print axioms Agafonov.T36Exact.intervalHornerReal_diag
#print axioms Agafonov.T36Exact.intervalHornerReal_rat
#print axioms Agafonov.T36Exact.intervalHorner_sound
#print axioms Agafonov.T36Exact.derivative_polynomial
#print axioms Agafonov.T36Exact.evalReal_deriv
#print axioms Agafonov.T36Exact.evalReal_continuous
#print axioms Agafonov.T36Exact.packetRoot_existsUnique
#print axioms Agafonov.T36Exact.packetTheta_root
#print axioms Agafonov.T36Exact.packetRoot_simple
#print axioms Agafonov.T36Exact.packetCoord_correct
