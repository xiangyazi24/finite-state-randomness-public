import Agafonov.MultiheadLanguage.Theorem12Orbit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Affine arithmetic for guarded marker-phase certificates

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12,
repaired Lemma 15 and E8/E9/E11.

Use the periodic decomposition of the LAST SOURCE time, rather than
the endpoint. A residue r of that time determines both displacements;
the endpoint quotient and residue are obtained by carrying r+1.
All guards are in the frozen unary syntax.
-/

namespace Agafonov.MultiheadLanguage.TwelveCertificate

def constant (c : ℤ) : TwelveAffine := ⟨0, c, 1, Nat.one_pos⟩

def lengthExpr : TwelveAffine := ⟨1, 0, 1, Nat.one_pos⟩

def plus (e f : TwelveAffine) : TwelveAffine :=
  ⟨e.slope * f.denominator + f.slope * e.denominator,
    e.intercept * f.denominator + f.intercept * e.denominator,
    e.denominator * f.denominator,
    Nat.mul_pos e.denominator_pos f.denominator_pos⟩

def minus (e f : TwelveAffine) : TwelveAffine :=
  ⟨e.slope * f.denominator - f.slope * e.denominator,
    e.intercept * f.denominator - f.intercept * e.denominator,
    e.denominator * f.denominator,
    Nat.mul_pos e.denominator_pos f.denominator_pos⟩

def scale (c : ℤ) (e : TwelveAffine) : TwelveAffine :=
  ⟨c * e.slope, c * e.intercept, e.denominator, e.denominator_pos⟩

def divide (e : TwelveAffine) (d : ℕ) (hd : 0 < d) : TwelveAffine :=
  ⟨e.slope, e.intercept, e.denominator * d,
    Nat.mul_pos e.denominator_pos hd⟩

def horizon (q h : ℕ) : TwelveAffine :=
  ⟨((q * h : ℕ) : ℤ), ((q * (h + 1) + 1 : ℕ) : ℤ), 1, Nat.one_pos⟩

def marker : TwelveAffine := plus lengthExpr (constant 1)

def numerator (e : TwelveAffine) (n : ℕ) : ℤ :=
  e.slope * (n : ℤ) + e.intercept

/-- Signed intermediate arithmetic need not be nonnegative.
Only evaluated certificate fields must be natural numbers. -/
def Exact (e : TwelveAffine) (n : ℕ) (z : ℤ) : Prop :=
  (e.denominator : ℤ) * z = numerator e n

theorem constant_exact (n : ℕ) (c : ℤ) : Exact (constant c) n c := by
  simp [Exact, numerator, constant]

theorem length_exact (n : ℕ) : lengthExpr.exactAt n n := by
  simp [TwelveAffine.exactAt, lengthExpr]

theorem horizon_exact (q h n : ℕ) :
    (horizon q h).exactAt n (TwelveHorizon q h n) := by
  simp only [TwelveAffine.exactAt, horizon, TwelveHorizon,
    Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_add]
  ring

theorem plus_exact {e f : TwelveAffine} {n : ℕ} {x y : ℤ}
    (he : Exact e n x) (hf : Exact f n y) : Exact (plus e f) n (x + y) := by
  unfold Exact numerator at he hf
  simp only [Exact, numerator, plus, Nat.cast_mul]
  linear_combination (f.denominator : ℤ) * he + (e.denominator : ℤ) * hf

theorem minus_exact {e f : TwelveAffine} {n : ℕ} {x y : ℤ}
    (he : Exact e n x) (hf : Exact f n y) : Exact (minus e f) n (x - y) := by
  unfold Exact numerator at he hf
  simp only [Exact, numerator, minus, Nat.cast_mul]
  linear_combination (f.denominator : ℤ) * he - (e.denominator : ℤ) * hf

theorem scale_exact (c : ℤ) {e : TwelveAffine} {n : ℕ} {x : ℤ}
    (he : Exact e n x) : Exact (scale c e) n (c * x) := by
  unfold Exact numerator at he
  simp only [Exact, numerator, scale]
  linear_combination c * he

theorem divide_exact {e : TwelveAffine} {n d : ℕ} (hd : 0 < d)
    {z : ℤ} (he : Exact e n ((d : ℤ) * z)) : Exact (divide e d hd) n z := by
  simpa only [Exact, divide, numerator, Nat.cast_mul, mul_assoc] using he

theorem constant_nat_exact (n c : ℕ) :
    (constant (c : ℤ)).exactAt n c := constant_exact n c

theorem plus_nat_exact {e f : TwelveAffine} {n x y : ℕ}
    (he : e.exactAt n x) (hf : f.exactAt n y) :
    (plus e f).exactAt n (x + y) := by
  change Exact (plus e f) n ((x + y : ℕ) : ℤ)
  rw [Nat.cast_add]
  exact plus_exact he hf

theorem scale_nat_exact (c : ℕ) {e : TwelveAffine} {n x : ℕ}
    (he : e.exactAt n x) : (scale (c : ℤ) e).exactAt n (c * x) := by
  change Exact (scale (c : ℤ) e) n ((c * x : ℕ) : ℤ)
  rw [Nat.cast_mul]
  exact scale_exact c he

theorem marker_exact (n : ℕ) : marker.exactAt n (n + 1) :=
  plus_nat_exact (length_exact n) (constant_nat_exact n 1)

/-- An integral nonnegative solution agrees with the frozen evaluation,
so no rounding of a certified field occurs. -/
theorem value_of_exact {e : TwelveAffine} {n m : ℕ}
    (he : e.exactAt n m) : e.value n = m := by
  have hd : (e.denominator : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt e.denominator_pos)
  have h : numerator e n = (e.denominator : ℤ) * (m : ℤ) := he.symm
  change (numerator e n / (e.denominator : ℤ)).toNat = m
  rw [Int.ediv_eq_of_eq_mul_right hd h]
  simp

def integral (e : TwelveAffine) : TwelveGuard :=
  .both (.nonneg e.slope e.intercept)
    (.congruence e.slope e.intercept e.denominator e.denominator_pos)

theorem integral_of_exact {e : TwelveAffine} {n m : ℕ}
    (he : e.exactAt n m) : (integral e).holds n := by
  change 0 ≤ numerator e n ∧ numerator e n % (e.denominator : ℤ) = 0
  have h : numerator e n = (e.denominator : ℤ) * (m : ℤ) := he.symm
  rw [h]
  exact ⟨by positivity, Int.emod_eq_zero_of_dvd ⟨(m : ℤ), rfl⟩⟩

theorem exact_of_integral {e : TwelveAffine} {n : ℕ}
    (hg : (integral e).holds n) : e.exactAt n (e.value n) := by
  change 0 ≤ numerator e n ∧ numerator e n % (e.denominator : ℤ) = 0 at hg
  have hd : 0 ≤ (e.denominator : ℤ) := by positivity
  have hv : 0 ≤ numerator e n / (e.denominator : ℤ) := Int.ediv_nonneg hg.1 hd
  change (e.denominator : ℤ) *
    (((numerator e n / (e.denominator : ℤ)).toNat : ℕ) : ℤ) = numerator e n
  rw [Int.toNat_of_nonneg hv]
  exact Int.mul_ediv_cancel_of_emod_eq_zero hg.2

/-- Comparison with fixed positive denominators cleared. -/
def leGuard (e f : TwelveAffine) : TwelveGuard :=
  .nonneg (f.slope * e.denominator - e.slope * f.denominator)
    (f.intercept * e.denominator - e.intercept * f.denominator)

theorem leGuard_iff {e f : TwelveAffine} {n x y : ℕ}
    (he : e.exactAt n x) (hf : f.exactAt n y) :
    (leGuard e f).holds n ↔ x ≤ y := by
  have he' : Exact e n (x : ℤ) := he
  have hf' : Exact f n (y : ℤ) := hf
  unfold Exact numerator at he' hf'
  change 0 ≤
    (f.slope * (e.denominator : ℤ) - e.slope * (f.denominator : ℤ)) * (n : ℤ) +
      (f.intercept * (e.denominator : ℤ) - e.intercept * (f.denominator : ℤ)) ↔ x ≤ y
  have hcalc :
      (f.slope * (e.denominator : ℤ) - e.slope * (f.denominator : ℤ)) * (n : ℤ) +
        (f.intercept * (e.denominator : ℤ) - e.intercept * (f.denominator : ℤ)) =
      ((e.denominator : ℤ) * (f.denominator : ℤ)) * ((y : ℤ) - (x : ℤ)) := by
    linear_combination (f.denominator : ℤ) * he' - (e.denominator : ℤ) * hf'
  rw [hcalc]
  have hd : 0 < (e.denominator : ℤ) * (f.denominator : ℤ) := by
    exact mul_pos (by exact_mod_cast e.denominator_pos) (by exact_mod_cast f.denominator_pos)
  constructor
  · intro hh
    by_contra hn
    have hneg : (y : ℤ) - (x : ℤ) < 0 := by omega
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hd hneg)
  · intro hh
    exact mul_nonneg hd.le (by omega)

def eqGuard (e f : TwelveAffine) : TwelveGuard :=
  .both (leGuard e f) (leGuard f e)

theorem eqGuard_iff {e f : TwelveAffine} {n x y : ℕ}
    (he : e.exactAt n x) (hf : f.exactAt n y) :
    (eqGuard e f).holds n ↔ x = y := by
  change (leGuard e f).holds n ∧ (leGuard f e).holds n ↔ x = y
  rw [leGuard_iff he hf, leGuard_iff hf he]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

def guardList : List TwelveGuard → TwelveGuard
  | [] => .nonneg 0 0
  | g :: gs => .both g (guardList gs)

theorem guardList_iff (gs : List TwelveGuard) (n : ℕ) :
    (guardList gs).holds n ↔ ∀ g ∈ gs, g.holds n := by
  induction gs with
  | nil => simp [guardList, TwelveGuard.holds]
  | cons g gs ih =>
    change g.holds n ∧ (guardList gs).holds n ↔
      ∀ k ∈ g :: gs, k.holds n
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨hg, hs⟩ k (rfl | hk)
      · exact hg
      · exact hs k hk
    · intro H
      exact ⟨H g (Or.inl rfl), fun k hk => H k (Or.inr hk)⟩

def statusGuard (right : Bool) (e : TwelveAffine) : TwelveGuard :=
  if right then eqGuard e marker else leGuard e lengthExpr

/-- With a bounded physical coordinate, the guard is exactly the
right-marker test. The source model has no left-marker phase. -/
theorem statusGuard_iff {right : Bool} {e : TwelveAffine} {n m : ℕ}
    (he : e.exactAt n m) (hm : m ≤ n + 1) :
    (statusGuard right e).holds n ↔ (m = n + 1 ↔ right = true) := by
  cases right with
  | false =>
    change (leGuard e lengthExpr).holds n ↔ (m = n + 1 ↔ false = true)
    rw [leGuard_iff he (length_exact n)]
    simp only [Bool.false_eq_true, iff_false]
    omega
  | true =>
    change (eqGuard e marker).holds n ↔ (m = n + 1 ↔ true = true)
    rw [eqGuard_iff he (marker_exact n)]
    simp

def statusVector {h : ℕ} (right : Fin h → Bool) (P : Fin h → TwelveAffine) :
    TwelveGuard := guardList (List.ofFn fun i => statusGuard (right i) (P i))

theorem statusVector_iff {h n : ℕ} (right : Fin h → Bool)
    (P : Fin h → TwelveAffine) (m : Fin h → ℕ)
    (he : ∀ i, (P i).exactAt n (m i)) (hm : ∀ i, m i ≤ n + 1) :
    (statusVector right P).holds n ↔ ∀ i, (m i = n + 1 ↔ right i = true) := by
  rw [statusVector, guardList_iff]
  constructor
  · intro H i
    exact (statusGuard_iff (he i) (hm i)).mp
      (H _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · intro H g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact (statusGuard_iff (he i) (hm i)).mpr (H i)

/-- Periodic displacements at a source time and immediately after it
use the same quotient, even if the endpoint crosses a cycle boundary. -/
theorem orbit_period_succ {h q : ℕ} (F : Fin q → Action q h)
    (s : Fin q) (u p z r : ℕ) (hop : TwelveOrbitPeriodic F s u p) (hr : r < p) :
    twelveOrbitState F s (u + p * z + r + 1) = twelveOrbitState F s (u + r + 1) ∧
      ∀ i, twelveOrbitDisplacement F s (u + p * z + r + 1) i =
        twelveOrbitDisplacement F s (u + r + 1) i +
          z * (twelveOrbitDisplacement F s (u + p) i -
            twelveOrbitDisplacement F s u i) := by
  obtain ⟨hs, hd⟩ := hop.2.2 z r hr
  constructor
  · change (F (twelveOrbitState F s (u + p * z + r))).1 =
      (F (twelveOrbitState F s (u + r))).1
    rw [hs]
  · intro i
    change twelveOrbitDisplacement F s (u + p * z + r) i +
        ((F (twelveOrbitState F s (u + p * z + r))).2 i).toNat =
      (twelveOrbitDisplacement F s (u + r) i +
        ((F (twelveOrbitState F s (u + r))).2 i).toNat) +
        z * (twelveOrbitDisplacement F s (u + p) i -
          twelveOrbitDisplacement F s u i)
    rw [hs, hd i]
    omega

def velocity {h q : ℕ} (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) (i : Fin h) : ℕ :=
  twelveOrbitDisplacement F s (u + p) i - twelveOrbitDisplacement F s u i

/-- A head which moves on the last source step in the periodic
part has strictly positive period displacement. -/
theorem velocity_pos_of_move {h q : ℕ} (F : Fin q → Action q h)
    (s : Fin q) (u p z r : ℕ) (hop : TwelveOrbitPeriodic F s u p) (hr : r < p)
    (i : Fin h)
    (hm : twelveOrbitDisplacement F s (u + p * z + r) i <
      twelveOrbitDisplacement F s (u + p * z + r + 1) i) :
    0 < velocity F s u p i := by
  have hbefore := (hop.2.2 z r hr).2 i
  have hafter := (orbit_period_succ F s u p z r hop hr).2 i
  have hstep : twelveOrbitDisplacement F s (u + r) i <
      twelveOrbitDisplacement F s (u + r + 1) i := by omega
  have hl : twelveOrbitDisplacement F s u i ≤ twelveOrbitDisplacement F s (u + r) i :=
    twelveOrbitDisplacement_mono F s i (show u ≤ u + r by omega)
  have hu : twelveOrbitDisplacement F s (u + r + 1) i ≤ twelveOrbitDisplacement F s (u + p) i :=
    twelveOrbitDisplacement_mono F s i (show u + r + 1 ≤ u + p by omega)
  unfold velocity
  omega

/-- Timing information independent of the symbolic start position.
The guard certifies exact natural duration, quotient when needed,
both boundary displacements, and the endpoint control state. -/
structure Timing {h q : ℕ} (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) where
  duration : TwelveAffine
  quotient : TwelveAffine
  residue : ℕ
  preceding : Fin h → TwelveAffine
  ending : Fin h → TwelveAffine
  exit : Fin q
  guard : TwelveGuard
  correct : ∀ n, guard.holds n →
    let L := duration.value n
    duration.exactAt n L ∧ 0 < L ∧
    (u < L → quotient.exactAt n (quotient.value n) ∧ residue < p ∧
      L = u + p * quotient.value n + residue) ∧
    (∀ i, (preceding i).exactAt n (twelveOrbitDisplacement F s (L - 1) i)) ∧
    (∀ i, (ending i).exactAt n (twelveOrbitDisplacement F s L i)) ∧
    exit = twelveOrbitState F s L

def shortTiming {h q : ℕ} (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) (d : Fin u) : Timing F s u p where
  duration := constant ((d.val + 1 : ℕ) : ℤ)
  quotient := constant 0
  residue := 0
  preceding i := constant (twelveOrbitDisplacement F s d.val i : ℤ)
  ending i := constant (twelveOrbitDisplacement F s (d.val + 1) i : ℤ)
  exit := twelveOrbitState F s (d.val + 1)
  guard := .nonneg 0 0
  correct n _ := by
    have he := constant_nat_exact n (d.val + 1)
    have hv := value_of_exact he
    dsimp only
    rw [hv]
    refine ⟨he, Nat.succ_pos _, ?_, ?_, ?_, rfl⟩
    · intro hh
      have ht := d.isLt
      omega
    · intro i
      rw [Nat.add_sub_cancel]
      exact constant_nat_exact _ _
    · intro i
      exact constant_nat_exact _ _

def longTiming {h q : ℕ} (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) (hop : TwelveOrbitPeriodic F s u p)
    (r : Fin p) (Z : TwelveAffine) : Timing F s u p where
  duration := plus (constant ((u + r.val + 1 : ℕ) : ℤ)) (scale (p : ℤ) Z)
  quotient := plus Z (constant (((r.val + 1) / p : ℕ) : ℤ))
  residue := (r.val + 1) % p
  preceding i := plus (constant (twelveOrbitDisplacement F s (u + r.val) i : ℤ))
    (scale (velocity F s u p i : ℤ) Z)
  ending i := plus (constant (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ))
    (scale (velocity F s u p i : ℤ) Z)
  exit := twelveOrbitState F s (u + r.val + 1)
  guard := integral Z
  correct n hg := by
    let z := Z.value n
    have hz : Z.exactAt n z := exact_of_integral hg
    let L := u + p * z + r.val + 1
    have he := plus_nat_exact (constant_nat_exact n (u + r.val + 1))
      (scale_nat_exact p hz)
    have hL : u + r.val + 1 + p * z = L := by
      dsimp [L]
      omega
    rw [hL] at he
    have hval := value_of_exact he
    dsimp only
    rw [hval]
    have hLpos : 0 < L := by dsimp [L]; omega
    refine ⟨he, hLpos, ?_, ?_, ?_, ?_⟩
    · intro _
      have hQ := plus_nat_exact hz (constant_nat_exact n ((r.val + 1) / p))
      have hQval := value_of_exact hQ
      rw [hQval]
      refine ⟨hQ, Nat.mod_lt _ hop.1, ?_⟩
      have hmod := Nat.mod_add_div (r.val + 1) p
      rw [Nat.mul_add]
      dsimp [L]
      omega
    · intro i
      have hidx : L - 1 = u + p * z + r.val := by dsimp [L]
      rw [hidx, (hop.2.2 z r.val r.isLt).2 i]
      have hh := plus_nat_exact (constant_nat_exact n
        (twelveOrbitDisplacement F s (u + r.val) i))
        (scale_nat_exact (velocity F s u p i) hz)
      rw [Nat.mul_comm (velocity F s u p i) z] at hh
      exact hh
    · intro i
      change (plus (constant (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ))
        (scale (velocity F s u p i : ℤ) Z)).exactAt n
          (twelveOrbitDisplacement F s (u + p * z + r.val + 1) i)
      rw [(orbit_period_succ F s u p z r.val hop r.isLt).2 i]
      have hh := plus_nat_exact (constant_nat_exact n
        (twelveOrbitDisplacement F s (u + r.val + 1) i))
        (scale_nat_exact (velocity F s u p i) hz)
      rw [Nat.mul_comm (velocity F s u p i) z] at hh
      exact hh
    · exact (orbit_period_succ F s u p z r.val hop r.isLt).1.symm

end Agafonov.MultiheadLanguage.TwelveCertificate

#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.constant_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.length_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.horizon_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.plus_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.minus_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.scale_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.divide_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.constant_nat_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.plus_nat_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.scale_nat_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.marker_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.value_of_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.integral_of_exact
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.exact_of_integral
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.leGuard_iff
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.eqGuard_iff
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.guardList_iff
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.statusGuard_iff
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.statusVector_iff
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.orbit_period_succ
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.velocity_pos_of_move
