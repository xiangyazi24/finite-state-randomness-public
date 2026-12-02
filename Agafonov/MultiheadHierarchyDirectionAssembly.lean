import Agafonov.MultiheadHierarchyDirection
import Agafonov.MultiheadHierarchyPivots
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-direction uniqueness and inverse closure geometry

Theorem 5.1 and Lemma 5.5 of Huang, Li, Lutz, and Lutz,
*Multi-Head Finite-State Dimension*, arXiv:2509.22912v2.

A slope below one records its own smaller prime with positive
signed valuation, whereas all other directions record that prime
with nonpositive valuation. Thus an exact slope below one belongs
to only one direction. A separate corridor argument describes
all positive integral inverse-prime paths, without incorrectly
restricting every closure coordinate to a bounded slope.
-/

namespace Agafonov.MultiheadHierarchyDirectionAssembly

open scoped BigOperators
open MultiheadHierarchyDirection
open MultiheadHierarchySlopes

private theorem valuationPrime
    (r q : ℕ) (hr : Nat.Prime r) (hq : Nat.Prime q) :
    padicValRat r (q : ℚ) =
      if r = q then (1 : ℤ) else 0 := by
  letI : Fact r.Prime := ⟨hr⟩
  letI : Fact q.Prime := ⟨hq⟩
  by_cases heq : r = q
  · subst q
    rw [if_pos rfl]
    exact padicValRat.self hr.one_lt
  · rw [if_neg heq, padicValRat.of_nat]
    simp [padicValNat_primes (p := r) (q := q) heq]

private theorem valuationRatio
    (r q t : ℕ) (hr : Nat.Prime r)
    (hq : Nat.Prime q) (ht : Nat.Prime t) :
    padicValRat r ((q : ℚ) / (t : ℚ)) =
      (if r = q then (1 : ℤ) else 0) -
        (if r = t then (1 : ℤ) else 0) := by
  letI : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.div
    (Nat.cast_ne_zero.mpr hq.ne_zero)
    (Nat.cast_ne_zero.mpr ht.ne_zero)]
  rw [valuationPrime r q hr hq, valuationPrime r t hr ht]

private theorem valuationFinsetProduct {ι : Type*}
    (r : ℕ) [Fact r.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat r (∏ i ∈ s, f i) =
      ∑ i ∈ s, padicValRat r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have htail : ∀ j ∈ s, f j ≠ 0 := by
        intro j hj
        exact hf j (Finset.mem_insert_of_mem hj)
      have hprod : (∏ j ∈ s, f j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr htail
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        padicValRat.mul (hf i (Finset.mem_insert_self i s)) hprod,
        ih htail]

private theorem valuationFormalSlope {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hp : Nat.Prime p)
    (hpr : ∀ i, Nat.Prime (primes i))
    (hinj : Function.Injective primes)
    (hlarge : ∀ i, primes i < p)
    (i j : Fin h) (e : ℕ) (a : Fin h → ℕ) :
    padicValRat (primes i) (formalSlope p primes j e a) =
      (if i = j then (e : ℤ) else 0) - (a i : ℤ) := by
  classical
  letI : Fact (primes i).Prime := ⟨hpr i⟩
  have hpi : primes i ≠ p := Nat.ne_of_lt (hlarge i)
  have hpratio :
      ((primes j : ℚ) / (p : ℚ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (hpr j).ne_zero)
      (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hstep (l : Fin h) :
      ((p : ℚ) / (primes l : ℚ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr (hpr l).ne_zero)
  have hprod :
      (∏ l : Fin h,
        (((p : ℚ) / (primes l : ℚ)) ^ (a l))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _hl
    exact pow_ne_zero _ (hstep l)
  have hfirst :
      padicValRat (primes i)
          ((primes j : ℚ) / (p : ℚ)) =
        if i = j then (1 : ℤ) else 0 := by
    rw [valuationRatio (primes i) (primes j) p (hpr i) (hpr j) hp]
    by_cases hij : i = j
    · subst j
      simp [hpi]
    · have hneq : primes i ≠ primes j := by
        intro heq
        exact hij (hinj heq)
      simp [hij, hneq, hpi]
  have hterm (l : Fin h) :
      padicValRat (primes i)
          (((p : ℚ) / (primes l : ℚ)) ^ (a l)) =
        if l = i then -(a i : ℤ) else 0 := by
    rw [padicValRat.pow (hstep l)]
    rw [valuationRatio (primes i) p (primes l) (hpr i) hp (hpr l)]
    by_cases hli : l = i
    · subst l
      simp [hpi]
    · have hneq : primes i ≠ primes l := by
        intro heq
        exact hli (hinj heq).symm
      simp [hli, hneq, hpi]
  have hlast :
      padicValRat (primes i)
          (∏ l : Fin h,
            (((p : ℚ) / (primes l : ℚ)) ^ (a l))) =
        -(a i : ℤ) := by
    rw [valuationFinsetProduct (primes i)
      (Finset.univ : Finset (Fin h))
      (fun l => (((p : ℚ) / (primes l : ℚ)) ^ (a l)))
      (by
        intro l _hl
        exact pow_ne_zero _ (hstep l))]
    calc
      (∑ l : Fin h,
          padicValRat (primes i)
            (((p : ℚ) / (primes l : ℚ)) ^ (a l))) =
          ∑ l : Fin h, (if l = i then -(a i : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro l _hl
            exact hterm l
      _ = -(a i : ℤ) := by simp
  unfold formalSlope
  rw [padicValRat.mul (pow_ne_zero _ hpratio) hprod,
    padicValRat.pow hpratio, hfirst, hlast]
  by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]

/-- The signed prime exponent of a formal slope below one
determines its unique initial direction. -/
theorem formalSlope_unique_direction {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hp : Nat.Prime p)
    (hpr : ∀ i, Nat.Prime (primes i))
    (hinj : Function.Injective primes)
    (hlarge : ∀ i, primes i < p)
    (j j' : Fin h) (e e' : ℕ)
    (a a' : Fin h → ℕ)
    (heq :
      formalSlope p primes j e a =
        formalSlope p primes j' e' a')
    (hsmall : formalSlope p primes j e a < 1) :
    j = j' := by
  have hval := congrArg (padicValRat (primes j)) heq
  rw [valuationFormalSlope p primes hp hpr hinj hlarge j j e a,
      valuationFormalSlope p primes hp hpr hinj hlarge j j' e' a'] at hval
  have hpositive :
      a j < e := slopeBelowOneExponentLt p primes
        (fun i => ⟨(hpr i).pos, (hlarge i).le⟩)
        j e a hsmall
  by_contra hne
  simp [hne] at hval
  have hint : (a j : ℤ) < (e : ℤ) := by exact_mod_cast hpositive
  omega

/-- The exact uniqueness premise needed by finiteMissingDirection:
two truncated formal-slope lists cannot share a speed below one
unless they have the same prime direction. -/
theorem boundedSlopeValues_unique_direction {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hp : Nat.Prime p)
    (hpr : ∀ i, Nat.Prime (primes i))
    (hinj : Function.Injective primes)
    (hlarge : ∀ i, primes i < p)
    (j j' : Fin h) (d K : ℕ) (sigma : ℚ)
    (hsmall : sigma < 1)
    (hj : sigma ∈ boundedSlopeValues p primes j d K)
    (hj' : sigma ∈ boundedSlopeValues p primes j' d K) :
    j = j' := by
  classical
  change sigma ∈
    (finiteSlopeValues p primes j d K).filter
      (fun tau => tau ≤ 2) at hj
  change sigma ∈
    (finiteSlopeValues p primes j' d K).filter
      (fun tau => tau ≤ 2) at hj'
  have hfirst := (Finset.mem_filter.mp hj).1
  have hsecond := (Finset.mem_filter.mp hj').1
  unfold finiteSlopeValues at hfirst hsecond
  obtain ⟨ea, _hea, hvalue⟩ := Finset.mem_image.mp hfirst
  obtain ⟨eb, _heb, hvalue'⟩ := Finset.mem_image.mp hsecond
  apply formalSlope_unique_direction p primes hp hpr hinj hlarge
    j j' ea.1 eb.1
    (fun l => (ea.2 l).val) (fun l => (eb.2 l).val)
  · exact hvalue.trans hvalue'.symm
  · rw [hvalue]
    exact hsmall

/-- Prime-specialized finite missing-direction selection. The
finite slope cap K is an explicit parameter and the result
uniformly excludes the listed slopes at all later endpoints. -/
theorem boundedMissingDirection
    (h : ℕ) (hh : 1 ≤ h)
    (p : ℕ) (primes : Fin h → ℕ)
    (hp : Nat.Prime p)
    (hpr : ∀ i, Nat.Prime (primes i))
    (hinj : Function.Injective primes)
    (hlarge : ∀ i, primes i < p)
    (d K c : ℕ) (sigma : Fin (h - 1) → ℚ)
    (z : Fin (h - 1) → ℕ → ℕ)
    (lower : ℚ) (hlower : lower < 1)
    (hsigma : ∀ i, 0 ≤ sigma i ∧ sigma i ≤ 1)
    (happrox : ∀ i t,
      |(z i t : ℚ) - sigma i * (t : ℚ)| ≤ (c : ℚ)) :
    ∃ (gamma : ℚ) (j : Fin h) (n0 : ℕ),
      lower < gamma ∧ gamma < 1 ∧ 1 ≤ n0 ∧
      (∀ i, sigma i < 1 → sigma i < gamma) ∧
      ∀ n : ℕ, n0 ≤ n →
        ∀ (i : Fin (h - 1)) (t : ℕ),
          sigma i < 1 →
          gamma * (n : ℚ) < (t : ℚ) →
          t ≤ n →
          ∀ tau ∈ boundedSlopeValues p primes j d K,
            z i t ∉ formalCorridor gamma tau n := by
  exact finiteMissingDirection h hh sigma z c
    (fun j => boundedSlopeValues p primes j d K)
    lower hlower hsigma happrox
    (fun j tau ht =>
      boundedSlopeValues_bounds p primes j d K hp.pos
        (fun l => (hpr l).pos) tau ht)
    (fun i j j' hi hj hj' =>
      boundedSlopeValues_unique_direction p primes
        hp hpr hinj hlarge j j' d K (sigma i) hi hj hj')

/-- Add one inverse prime direction to a formal slope. -/
theorem formalSlope_increment {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (j l : Fin h) (e : ℕ) (a : Fin h → ℕ) :
    formalSlope p primes j e
        (fun i => a i + if l = i then 1 else 0) =
      formalSlope p primes j e a *
        ((p : ℚ) / (primes l : ℚ)) := by
  classical
  unfold formalSlope
  simp_rw [pow_add]
  have hite (i : Fin h) :
      (((p : ℚ) / (primes i : ℚ)) ^
          (if l = i then 1 else 0)) =
        if l = i then ((p : ℚ) / (primes i : ℚ)) else 1 := by
    split_ifs <;> simp
  simp_rw [hite]
  rw [Finset.prod_mul_distrib]
  simp
  ring

/-- Inverse multiplication by p/p_l transports a rational
corridor into the corridor of the multiplied slope. -/
theorem formalCorridor_inverseStep
    (gamma tau : ℚ) (p q n x y : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (heq : y * q = x * p)
    (hx : x ∈ formalCorridor gamma tau n) :
    y ∈ formalCorridor gamma
      (tau * ((p : ℚ) / (q : ℚ))) n := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hqq : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hr : (0 : ℚ) < (p : ℚ) / (q : ℚ) := div_pos hpq hqq
  have hcast : (y : ℚ) * (q : ℚ) = (x : ℚ) * (p : ℚ) := by
    exact_mod_cast heq
  have hy : (y : ℚ) = (x : ℚ) * ((p : ℚ) / (q : ℚ)) := by
    rw [← mul_div_assoc, eq_div_iff hqq.ne']
    linarith [hcast]
  change gamma * tau * (n : ℚ) < (x : ℚ) ∧
    (x : ℚ) ≤ tau * (n : ℚ) at hx
  change gamma * (tau * ((p : ℚ) / (q : ℚ))) * (n : ℚ) <
      (y : ℚ) ∧
    (y : ℚ) ≤ (tau * ((p : ℚ) / (q : ℚ))) * (n : ℚ)
  rw [hy]
  constructor
  · calc
      gamma * (tau * ((p : ℚ) / (q : ℚ))) * (n : ℚ) =
          (gamma * tau * (n : ℚ)) * ((p : ℚ) / (q : ℚ)) := by ring
      _ < (x : ℚ) * ((p : ℚ) / (q : ℚ)) :=
        mul_lt_mul_of_pos_right hx.1 hr
  · calc
      (x : ℚ) * ((p : ℚ) / (q : ℚ)) ≤
          (tau * (n : ℚ)) * ((p : ℚ) / (q : ℚ)) :=
        mul_le_mul_of_nonneg_right hx.2 hr.le
      _ = (tau * ((p : ℚ) / (q : ℚ))) * (n : ℚ) := by ring

/-- A pivot has the initial slope with no inverse replacements. -/
theorem pivotCorridor {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hp : 0 < p) (hpr : ∀ i, 0 < primes i)
    (j : Fin h) (d b n : ℕ) (gamma : ℚ)
    (hfloor : gamma * (n : ℚ) < (b : ℚ))
    (x : ℕ) (hx : x ∈ pivotSet p primes j d b n) :
    ∃ e : ℕ, e ≤ d ∧
      x ∈ formalCorridor gamma
        (formalSlope p primes j e (fun _ => 0)) n := by
  obtain ⟨e, s, he, _hs, _hcoprime, hb, hn, hval⟩ := hx
  subst x
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hjq : (0 : ℚ) < (primes j : ℚ) := by
    exact_mod_cast hpr j
  have hratio : (0 : ℚ) < (primes j : ℚ) / (p : ℚ) :=
    div_pos hjq hpq
  have hzero :
      formalSlope p primes j e (fun _ => 0) =
        ((primes j : ℚ) / (p : ℚ)) ^ e := by
    simp [formalSlope]
  have hcoord :
      ((s * primes j ^ e : ℕ) : ℚ) =
        ((primes j : ℚ) / (p : ℚ)) ^ e *
          ((s * p ^ e : ℕ) : ℚ) := by
    push_cast
    rw [div_pow]
    field_simp [hpq.ne']
  have hlow : gamma * (n : ℚ) < ((s * p ^ e : ℕ) : ℚ) :=
    hfloor.trans_le (by exact_mod_cast hb)
  have hhigh : ((s * p ^ e : ℕ) : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast hn
  refine ⟨e, he, ?_⟩
  change gamma * formalSlope p primes j e (fun _ => 0) *
      (n : ℚ) < ((s * primes j ^ e : ℕ) : ℚ) ∧
    ((s * primes j ^ e : ℕ) : ℚ) ≤
      formalSlope p primes j e (fun _ => 0) * (n : ℚ)
  rw [hzero, hcoord]
  constructor
  · calc
      gamma * (((primes j : ℚ) / (p : ℚ)) ^ e) * (n : ℚ) =
          (((primes j : ℚ) / (p : ℚ)) ^ e) *
            (gamma * (n : ℚ)) := by ring
      _ < (((primes j : ℚ) / (p : ℚ)) ^ e) *
          ((s * p ^ e : ℕ) : ℚ) :=
        mul_lt_mul_of_pos_left hlow (pow_pos hratio _)
  · exact mul_le_mul_of_nonneg_left hhigh (pow_pos hratio _).le

/-- Every coordinate in the positive integral inverse closure
lies in a corridor of a formal slope. Inverse multiplicities
are unrestricted; only the initial prime depth is capped. -/
theorem inverseClosure_formalSlope {h : ℕ}
    (p : ℕ) (primes : Fin h → ℕ)
    (hp : 0 < p) (hpr : ∀ i, 0 < primes i)
    (j : Fin h) (d b n : ℕ) (gamma : ℚ)
    (hfloor : gamma * (n : ℚ) < (b : ℚ))
    (x : ℕ) (hx : x ∈ inverseClosure p primes j d b n) :
    ∃ (e : ℕ) (a : Fin h → ℕ),
      e ≤ d ∧
        x ∈ formalCorridor gamma
          (formalSlope p primes j e a) n := by
  obtain ⟨_hxpos, v, hv, hpath⟩ := hx
  have hbase := pivotCorridor p primes hp hpr j d b n gamma hfloor v hv
  induction hpath with
  | refl =>
      obtain ⟨e, he, hcorr⟩ := hbase
      exact ⟨e, (fun _ => 0), he, hcorr⟩
  | @tail y z hprev hstep ih =>
      obtain ⟨e, a, he, hcorr⟩ := ih hstep.1
      obtain ⟨l, _hdiv, heq⟩ := hstep.2
      refine ⟨e, (fun i => a i + if l = i then 1 else 0), he, ?_⟩
      rw [formalSlope_increment]
      exact formalCorridor_inverseStep gamma
        (formalSlope p primes j e a)
        p (primes l) n y z hp (hpr l) heq hcorr

/-- A short exact inverse path already leaves the two-times-block
range. Hence a globally bounded-slope closure covering is false. -/
theorem inverseClosure_exceeds_two_n :
    9 ∈ inverseClosure 3 (fun _ : Fin 1 => 2)
        (⟨0, by omega⟩ : Fin 1) 0 4 4 ∧
      ¬ ∃ tau : ℚ, tau ≤ 2 ∧
        9 ∈ formalCorridor (3 / 4) tau 4 := by
  let j : Fin 1 := ⟨0, by omega⟩
  have hpivot :
      4 ∈ pivotSet 3 (fun _ : Fin 1 => 2) j 0 4 4 := by
    refine ⟨0, 4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hfour :
      4 ∈ inverseClosure 3 (fun _ : Fin 1 => 2) j 0 4 4 :=
    (pivot_mem_inverseClosure 3 (fun _ : Fin 1 => 2) j
      0 4 4 (by norm_num)) hpivot
  have hfirst :
      inverseStep 3 (fun _ : Fin 1 => 2) 4 6 := by
    refine ⟨by norm_num, j, ?_, ?_⟩ <;> norm_num
  have hsix :
      6 ∈ inverseClosure 3 (fun _ : Fin 1 => 2) j 0 4 4 :=
    inverseClosure_closed 3 (fun _ : Fin 1 => 2) j
      0 4 4 (by norm_num) 4 6 hfour hfirst
  have hsecond :
      inverseStep 3 (fun _ : Fin 1 => 2) 6 9 := by
    refine ⟨by norm_num, j, ?_, ?_⟩ <;> norm_num
  have hnine :
      9 ∈ inverseClosure 3 (fun _ : Fin 1 => 2) j 0 4 4 :=
    inverseClosure_closed 3 (fun _ : Fin 1 => 2) j
      0 4 4 (by norm_num) 6 9 hsix hsecond
  constructor
  · exact hnine
  · rintro ⟨tau, hle, hcorr⟩
    have hupper : (9 : ℚ) ≤ tau * (4 : ℚ) := hcorr.2
    linarith

end Agafonov.MultiheadHierarchyDirectionAssembly

#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.formalSlope_unique_direction
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.boundedSlopeValues_unique_direction
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.boundedMissingDirection
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.formalSlope_increment
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.formalCorridor_inverseStep
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.pivotCorridor
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.inverseClosure_formalSlope
#print axioms Agafonov.MultiheadHierarchyDirectionAssembly.inverseClosure_exceeds_two_n
