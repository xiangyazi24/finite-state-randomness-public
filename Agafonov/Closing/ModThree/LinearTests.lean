module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel
@[expose] public section

/-!
# Linear tests for Boolean disjunction

The Razborov–Smolensky approximation to disjunction uses linear forms in
characteristic two. The counting argument chooses the forms one at a time.
-/

namespace Agafonov.Closing.ModThree

open scoped Classical

variable {K : Type*} [Field K]

/-- The field value of a Boolean bit. -/
def bitValue (b : Bool) : K := if b then 1 else 0

/-- The field value of false is zero. -/
@[simp] theorem bitValue_false : bitValue (K := K) false = 0 := rfl

/-- The field value of true is one. -/
@[simp] theorem bitValue_true : bitValue (K := K) true = 1 := rfl

/-- Subtracting the value of a bit from one complements it. -/
theorem bitValue_not (b : Bool) : bitValue (K := K) (!b) = 1 - bitValue b := by
  cases b <;> simp

/-- A linear form with coefficients in the prime field. -/
def linearTest {ι : Type*} [Fintype ι] (r y : ι → Bool) : K :=
  ∑ j, if r j && y j then 1 else 0

private theorem linearTest_zero {ι : Type*} [Fintype ι] (r y : ι → Bool)
    (hy : ∀ j, y j = false) : linearTest (K := K) r y = 0 := by
  simp [linearTest, hy]

variable [CharP K 2]

private theorem one_add_one : (1 : K) + 1 = 0 := by
  rw [one_add_one_eq_two]
  exact CharP.cast_eq_zero K 2

private theorem sum_bitValues {ι : Type*} (s : Finset ι) (b : ι → Bool) :
    (∑ i ∈ s, bitValue (K := K) (b i)) = 0 ∨
      (∑ i ∈ s, bitValue (K := K) (b i)) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      cases b a <;> rcases ih with h | h <;> simp_all [one_add_one]

private theorem linearTest_bit {ι : Type*} [Fintype ι] (r y : ι → Bool) :
    linearTest (K := K) r y = 0 ∨ linearTest (K := K) r y = 1 :=
  sum_bitValues Finset.univ (fun i => r i && y i)

private theorem linearTest_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r y : ι → Bool) (j : ι) (hy : y j = true)
    (hz : linearTest (K := K) r y = 0) :
    linearTest (K := K) (Function.update r j (!r j)) y = 1 := by
  classical
  let z := ∑ i ∈ (Finset.univ : Finset ι).erase j, bitValue (K := K) (r i && y i)
  have split (s : ι → Bool) : linearTest (K := K) s y =
      (∑ i ∈ (Finset.univ : Finset ι).erase j, bitValue (K := K) (s i && y i)) +
        bitValue (s j && y j) := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have hsame : (∑ i ∈ (Finset.univ : Finset ι).erase j,
      bitValue (K := K) ((Function.update r j (!r j)) i && y i)) = z := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [split, hsame, Function.update_self, hy, Bool.and_true, bitValue_not]
  rw [split, hy, Bool.and_true] at hz
  calc
    z + (1 - bitValue (r j)) =
        (z + bitValue (r j)) + 1 - (bitValue (K := K) (r j) + bitValue (r j)) := by
          abel
    _ = 1 := by
      change z + bitValue (r j) = 0 at hz
      have hb : bitValue (K := K) (r j) + bitValue (r j) = 0 := by
        cases r j
        · simp
        · exact one_add_one
      rw [hz, hb, zero_add, sub_zero]

private theorem card_zeroTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (j : ι) (hy : y j = true) :
    2 * Fintype.card {r : ι → Bool // linearTest (K := K) r y = 0} ≤
      Fintype.card (ι → Bool) := by
  classical
  let Z := {r : ι → Bool // linearTest (K := K) r y = 0}
  let put : Z × Bool → (ι → Bool) := fun (r, b) =>
    if b then Function.update r.val j (!r.val j) else r.val
  have hread (r : Z) (b : Bool) :
      linearTest (K := K) (put (r, b)) y = bitValue b := by
    cases b
    · exact r.property
    · exact linearTest_flip r.val y j hy r.property
  have hinj : Function.Injective put := by
    rintro ⟨r, b⟩ ⟨s, c⟩ h
    have hbc : b = c := by
      have he := congrArg (fun z => linearTest (K := K) z y) h
      rw [hread, hread] at he
      cases b <;> cases c <;> simp_all
    subst c
    refine Prod.ext (Subtype.ext ?_) rfl
    cases b
    · exact h
    · funext i
      have hi := congrFun h i
      by_cases hji : i = j
      · subst i
        simpa [put] using hi
      · simpa [put, Function.update_of_ne hji] using hi
  have h := Fintype.card_le_of_injective put hinj
  simpa [Z, Fintype.card_bool, Nat.mul_comm] using h

private theorem sum_card_eq_sum_card {A B : Type*} [Fintype A] [Fintype B]
    (P : A → B → Prop) [∀ a b, Decidable (P a b)] :
    (∑ a, Fintype.card {b // P a b}) = ∑ b, Fintype.card {a // P a b} := by
  let e : (Σ a, {b // P a b}) ≃ (Σ b, {a // P a b}) :=
    ⟨fun ⟨a, b, h⟩ => ⟨b, a, h⟩, fun ⟨b, a, h⟩ => ⟨a, b, h⟩,
      fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.card_sigma] using Fintype.card_congr e

private theorem exists_half_zeroTests {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset A) (y : A → ι → Bool) (hy : ∀ x ∈ S, ∃ j, y x j = true) :
    ∃ r : ι → Bool, 2 * (S.filter (fun x => linearTest (K := K) r (y x) = 0)).card ≤
      S.card := by
  classical
  let B (r : ι → Bool) := Fintype.card {x : S // linearTest (K := K) r (y x) = 0}
  have hcount (r : ι → Bool) :
      B r = (S.filter (fun x => linearTest (K := K) r (y x) = 0)).card := by
    let e : {x : S // linearTest (K := K) r (y x) = 0} ≃
        {x // x ∈ S.filter (fun x => linearTest (K := K) r (y x) = 0)} :=
      ⟨fun ⟨x, h⟩ => ⟨x, Finset.mem_filter.mpr ⟨x.property, h⟩⟩,
        fun ⟨x, h⟩ => ⟨⟨x, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [B, Fintype.card_coe] using Fintype.card_congr e
  have hsum : (∑ r, 2 * B r) ≤ Fintype.card (ι → Bool) * S.card := calc
    _ = 2 * ∑ r, B r := by rw [Finset.mul_sum]
    _ = ∑ x : S, 2 * Fintype.card {r : ι → Bool // linearTest (K := K) r (y x) = 0} := by
      rw [← Finset.mul_sum]
      exact congrArg (fun a : ℕ => 2 * a)
        (sum_card_eq_sum_card fun r (x : S) => linearTest (K := K) r (y x) = 0)
    _ ≤ ∑ _x : S, Fintype.card (ι → Bool) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨j, hj⟩ := hy x x.property
      exact card_zeroTest (y x) j hj
    _ = _ := by simp [Nat.mul_comm]
  by_contra h
  have hrow (r : ι → Bool) : S.card < 2 * B r := by
    rw [hcount]
    exact lt_of_not_ge (fun hr => h ⟨r, hr⟩)
  have hstrict : (∑ _r : ι → Bool, S.card) < ∑ r, 2 * B r := by
    apply Finset.sum_lt_sum
    · exact fun r _ => (hrow r).le
    · exact ⟨fun _ => false, Finset.mem_univ _, hrow _⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hstrict
  exact (not_lt_of_ge hsum) hstrict

/-- There are `t` linear tests that jointly miss at most a fraction `2⁻ᵗ`
of the inputs on which the disjunction holds. -/
theorem exists_disjunction_tests {A ι : Type*} [Fintype ι]
    (S : Finset A) (y : A → ι → Bool) (hy : ∀ x ∈ S, ∃ j, y x j = true)
    (t : ℕ) :
    ∃ (r : Fin t → ι → Bool) (E : Finset A), 2 ^ t * E.card ≤ S.card ∧
      ∀ x ∈ S, x ∉ E → ∃ k, linearTest (K := K) (r k) (y x) = 1 := by
  classical
  induction t generalizing S with
  | zero =>
      exact ⟨Fin.elim0, S, by simp, fun _ hx he => (he hx).elim⟩
  | succ t ih =>
      obtain ⟨r, hr⟩ := exists_half_zeroTests (K := K) S y hy
      let T := S.filter (fun x => linearTest (K := K) r (y x) = 0)
      obtain ⟨rs, E, hE, htests⟩ := ih T (fun x hx => hy x (Finset.mem_filter.mp hx).1)
      refine ⟨Fin.cons r rs, E, ?_, ?_⟩
      · rw [pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
        exact (Nat.mul_le_mul_left 2 hE).trans hr
      · intro x hx he
        rcases linearTest_bit (K := K) r (y x) with hz | ho
        · obtain ⟨k, hk⟩ := htests x (Finset.mem_filter.mpr ⟨hx, hz⟩) he
          exact ⟨k.succ, by simpa only [Fin.cons_succ] using hk⟩
        · exact ⟨0, by simpa only [Fin.cons_zero] using ho⟩

/-- The polynomial expression for OR after applying the selected linear tests. -/
def testedDisjunction {ι : Type*} [Fintype ι] {t : ℕ}
    (r : Fin t → ι → Bool) (y : ι → K) : K :=
  1 - ∏ k, (1 - ∑ j, (if r k j then 1 else 0) * y j)

/-- The selected expression is exact outside its set of missed inputs. -/
theorem exists_testedDisjunction {A ι : Type*} [Fintype A] [Fintype ι]
    (y : A → ι → Bool) (t : ℕ) :
    ∃ (r : Fin t → ι → Bool) (E : Finset A), 2 ^ t * E.card ≤ Fintype.card A ∧
      ∀ x ∉ E, testedDisjunction (K := K) r (fun j => bitValue (y x j)) =
        bitValue (decide (∃ j, y x j = true)) := by
  classical
  let S : Finset A := Finset.univ.filter (fun x => ∃ j, y x j = true)
  obtain ⟨r, E, hE, ht⟩ := exists_disjunction_tests (K := K) S y
    (fun _ hx => (Finset.mem_filter.mp hx).2) t
  refine ⟨r, E, hE.trans (Finset.card_le_univ _), ?_⟩
  intro x hx
  have hlin (k : Fin t) :
      (∑ j, (if r k j then 1 else 0) * bitValue (K := K) (y x j)) =
        linearTest (K := K) (r k) (y x) := by
    apply Finset.sum_congr rfl
    intro j _
    cases r k j <;> cases y x j <;> simp
  simp only [testedDisjunction, hlin]
  by_cases hy : ∃ j, y x j = true
  · obtain ⟨k, hk⟩ := ht x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) hx
    have hz : (∏ i, (1 - linearTest (K := K) (r i) (y x))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp [hy, hz]
  · have hz (j : ι) : y x j = false := by
      cases h : y x j
      · rfl
      · exact (hy ⟨j, h⟩).elim
    simp [hy, linearTest_zero _ _ hz]

end Agafonov.Closing.ModThree
