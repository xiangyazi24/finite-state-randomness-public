import Agafonov.Algthermo.WindowOrder
import Agafonov.Algthermo.PairProfileObservations
import Agafonov.Algthermo.UniformProjection
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Agafonov.Algthermo.ConditioningLaw

/-!
# Information budgets for uniform coordinate windows

The coordinate overlap argument proves the finite information bound of
Kamae–Weiss, Lemma O.
-/

namespace Agafonov.Algthermo
open scoped BigOperators

private def earlier_inclusion {m s : ℕ} {g : Fin s → Fin m}
    (hg : StrictMono g) (i : Fin s) (j : Fin i.val) : Fin (g i).val :=
  ⟨(g ⟨j.val, j.isLt.trans i.isLt⟩).val, hg (show (⟨j.val, j.isLt.trans i.isLt⟩ : Fin s) < i from j.isLt)⟩

private theorem earlier_inclusion_injective {m s : ℕ} {g : Fin s → Fin m}
    (hg : StrictMono g) (i : Fin s) : Function.Injective (earlier_inclusion hg i) := by
  intro j k h
  have h' := congrArg Fin.val h
  apply Fin.ext
  have H := hg.injective (Fin.ext h')
  exact congrArg (fun t : Fin s => t.val) H

private theorem ordered_subset_coordinate_score
    {A Y : Type*} [Fintype A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hn : ∀ z, 0 ≤ p z)
    (g : Fin s → Fin m) (hg : StrictMono g) (i : Fin s) :
    let selected := projected_law p (fun z =>
      ((z.2, fun j : Fin i.val => z.1 (g ⟨j.val, j.isLt.trans i.isLt⟩)), z.1 (g i)))
    let full := projected_law p (fun z =>
      ((z.2, initial_coordinates (g i).isLt.le z.1), z.1 (g i)))
    conditional_log_score selected ≤ conditional_log_score full := by
  classical
  let e := earlier_inclusion hg i
  let P := fun j : Fin (g i).val => j ∈ Set.range e
  letI : DecidablePred P := Classical.decPred _
  let e' : Fin i.val ≃ {j // P j} :=
    Equiv.ofInjective e (earlier_inclusion_injective hg i)
  let f : {j // P j} → Fin i.val := e'.symm
  have he (j : Fin i.val) : (e' j).val = e j := rfl
  let b : (Y × ({j // P j} → A)) ≃ (Y × (Fin i.val → A)) :=
    (Equiv.refl Y).prodCongr
      { toFun := fun a j => a (e' j)
        invFun := fun a j => a (f j)
        left_inv := by intro a; funext j; simp [f]
        right_inv := by intro a; funext j; simp [f] }
  let coords : Fin (g i).val → Fin m :=
    fun j => ⟨j.val, j.isLt.trans (g i).isLt⟩
  let q := projected_law p (fun z => ((z.2,fun j : {j // P j} =>
    z.1 (coords j.val)),z.1 (g i)))
  have h := vector_conditioning_split p hn coords P (g i)
  change conditional_log_score q ≤ _ at h
  have eq : projected_law q (b.prodCongr (Equiv.refl A)) =
      projected_law p (fun z =>
        ((z.2, fun j : Fin i.val => z.1 (g ⟨j.val, j.isLt.trans i.isLt⟩)), z.1 (g i))) := by
    unfold q
    rw [projected_law_comp]
    rfl
  have hr := conditional_log_score_reindex q b
  rw [eq] at hr
  exact hr.le.trans h


/-- An ordered subvector uses at most its selected coordinate charges (Kamae–Weiss, Lemma O). -/
theorem ordered_subset_information_charge
    {A Y : Type*} [Fintype A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hn : ∀ z, 0 ≤ p z)
    (g : Fin s → Fin m) (hg : StrictMono g)
    (additive :
      (∑ i : Fin s, logarithmic_entropy (projected_law p (fun z => z.1 (g i)))) =
        logarithmic_entropy (projected_law p (fun z => fun i => z.1 (g i)))) :
    let q := projected_law p (fun z => ((fun i => z.1 (g i)), z.2))
    (logarithmic_entropy (projected_law q Prod.fst) +
      logarithmic_entropy (projected_law q Prod.snd) - logarithmic_entropy q) ≤
        ∑ i : Fin s, (logarithmic_entropy (projected_law p (fun z => z.1 (g i))) +
          conditional_log_score (projected_law p (fun z =>
            ((z.2, initial_coordinates (g i).isLt.le z.1), z.1 (g i))))) := by
  dsimp only
  let q := projected_law p (fun z => ((fun i => z.1 (g i)), z.2))
  have hq : ∀ z, 0 ≤ q z := projected_law_nonneg _ _ hn
  have eqfst : projected_law q Prod.fst = projected_law p (fun z => fun i => z.1 (g i)) := by
    unfold q
    rw [projected_law_comp]
    rfl
  have eqone (i : Fin s) : projected_law q (fun z => z.1 i) =
    projected_law p (fun z => z.1 (g i)) := by
    unfold q
    rw [projected_law_comp]
    rfl
  have indq : (∑ i : Fin s, logarithmic_entropy (projected_law q (fun z => z.1 i))) =
    logarithmic_entropy (projected_law q Prod.fst) := by
    simp only [eqone, eqfst]
    exact additive
  have hc := (vector_information_charge_total q hq indq).1
  dsimp only at hc
  change logarithmic_entropy (projected_law q Prod.fst) +
    logarithmic_entropy (projected_law q Prod.snd) - logarithmic_entropy q ≤ _
  rw [← hc]
  apply Finset.sum_le_sum
  intro i _
  rw [eqone]
  apply add_le_add_right
  unfold q
  rw [projected_law_comp]
  exact ordered_subset_coordinate_score p hn g hg i

private theorem logarithmic_entropy_uniform {A : Type*} [Fintype A] [Nonempty A]
    (p : A → ℝ) (H : ∀ a, p a = 1 / (Fintype.card A : ℝ)) :
    logarithmic_entropy p = Real.log (Fintype.card A : ℝ) := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold logarithmic_entropy
  simp only [H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_one_div, div_self hn, one_mul, Real.log_div one_ne_zero hn, Real.log_one, zero_sub, neg_neg]

private theorem logarithmic_entropy_uniform_word {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (p : (I → A) → ℝ)
    (H : ∀ w, p w = 1 / (Fintype.card A : ℝ) ^ Fintype.card I) :
    logarithmic_entropy p = (Fintype.card I : ℝ) * Real.log (Fintype.card A : ℝ) := by
  rw [logarithmic_entropy_uniform p]
  · rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
  · intro w
    rw [Fintype.card_fun, Nat.cast_pow]
    exact H w


private theorem projected_uniform_word
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (g : Fin s → Fin m) (hg : Function.Injective g) (w : Fin s → A) :
    projected_law p (fun z => z.1 ∘ g) w = 1 / (Fintype.card A : ℝ)^s := by
  classical
  rw [← show projected_law (projected_law p Prod.fst) (fun x => x ∘ g) =
      projected_law p (fun z => z.1 ∘ g) from projected_law_comp p _ _]
  have H := uniform_projection g hg w
  rw [Fintype.card_fin, Fintype.card_fin] at H
  refine Eq.trans ?_ H
  unfold projected_law
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∘ g = w
  · simpa only [hx, if_true, projected_law] using uniform x
  · simp only [hx, if_false]

private theorem projected_uniform_coordinate
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m : ℕ}
    (p : (Fin m → A) × Y → ℝ)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (i : Fin m) (a : A) :
    projected_law p (fun z => z.1 i) a = 1 / (Fintype.card A : ℝ) := by
  classical
  let g : Fin 1 → Fin m := fun _ => i
  have hg : Function.Injective g := fun _ _ _ => Subsingleton.elim _ _
  have H := projected_uniform_word p uniform g hg (fun _ => a)
  unfold projected_law at H ⊢
  have key (x : Fin m → A) : x ∘ g = (fun _ : Fin 1 => a) ↔ x i = a := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext j
      exact h
  simpa only [key, pow_one] using H

private theorem projected_uniform_entropy_additive
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (g : Fin s → Fin m) (hg : Function.Injective g) :
    (∑ i : Fin s, logarithmic_entropy (projected_law p (fun z => z.1 (g i)))) =
      logarithmic_entropy (projected_law p (fun z => z.1 ∘ g)) := by
  rw [logarithmic_entropy_uniform_word _ (fun w => by
    simpa only [Fintype.card_fin] using projected_uniform_word p uniform g hg w)]
  simp only [logarithmic_entropy_uniform _ (projected_uniform_coordinate p uniform _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]


private theorem ordered_finset_charge_sum
    {m : ℕ} (S : Finset (Fin m)) (p : Fin m → ℝ) :
    (∑ i : Fin S.card, p (S.orderEmbOfFin rfl i)) = ∑ a ∈ S, p a := by
  classical
  calc
    (∑ i : Fin S.card, p (S.orderEmbOfFin rfl i)) = ∑ a : S, p a := by
      exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _
        (fun i => rfl)
    _ = ∑ a ∈ S, p a := by
      rw [← Finset.sum_attach S]
      rfl

private theorem uniform_finset_information_charge
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hn : ∀ z, 0 ≤ p z)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (S : Finset (Fin m)) :
    let g := S.orderEmbOfFin rfl
    let q := projected_law p (fun z => ((fun i => z.1 (g i)), z.2))
    (logarithmic_entropy (projected_law q Prod.fst) +
      logarithmic_entropy (projected_law q Prod.snd) - logarithmic_entropy q) ≤
        ∑ a ∈ S, (logarithmic_entropy (projected_law p (fun z => z.1 a)) +
          conditional_log_score (projected_law p (fun z =>
            ((z.2, initial_coordinates a.isLt.le z.1), z.1 a)))) := by
  dsimp only
  rw [← ordered_finset_charge_sum]
  exact ordered_subset_information_charge p hn _ (S.orderEmbOfFin rfl).strictMono
    (projected_uniform_entropy_additive p uniform _ (S.orderEmbOfFin rfl).injective)

private theorem conditional_entropy_bound
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ)
    (h0 : ∀ v, 0 ≤ p v) (h1 : ∑ v, p v = 1) :
    logarithmic_entropy p - logarithmic_entropy (fun a => ∑ b, p (a,b)) ≤
      logarithmic_entropy (fun b => ∑ a, p (a,b)) := by
  let P : (Unit × A) × B → ℝ := fun z => p (z.1.2,z.2)
  have HH := conditional_entropy_forget P (fun z => h0 (z.1.2,z.2))
  change logarithmic_entropy P - logarithmic_entropy (fun ua : Unit × A => ∑ b, P (ua,b)) ≤
    logarithmic_entropy (fun z : Unit × B => ∑ a, p (a,z.2)) -
      logarithmic_entropy (fun _ : Unit => ∑ b, ∑ a, p (a,b)) at HH
  have hp : logarithmic_entropy P = logarithmic_entropy p := by
    unfold logarithmic_entropy P
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have ha : logarithmic_entropy (fun ua : Unit × A => ∑ b, P (ua,b)) =
      logarithmic_entropy (fun a => ∑ b, p (a,b)) := by
    unfold logarithmic_entropy P
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hb : logarithmic_entropy (fun z : Unit × B => ∑ a, p (a,z.2)) =
      logarithmic_entropy (fun b => ∑ a, p (a,b)) := by
    unfold logarithmic_entropy
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [hp, ha, hb] at HH
  have ht : 0 ≤ logarithmic_entropy (fun _ : Unit => ∑ b, ∑ a, p (a,b)) := by
    have ht : (∑ b, ∑ a, p (a,b)) = 1 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      exact h1
    simp [logarithmic_entropy, ht]
  exact HH.trans (sub_le_self _ ht)
private theorem coordinate_charge_bound {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A]
    (S : J → Finset A) (p : A → ℝ) (r : ℕ)
    (hn : ∀ a, 0 ≤ p a)
    (hm : ∀ a, ((Finset.univ : Finset J).filter fun j => a ∈ S j).card ≤ r) :
    (∑ j, ∑ a ∈ S j, p a) ≤ (r : ℝ) * ∑ a, p a := by
  classical
  calc
    (∑ j, ∑ a ∈ S j, p a) = ∑ j, ∑ a, if a ∈ S j then p a else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr
      ext a
      simp
    _ = ∑ a, ∑ j, if a ∈ S j then p a else 0 := Finset.sum_comm
    _ = ∑ a, ((((Finset.univ : Finset J).filter fun j => a ∈ S j).card : ℕ) : ℝ) * p a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ ∑ a, (r : ℝ) * p a := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm a)) (hn a)
    _ = (r : ℝ) * ∑ a, p a := (Finset.mul_sum _ _ _).symm


private theorem projected_law_snd
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (b : B) :
    projected_law p Prod.snd b = ∑ a, p (a,b) := by
  classical
  unfold projected_law
  rw [Fintype.sum_prod_type]
  simp

/-- Coordinate overlap bounds the information of uniform subvectors (Kamae–Weiss, Lemma O). -/
theorem uniform_vector_information_budget
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m R r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hn : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (S : Fin R → Finset (Fin m)) (I : ℝ)
    (overlap : ∀ a, ((Finset.univ : Finset (Fin R)).filter fun j => a ∈ S j).card ≤ r)
    (site : ∀ j,
      let g := (S j).orderEmbOfFin rfl
      let q := projected_law p (fun z => ((fun i => z.1 (g i)), z.2))
      I ≤ logarithmic_entropy (projected_law q Prod.fst) +
        logarithmic_entropy (projected_law q Prod.snd) - logarithmic_entropy q) :
    (R : ℝ) * I ≤ (r : ℝ) * logarithmic_entropy (projected_law p Prod.snd) := by
  let charge := fun i : Fin m =>
    logarithmic_entropy (projected_law p (fun z => z.1 i)) +
      conditional_log_score
        (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i)))
  have hcharge (i : Fin m) : 0 ≤ charge i := by
    let q := projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i))
    have hq : ∀ z, 0 ≤ q z := projected_law_nonneg p _ hn
    have hqsum : (∑ z, q z) = 1 := (projected_law_sum _ _).trans hm
    have h := conditional_entropy_bound q hq hqsum
    have E : (fun b => ∑ a, q (a,b)) = projected_law p (fun z => z.1 i) := by
      funext b
      rw [← projected_law_snd]
      unfold q
      rw [projected_law_comp]
      rfl
    change 0 ≤ logarithmic_entropy (projected_law p (fun z => z.1 i)) + conditional_log_score q
    rw [conditional_log_score_eq q hq, ← E, ← add_sub_assoc, sub_nonneg, add_comm]
    exact ((sub_le_iff_le_add).mp h).trans_eq (add_comm _ _)
  have ha : (∑ i : Fin m, logarithmic_entropy (projected_law p (fun z => z.1 i))) =
    logarithmic_entropy (projected_law p Prod.fst) :=
    projected_uniform_entropy_additive p uniform id Function.injective_id
  have htotal : ∑ i, charge i ≤ logarithmic_entropy (projected_law p Prod.snd) :=
    (vector_information_charge_total p hn ha).2
  calc
    (R : ℝ) * I = ∑ _j : Fin R, I := by simp [nsmul_eq_mul]
    _ ≤ ∑ j, ∑ a ∈ S j, charge a := Finset.sum_le_sum fun j _ =>
      (site j).trans (uniform_finset_information_charge p hn uniform (S j))
    _ ≤ (r : ℝ) * ∑ a, charge a := coordinate_charge_bound S charge r hcharge overlap
    _ ≤ (r : ℝ) * logarithmic_entropy (projected_law p Prod.snd) :=
      mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg _)


private theorem projected_law_injective_on_image {A B : Type*} [Fintype A]
    (p : A → ℝ) (f : A → B) (hf : Function.Injective f) (a : A) :
    projected_law p f (f a) = p a := by
  classical
  unfold projected_law
  simp only [hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem projected_law_off_image {A B : Type*} [Fintype A]
    (p : A → ℝ) (f : A → B) (b : B) (hb : b ∉ Set.range f) :
    projected_law p f b = 0 := by
  classical
  unfold projected_law
  apply Finset.sum_eq_zero
  intro a _
  exact if_neg (fun e => hb ⟨a,e⟩)

private theorem logarithmic_entropy_injective {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (f : A → B) (hf : Function.Injective f) :
    logarithmic_entropy (projected_law p f) = logarithmic_entropy p := by
  classical
  unfold logarithmic_entropy
  congr 1
  let g := fun b => projected_law p f b * Real.log (projected_law p f b)
  calc
    (∑ b, g b) = ∑ b ∈ Finset.univ.image f, g b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have H : b ∉ Set.range f := by
        rintro ⟨a,e⟩
        exact hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, e⟩)
      simp [g, projected_law_off_image p f b H]
    _ = ∑ a, g (f a) := Finset.sum_image (fun _ _ _ _ h => hf h)
    _ = _ := by simp only [g, projected_law_injective_on_image p f hf]


private theorem conditional_log_score_map
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : B × A → ℝ) (hn : ∀ z, 0 ≤ p z) (f : B → C) :
    conditional_log_score (projected_law p (fun z => (f z.1,z.2))) ≤
      conditional_log_score p := by
  let lift := fun z : B × A => ((f z.1,z.1),z.2)
  let P := projected_law p lift
  let Q := projected_law p (fun z => (f z.1,z.2))
  have hP : ∀ z, 0 ≤ P z := projected_law_nonneg _ _ hn
  have hQ : ∀ z, 0 ≤ Q z := projected_law_nonneg _ _ hn
  have keep : Function.Injective lift := by
    intro a b h
    exact congrArg (fun x : (C × B) × A => (x.1.2,x.2)) h
  have joint : logarithmic_entropy P = logarithmic_entropy p :=
    logarithmic_entropy_injective _ _ keep
  have mar : logarithmic_entropy (fun cb => ∑ a, P (cb,a)) =
      logarithmic_entropy (fun b => ∑ a, p (b,a)) := by
    have E : (fun cb => ∑ a, P (cb,a)) =
      projected_law (fun b => ∑ a, p (b,a)) (fun b => (f b,b)) := by
      funext x
      rw [← projected_law_fst, ← funext (projected_law_fst p)]
      unfold P
      rw [projected_law_comp, projected_law_comp]
      rfl
    rw [E]
    exact logarithmic_entropy_injective _ _ (fun _ _ h => congrArg Prod.snd h)
  have keepQ : (fun ca : C × A => ∑ b, P ((ca.1,b),ca.2)) = Q := by
    funext z
    rw [← projected_law_drop_middle]
    unfold P
    rw [projected_law_comp]
    rfl
  have h := forget_conditioning_log_score P hP
  rw [keepQ, conditional_log_score_eq Q hQ, conditional_log_score_eq P hP, joint, mar] at h
  rw [conditional_log_score_eq Q hQ, conditional_log_score_eq p hn]
  exact h

private noncomputable def vector_pair_information
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) : ℝ :=
  logarithmic_entropy (projected_law p Prod.fst) +
    logarithmic_entropy (projected_law p Prod.snd) - logarithmic_entropy p

private theorem information_eq_swapped_score
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ)
    (hn : ∀ z, 0 ≤ p z) :
    vector_pair_information p =
      logarithmic_entropy (projected_law p Prod.fst) +
        conditional_log_score (projected_law p Prod.swap) := by
  let q := projected_law p (Equiv.prodComm A B)
  have hq : ∀ z, 0 ≤ q z := projected_law_nonneg _ _ hn
  have h := conditional_log_score_eq q hq
  have E : (fun b => ∑ a, q (b,a)) = projected_law p Prod.snd := by
    funext b
    rw [← projected_law_fst]
    unfold q
    rw [projected_law_comp]
    rfl
  rw [E, logarithmic_entropy_equiv p (Equiv.prodComm A B)] at h
  unfold vector_pair_information
  rw [add_sub_assoc]
  exact congrArg (_ + ·) h.symm

private theorem information_map_right
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A × B → ℝ) (hn : ∀ z, 0 ≤ p z) (f : B → C) :
    vector_pair_information (projected_law p (fun z => (z.1,f z.2))) ≤
      vector_pair_information p := by
  let q := projected_law p (fun z => (z.1,f z.2))
  have hq : ∀ z, 0 ≤ q z := projected_law_nonneg _ _ hn
  change vector_pair_information q ≤ vector_pair_information p
  rw [information_eq_swapped_score q hq, information_eq_swapped_score p hn]
  have E : projected_law q Prod.fst = projected_law p Prod.fst := by
    unfold q
    rw [projected_law_comp]
    rfl
  rw [E]
  apply add_le_add_right
  have h := conditional_log_score_map (projected_law p Prod.swap)
    (projected_law_nonneg _ _ hn) f
  rw [projected_law_comp] at h
  unfold q
  rw [projected_law_comp]
  exact h


/-- Uniform windows have an information budget controlled by overlap (Kamae–Weiss, Lemma O). -/
theorem uniform_window_information_bound
    {A Y C : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Fintype C] {m R r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hn : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (S : Fin R → Finset (Fin m)) (mask : Fin R → Y → C) (I : ℝ)
    (overlap : ∀ a, ((Finset.univ : Finset (Fin R)).filter fun j => a ∈ S j).card ≤ r)
    (site : ∀ j,
      let g := (S j).orderEmbOfFin rfl
      I ≤ vector_pair_information (projected_law p (fun z =>
        ((fun i => z.1 (g i)), mask j z.2)))) :
    (R : ℝ) * I ≤ (r : ℝ) * logarithmic_entropy (projected_law p Prod.snd) := by
  apply uniform_vector_information_budget p hn hm uniform S I overlap
  intro j
  let g := (S j).orderEmbOfFin rfl
  let q := projected_law p (fun z => ((fun i => z.1 (g i)), z.2))
  have qn : ∀ z, 0 ≤ q z := projected_law_nonneg _ _ hn
  have h := information_map_right q qn (mask j)
  unfold q at h
  rw [projected_law_comp] at h
  exact (site j).trans h

end Agafonov.Algthermo

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators

/-- Reordering the first component preserves the mutual information. -/
theorem vector_pair_information_left_equiv
    {A A' B : Type*} [Fintype A] [Fintype A'] [Fintype B]
    (p : A × B → ℝ) (e : A ≃ A') :
    vector_pair_information (projected_law p (fun z => (e z.1,z.2))) =
      vector_pair_information p := by
  let E := Equiv.prodCongr e (Equiv.refl B)
  let q := projected_law p (fun z => (e z.1,z.2))
  have F : projected_law q Prod.fst = projected_law (projected_law p Prod.fst) e := by
    unfold q
    rw [projected_law_comp, projected_law_comp]
    rfl
  have S : projected_law q Prod.snd = projected_law p Prod.snd := by
    unfold q
    rw [projected_law_comp]
    rfl
  have H : logarithmic_entropy q = logarithmic_entropy p := logarithmic_entropy_equiv p E
  change vector_pair_information q = vector_pair_information p
  unfold vector_pair_information
  rw [F, S, H, logarithmic_entropy_equiv]

/-- Reordering an already projected first component preserves the information. -/
theorem vector_pair_information_projection_left_equiv
    {D A A' B : Type*} [Fintype D] [Fintype A] [Fintype A'] [Fintype B]
    (p : D → ℝ) (g : D → A × B) (e : A ≃ A') :
    vector_pair_information (projected_law p (fun z => (e (g z).1,(g z).2))) =
      vector_pair_information (projected_law p g) := by
  have H := vector_pair_information_left_equiv (projected_law p g) e
  rw [projected_law_comp] at H
  exact H

private theorem sorted_information_eq
    {A Y C : Type*} [Fintype A] [Fintype Y] [Fintype C] {m r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (S : Finset (Fin m))
    (h : S.card = r) (embed : Fin r → Fin m) (mask : Y → C)
    (e : Fin r ≃ Fin r) (E : ∀ i, S.orderEmbOfFin h i = embed (e i)) :
    vector_pair_information
        (projected_law p (fun z => ((fun i => z.1 (S.orderEmbOfFin rfl i)), mask z.2))) =
      vector_pair_information
        (projected_law p (fun z => ((fun i => z.1 (embed i)), mask z.2))) := by
  subst r
  let ep : (Fin S.card → A) ≃ (Fin S.card → A) :=
    ⟨fun w i => w (e i), fun w i => w (e.symm i),
      fun w => funext (fun i => congrArg w (e.apply_symm_apply i)),
      fun w => funext (fun i => congrArg w (e.symm_apply_apply i))⟩
  have W := vector_pair_information_projection_left_equiv p
    (fun z : (Fin m → A) × Y => ((fun i => z.1 (embed i)), mask z.2)) ep
  have O : (fun z : (Fin m → A) × Y =>
      ((fun i => z.1 (S.orderEmbOfFin rfl i)), mask z.2)) =
      (fun z : (Fin m → A) × Y => (ep (fun i => z.1 (embed i)), mask z.2)) := by
    funext z
    apply Prod.ext
    swap
    · rfl
    funext i
    exact congrArg z.1 (E i)
  rw [O, W]

/-- The window bound also accepts windows in their original ordered tuple
form, without assuming that their coordinates were sorted in the merge. -/
theorem uniform_injected_window_information_bound
    {A Y C : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Fintype C] {m R r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hn : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (uniform : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ)^m)
    (embed : Fin R → Fin r → Fin m) (injective : ∀ j, Function.Injective (embed j))
    (mask : Fin R → Y → C) (I : ℝ)
    (overlap : ∀ a, ((Finset.univ : Finset (Fin R)).filter fun j =>
      a ∈ (Finset.univ : Finset (Fin r)).image (embed j)).card ≤ r)
    (site : ∀ j, I ≤ vector_pair_information
      (projected_law p (fun z => ((fun i => z.1 (embed j i)), mask j z.2)))) :
    (R : ℝ) * I ≤ (r : ℝ) * logarithmic_entropy (projected_law p Prod.snd) := by
  classical
  let S (j : Fin R) := (Finset.univ : Finset (Fin r)).image (embed j)
  apply uniform_window_information_bound p hn hm uniform S mask I overlap
  intro j
  obtain ⟨h, e, E⟩ := injected_window_order (embed j) (injective j)
  dsimp only
  rw [sorted_information_eq p (S j) h (embed j) (mask j) e E]
  exact site j

/-- The finite-window estimate on one actual pair-profile block.
The equality of the raw-window site observations is required only
on the sampled words, then transported by their common profile. -/
theorem paired_sample_window_information_bound
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {m n r : ℕ} (x : ℕ → Fin r → A) (z : ℕ → B)
    (law : (n : ℕ) → (Fin n → (Fin r → A) × B) → ℝ)
    (right : ∀ n w, (∑ c : (Fin r → A) × B, law (n + 1) (Fin.snoc w c)) = law n w)
    (left : ∀ n w, (∑ c : (Fin r → A) × B, law (n + 1) (Fin.cons c w)) = law n w)
    (nonneg : ∀ w, 0 ≤ law (n + 1) w) (norm : ∑ w, law (n + 1) w = 1)
    (g : (Fin (n + 1) → (Fin r → A) × B) → Fin m → A)
    (l : Filter ℕ) [l.NeBot] (sub : l ≤ atTop)
    (hprofile : ∀ w, Tendsto (frequency fun t =>
      (fun j : Fin (n + 1) => (x (t + j.val), z (t + j.val))) = w) l (𝓝 (law (n + 1) w)))
    (laws : ∀ w, Tendsto (frequency fun t =>
      g (fun j : Fin (n + 1) => (x (t + j.val), z (t + j.val))) = w)
        atTop (𝓝 (1 / (Fintype.card A : ℝ) ^ m)))
    (embed : Fin (n + 1) → Fin r → Fin m) (hinj : ∀ j, Function.Injective (embed j))
    (overlap : ∀ a, ((Finset.univ : Finset (Fin (n + 1))).filter fun j =>
      a ∈ (Finset.univ : Finset (Fin r)).image (embed j)).card ≤ r)
    (agree : ∀ t j, (fun i => g (fun k : Fin (n + 1) =>
      (x (t + k.val), z (t + k.val))) (embed j i)) = x (t + j.val)) :
    ((n + 1 : ℕ) : ℝ) * vector_pair_information (fun c => law 1 (fun _ => c)) ≤
      (r : ℝ) * logarithmic_entropy
        (samplePushforward (law (n + 1)) (fun w j => (w j).2)) := by
  classical
  let q := law (n + 1)
  let push (w : Fin (n + 1) → (Fin r → A) × B) := (g w, fun j => (w j).2)
  let p := projected_law q push
  have P : projected_law p Prod.fst = samplePushforward q g := by
    unfold p
    rw [projected_law_comp]
    rfl
  have Q : projected_law p Prod.snd = samplePushforward q (fun w j => (w j).2) := by
    unfold p
    rw [projected_law_comp]
    rfl
  rw [← Q]
  have U (a : Fin m → A) : projected_law p Prod.fst a = 1 / (Fintype.card A : ℝ) ^ m := by
    rw [P]
    exact tendsto_nhds_unique
      (tendsto_observed_profile _ g a l q hprofile) ((laws a).mono_left sub)
  apply uniform_injected_window_information_bound p (projected_law_nonneg _ _ nonneg)
    ((projected_law_sum _ _).trans norm) U embed hinj (fun j w => w j) _ overlap
  intro j
  let G (w : Fin (n + 1) → (Fin r → A) × B) := ((fun i => g w (embed j i)), (w j).2)
  have FG : samplePushforward q G = samplePushforward q (fun w => w j) := by
    apply samplePushforward_eq_of_sample_eq _ G _ _ l q hprofile
    intro t
    apply Prod.ext
    · exact agree t j
    · rfl
  have H : samplePushforward q (fun w => w j) = fun c => law 1 (fun _ => c) := by
    funext a
    have E := stationary_sample_projection law right left id a n j
    change samplePushforward q (fun w => w j) a = _ at E
    rw [E]
    unfold samplePushforward
    simp
  unfold p
  rw [projected_law_comp]
  change _ ≤ vector_pair_information (samplePushforward q G)
  rw [FG, H]

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.ordered_subset_information_charge

#print axioms Agafonov.Algthermo.uniform_vector_information_budget

#print axioms Agafonov.Algthermo.uniform_window_information_bound

#print axioms Agafonov.Algthermo.vector_pair_information_left_equiv

#print axioms Agafonov.Algthermo.vector_pair_information_projection_left_equiv

#print axioms Agafonov.Algthermo.uniform_injected_window_information_bound

#print axioms Agafonov.Algthermo.paired_sample_window_information_bound
