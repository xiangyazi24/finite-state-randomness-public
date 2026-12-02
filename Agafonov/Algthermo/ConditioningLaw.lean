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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic

/-!
# Composing finite coordinate projections

A law projected to nested tuples can be pushed forward in either one or
two steps. This includes the conditional laws obtained by dropping some
coordinates while retaining the queried coordinate and the mask.
-/

namespace Agafonov.Algthermo
open scoped BigOperators

/-- Push a finite law through an observation map (Kamae–Weiss, Lemma O). -/
noncomputable def projected_law
    {A B : Type*} [Fintype A] (p : A → ℝ) (f : A → B) (b : B) : ℝ := by
  classical
  exact ∑ a, if f a = b then p a else 0

/-- Projection preserves nonnegative masses (Kamae–Weiss, Lemma O). -/
theorem projected_law_nonneg
    {A B : Type*} [Fintype A] (p : A → ℝ) (f : A → B)
    (h : ∀ a, 0 ≤ p a) : ∀ b, 0 ≤ projected_law p f b := by
  classical
  intro b
  unfold projected_law
  exact Finset.sum_nonneg fun a _ => by split <;> simp_all

/-- Projection preserves total mass (Kamae–Weiss, Lemma O). -/
theorem projected_law_sum
    {A B : Type*} [Fintype A] [Fintype B] (p : A → ℝ) (f : A → B) :
    (∑ b, projected_law p f b) = ∑ a, p a := by
  classical
  unfold projected_law
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

/-- Successive projections agree with their composite (Kamae–Weiss, Lemma O). -/
theorem projected_law_comp
    {A B C : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (f : A → B) (g : B → C) :
    projected_law (projected_law p f) g = projected_law p (g ∘ f) := by
  classical
  funext c
  unfold projected_law
  calc
    (∑ b, if g b = c then ∑ a, if f a = b then p a else 0 else 0) =
        ∑ b, ∑ a, if g b = c then (if f a = b then p a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      split <;> simp_all
    _ = ∑ a, ∑ b, if g b = c then (if f a = b then p a else 0) else 0 := Finset.sum_comm
    _ = ∑ a, if (g ∘ f) a = c then p a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have pwise : ∀ b, (if g b = c then (if f a = b then p a else 0) else 0) =
          if b = f a then (if g (f a) = c then p a else 0) else 0 := by
        intro b
        by_cases h : b = f a
        · subst b
          simp
        · simp [h, Ne.symm h]
      simp only [pwise, Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
      rfl

/-- Dropping the middle component sums over its fibers (Kamae–Weiss, Lemma O). -/
theorem projected_law_drop_middle
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (ab : A × B) :
    projected_law p (fun z => (z.1.1,z.2)) ab = ∑ c, p ((ab.1,c),ab.2) := by
  classical
  obtain ⟨a,b⟩ := ab
  unfold projected_law
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Prod.mk.injEq, ite_and]
  have inner (x : A) (c : C) :
      (∑ y, if x = a then if y = b then p ((x,c),y) else 0 else 0) =
        if x = a then p ((x,c),b) else 0 := by
    split <;> simp_all
  simp only [inner]
  rw [Finset.sum_comm]
  simp

private theorem mean_log_le_self {A : Type*} [Fintype A] (p v : A→ℝ)
    (pn : ∀ a, 0≤p a) (vn : ∀ a, 0≤v a)
    (ps : ∑ a, p a=1) (vs : ∑ a, v a=1)
    (support : ∀ a, 0<p a → 0<v a) :
    (∑ a, p a * Real.log (v a)) ≤ ∑ a, p a * Real.log (p a) := by
  have point (a : A) : p a * Real.log (v a) ≤ p a * Real.log (p a)+(v a-p a) := by
    by_cases H : p a=0
    · simpa [H] using vn a
    · have pa := lt_of_le_of_ne (pn a) (Ne.symm H)
      have va := support a pa
      have C := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos va pa)) (pn a)
      rw [Real.log_div va.ne' pa.ne',mul_sub] at C
      have E : p a * (v a / p a) = v a := by
        field_simp [H]
      rw [mul_sub,E,mul_one] at C
      exact sub_le_iff_le_add.mp C |>.trans_eq (add_comm _ _)
  calc
    _ ≤ ∑ a, (p a * Real.log (p a)+(v a-p a)) :=
      Finset.sum_le_sum (fun a _ => point a)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ps,vs,sub_self,add_zero]

private theorem fiber_log_le
    {A : Type*} [Fintype A] (p v : A → ℝ)
    (pn : ∀ a, 0 ≤ p a) (vn : ∀ a, 0 ≤ v a)
    (vs : ∑ a, v a = 1)
    (support : ∀ a, 0 < p a → 0 < v a) :
    (∑ a, p a * Real.log (v a)) ≤ ∑ a, p a * Real.log (p a / ∑ b, p b) := by
  let s := ∑ a, p a
  change _ ≤ ∑ a, p a * Real.log (p a/s)
  have sn : 0 ≤ s := Finset.sum_nonneg fun a _ => pn a
  by_cases sz : s = 0
  · have hz : ∀ a, p a = 0 := by
      intro a
      apply le_antisymm _ (pn a)
      have h : p a ≤ s := Finset.single_le_sum (fun b _ => pn b) (Finset.mem_univ a)
      rwa [sz] at h
    simp [hz]
  · have sp := lt_of_le_of_ne sn (Ne.symm sz)
    let q := fun a => p a / s
    have qn : ∀ a, 0 ≤ q a := fun a => div_nonneg (pn a) sn
    have qs : ∑ a, q a = 1 := by
      simp only [q, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ sz
    have hsupp : ∀ a, 0 < q a → 0 < v a :=
      fun a h => support a (by simpa only [zero_mul] using (lt_div_iff₀ sp).mp h)
    have h := mul_le_mul_of_nonneg_left (mean_log_le_self q v qn vn qs vs hsupp) sn
    have scale (g : A → ℝ) :
        s * (∑ a, q a * g a) = ∑ a, p a * g a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hh : s * q a = p a := by
        unfold q
        field_simp [sz]
      rw [← mul_assoc, hh]
    rw [scale, scale] at h
    exact h



/-- Mean log conditional probability of the last component (Kamae–Weiss, Lemma O). -/
noncomputable def conditional_log_score {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) : ℝ :=
  ∑ a, ∑ b, p (a,b) * Real.log (p (a,b) / ∑ d, p (a,d))

/-- Forgetting conditioning coordinates increases conditional entropy (Kamae–Weiss, Lemma O). -/
theorem forget_conditioning_log_score
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (h0 : ∀ v, 0 ≤ p v) :
    conditional_log_score (fun ab : A × B => ∑ c, p ((ab.1,c),ab.2)) ≤
      conditional_log_score p := by
  classical
  unfold conditional_log_score
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  let q : B → ℝ := fun b => ∑ c, p ((a,c),b)
  change (∑ b, q b * Real.log (q b / ∑ d, q d)) ≤ _
  have qn : ∀ b, 0 ≤ q b := fun b => Finset.sum_nonneg fun c _ => h0 ((a,c),b)
  let s := ∑ b, q b
  by_cases sz : s = 0
  · have hpz : ∀ c b, p ((a,c),b) = 0 := by
      intro c b
      have h : p ((a,c),b) ≤ q b :=
        Finset.single_le_sum (fun e _ => h0 ((a,e),b)) (Finset.mem_univ c)
      have H : q b ≤ s := Finset.single_le_sum (fun v _ => qn v) (Finset.mem_univ b)
      exact le_antisymm (by simpa only [sz] using h.trans H) (h0 ((a,c),b))
    have hqz : ∀ b, q b = 0 := by intro b; simp [q, hpz]
    simp [hpz, hqz]
  · have sn : 0 ≤ s := Finset.sum_nonneg fun b _ => qn b
    have sp : 0 < s := lt_of_le_of_ne sn (Ne.symm sz)
    let v : B → ℝ := fun b => q b / s
    have vn : ∀ b, 0 ≤ v b := fun b => div_nonneg (qn b) sn
    have vs : ∑ b, v b = 1 := by
      simp only [v, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ sz
    change (∑ b, q b * Real.log (v b)) ≤ _
    calc
      (∑ b, q b * Real.log (v b)) =
          ∑ c, ∑ b, p ((a,c),b) * Real.log (v b) := by
        simp only [q, Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ ∑ c, ∑ b, p ((a,c),b) * Real.log (p ((a,c),b) / ∑ d, p ((a,c),d)) := by
        apply Finset.sum_le_sum
        intro c _
        apply fiber_log_le _ _ (fun b => h0 ((a,c),b)) vn vs
        intro b h
        have hb : p ((a,c),b) ≤ q b :=
          Finset.single_le_sum (fun e _ => h0 ((a,e),b)) (Finset.mem_univ c)
        exact div_pos (h.trans_le hb) sp


/-- Shannon entropy of a finite law in natural units (Kamae–Weiss, Lemma O). -/
noncomputable def logarithmic_entropy {A : Type*} [Fintype A]
    (p : A → ℝ) : ℝ :=
  -(∑ a, p a * Real.log (p a))

/-- The mean conditional log score is the entropy difference (Kamae–Weiss, Lemma O). -/
theorem conditional_log_score_eq
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ)
    (h0 : ∀ v, 0 ≤ p v) :
    conditional_log_score p =
      logarithmic_entropy (fun a => ∑ b, p (a,b)) - logarithmic_entropy p := by
  unfold conditional_log_score logarithmic_entropy
  rw [Fintype.sum_prod_type, neg_sub_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  let s := ∑ b, p (a,b)
  change (∑ b, p (a,b) * Real.log (p (a,b) / s)) =
    (∑ b, p (a,b) * Real.log (p (a,b))) - s * Real.log s
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hz : p (a,b) = 0
  · simp [hz]
  have hp := lt_of_le_of_ne (h0 (a,b)) (Ne.symm hz)
  have H : p (a,b) ≤ s :=
    Finset.single_le_sum (fun v _ => h0 (a,v)) (Finset.mem_univ b)
  rw [Real.log_div hz (hp.trans_le H).ne', mul_sub]


/-- The finite entropy sum in natural logarithms (Kamae–Weiss, Lemma O). -/
theorem logarithmic_entropy_eq_sum {A : Type*} [Fintype A] (p : A → ℝ) :
    logarithmic_entropy p = ∑ a, -(p a) * Real.log (p a) := by
  unfold logarithmic_entropy
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- Conditional entropy increases when a coordinate is forgotten (Kamae–Weiss, Lemma O). -/
theorem conditional_entropy_forget
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : (A × C) × B → ℝ) (h0 : ∀ v, 0 ≤ p v) :
    let q : A × B → ℝ := fun ab => ∑ c, p ((ab.1,c),ab.2)
    logarithmic_entropy p - logarithmic_entropy (fun ac => ∑ b, p (ac,b)) ≤
      logarithmic_entropy q - logarithmic_entropy (fun a => ∑ b, q (a,b)) := by
  let q : A × B → ℝ := fun ab => ∑ c, p ((ab.1,c),ab.2)
  have hq : ∀ ab, 0 ≤ q ab := fun ab => Finset.sum_nonneg fun c _ => h0 ((ab.1,c),ab.2)
  have h := forget_conditioning_log_score p h0
  change conditional_log_score q ≤ conditional_log_score p at h
  rw [conditional_log_score_eq q hq, conditional_log_score_eq p h0] at h
  simpa only [neg_sub] using neg_le_neg h


private theorem vector_conditioning_more
    {A Y : Type*} [Fintype A] [Fintype Y]
    {m s t : ℕ} (p : (Fin m → A) × Y → ℝ)
    (h0 : ∀ v, 0 ≤ p v) (short : Fin s → Fin m)
    (extra : Fin t → Fin m) (i : Fin m) :
    let fine := projected_law p (fun (z : (Fin m → A) × Y) =>
      (((z.2, fun j => z.1 (short j)), fun j => z.1 (extra j)), z.1 i))
    let coarse := projected_law p (fun (z : (Fin m → A) × Y) => ((z.2, fun j => z.1 (short j)), z.1 i))
    logarithmic_entropy fine - logarithmic_entropy (fun a => ∑ b, fine (a,b)) ≤
      logarithmic_entropy coarse - logarithmic_entropy (fun a => ∑ b, coarse (a,b)) := by
  dsimp only
  let fine := projected_law p (fun (z : (Fin m → A) × Y) =>
      (((z.2, fun j => z.1 (short j)), fun j => z.1 (extra j)), z.1 i))
  let coarse := projected_law p (fun (z : (Fin m → A) × Y) => ((z.2, fun j => z.1 (short j)), z.1 i))
  have hf : ∀ z, 0 ≤ fine z := projected_law_nonneg _ _ h0
  have H := conditional_entropy_forget fine hf
  have eq : (fun z : (Y × (Fin s → A)) × A =>
      ∑ c : Fin t → A, fine ((z.1,c),z.2)) = coarse := by
    funext z
    rw [← projected_law_drop_middle]
    change projected_law (projected_law p _) _ z = _
    rw [projected_law_comp]
    rfl
  change logarithmic_entropy fine - logarithmic_entropy (fun a => ∑ b, fine (a,b)) ≤
    logarithmic_entropy _ - logarithmic_entropy _ at H
  rw [eq] at H
  exact H


private def split_coordinates
    {I C : Type*} (S : I → Prop) [DecidablePred S] :
    (I → C) ≃ (({i // S i} → C) × ({i // ¬ S i} → C)) where
  toFun f := (fun i => f i.val, fun i => f i.val)
  invFun g i := if h : S i then g.1 ⟨i,h⟩ else g.2 ⟨i,h⟩
  left_inv f := by
    funext i
    by_cases hi : S i <;> simp [hi]
  right_inv g := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]

private theorem projected_law_equiv
    {A B : Type*} [Fintype A] (p : A → ℝ) (e : A ≃ B) (b : B) :
    projected_law p e b = p (e.symm b) := by
  classical
  unfold projected_law
  have H (a : A) : e a = b ↔ a = e.symm b := e.apply_eq_iff_eq_symm_apply
  simp [H]

/-- A bijective recoding preserves entropy (Kamae–Weiss, Lemma O). -/
theorem logarithmic_entropy_equiv
    {A B : Type*} [Fintype A] [Fintype B] (p : A → ℝ) (e : A ≃ B) :
    logarithmic_entropy (projected_law p e) = logarithmic_entropy p := by
  unfold logarithmic_entropy
  congr 1
  exact Fintype.sum_equiv e.symm _ _ (fun b => by rw [projected_law_equiv])


/-- A bijective recoding of the conditioning alphabet preserves its score (Kamae–Weiss, Lemma O). -/
theorem conditional_log_score_reindex
    {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]
    (p : A × B → ℝ) (e : A ≃ C) :
    conditional_log_score (projected_law p (e.prodCongr (Equiv.refl B))) =
      conditional_log_score p := by
  unfold conditional_log_score
  apply Fintype.sum_equiv e.symm
  intro c
  apply Finset.sum_congr rfl
  intro b _
  have E (y : B) : projected_law p (e.prodCongr (Equiv.refl B)) (c,y) =
      p (e.symm c,y) := projected_law_equiv p (e.prodCongr (Equiv.refl B)) (c,y)
  simp only [E]

/-- A coordinate split can only increase a conditional log score (Kamae–Weiss, Lemma O). -/
theorem vector_conditioning_split
    {A Y I : Type*} [Fintype A] [Fintype Y] [Fintype I] [DecidableEq I]
    {m : ℕ} (p : (Fin m → A) × Y → ℝ)
    (h0 : ∀ v, 0 ≤ p v) (coords : I → Fin m) (S : I → Prop) [DecidablePred S]
    [Fintype {i // S i}] [Fintype {i // ¬ S i}] (i : Fin m) :
    let full := projected_law p (fun z => ((z.2, fun j => z.1 (coords j)), z.1 i))
    let kept := projected_law p (fun z => ((z.2, fun j : {j // S j} =>
      z.1 (coords j.val)), z.1 i))
    conditional_log_score kept ≤ conditional_log_score full := by
  let full := projected_law p (fun z => ((z.2, fun j => z.1 (coords j)), z.1 i))
  let kept := projected_law p (fun z => ((z.2, fun j : {j // S j} =>
    z.1 (coords j.val)), z.1 i))
  let e : (Y × (I → A)) ≃ ((Y × ({j // S j} → A)) × ({j // ¬ S j} → A)) :=
    ((Equiv.refl Y).prodCongr (split_coordinates S)).trans (Equiv.prodAssoc _ _ _).symm
  let f := e.prodCongr (Equiv.refl A)
  let fine := projected_law full f
  have hfull : ∀ z, 0 ≤ full z := projected_law_nonneg _ _ h0
  have hfine : ∀ z, 0 ≤ fine z := projected_law_nonneg _ _ hfull
  have h := forget_conditioning_log_score fine hfine
  have hEq : (fun z : (Y × ({j // S j} → A)) × A =>
      ∑ c : {j // ¬ S j} → A, fine ((z.1,c),z.2)) = kept := by
    funext z
    rw [← projected_law_drop_middle]
    change projected_law (projected_law full f) _ z = kept z
    rw [projected_law_comp]
    unfold full
    rw [projected_law_comp]
    rfl
  rw [hEq] at h
  exact h.trans_eq (conditional_log_score_reindex full e)


/-- The first projection is summation over second components (Kamae–Weiss, Lemma O). -/
theorem projected_law_fst
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (a : A) :
    projected_law p Prod.fst a = ∑ b, p (a,b) := by
  classical
  unfold projected_law
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- The initial segment of a finite coordinate vector (Kamae–Weiss, Lemma O). -/
def initial_coordinates {m k : ℕ} (h : k ≤ m) (x : Fin m → A) :
    Fin k → A := fun j => x ⟨j.val, j.isLt.trans_le h⟩

private def coordinate_split_last (A : Type*) (k : ℕ) :
    (Fin (k+1) → A) ≃ ((Fin k → A) × A) where
  toFun x := (fun i => x i.castSucc, x (Fin.last k))
  invFun x := Fin.snoc x.1 x.2
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv x := by
    apply Prod.ext
    · funext i
      simp
    · simp

private def coordinate_split_with_mask (A Y : Type*) (k : ℕ) :
    (Y × (Fin (k+1) → A)) ≃ ((Y × (Fin k → A)) × A) :=
  ((Equiv.refl Y).prodCongr (coordinate_split_last A k)).trans
    (Equiv.prodAssoc _ _ _).symm

private theorem conditional_vector_increment
    {A Y : Type*} [Fintype A] [Fintype Y] {m k : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hk : k < m)
    (h0 : ∀ z, 0 ≤ p z) :
    let H (j : ℕ) (hj : j ≤ m) :=
      logarithmic_entropy (projected_law p (fun z => (z.2,initial_coordinates hj z.1)))
    let q := projected_law p (fun z =>
      ((z.2, initial_coordinates hk.le z.1), z.1 ⟨k,hk⟩))
    (-conditional_log_score q) = H (k+1) (Nat.succ_le_of_lt hk) - H k hk.le := by
  dsimp only
  let f := fun (z : (Fin m → A) × Y) => (z.2,initial_coordinates (Nat.succ_le_of_lt hk) z.1)
  let e := coordinate_split_with_mask A Y k
  let q := projected_law p (fun z =>
    ((z.2, initial_coordinates hk.le z.1), z.1 ⟨k,hk⟩))
  have hq : ∀ z, 0 ≤ q z := projected_law_nonneg _ _ h0
  have eq : projected_law (projected_law p f) e = q := by
    rw [projected_law_comp]
    rfl
  have hentropy : logarithmic_entropy q = logarithmic_entropy (projected_law p f) :=
    eq ▸ logarithmic_entropy_equiv _ e
  have hfst : (fun a => ∑ b, q (a,b)) =
    projected_law p (fun z => (z.2, initial_coordinates hk.le z.1)) := by
    funext a
    rw [← projected_law_fst]
    unfold q
    rw [projected_law_comp]
    rfl
  change -conditional_log_score q = logarithmic_entropy (projected_law p f) -
    logarithmic_entropy (projected_law p _)
  rw [conditional_log_score_eq q hq, neg_sub, hentropy, hfst]


private theorem telescope_dependent_chain
    {m : ℕ} (H : (j : ℕ) → j ≤ m → ℝ) (cost : Fin m → ℝ)
    (h : ∀ i : Fin m, cost i = H (i.val+1) i.isLt - H i.val i.isLt.le)
    (k : ℕ) (hk : k ≤ m) :
    (∑ j : Fin k, cost ⟨j.val, j.isLt.trans_le hk⟩) = H k hk - H 0 (Nat.zero_le m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin k, cost ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hk)⟩) +
      cost ⟨k,hk⟩ = H (k+1) hk - H 0 (Nat.zero_le m)
    rw [ih (Nat.le_of_succ_le hk), h ⟨k,hk⟩]
    simp only [sub_eq_add_neg]
    calc
      H k (Nat.le_of_succ_le hk) + -H 0 (Nat.zero_le m) +
          (H (k+1) hk + -H k (Nat.le_of_succ_le hk)) =
        H (k+1) hk + -H 0 (Nat.zero_le m) +
          (H k (Nat.le_of_succ_le hk) + -H k (Nat.le_of_succ_le hk)) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_zero]

private theorem vector_conditional_chain
    {A Y : Type*} [Fintype A] [Fintype Y] {m : ℕ}
    (p : (Fin m → A) × Y → ℝ) (h0 : ∀ z, 0 ≤ p z) :
    let H (j : ℕ) (hj : j ≤ m) :=
      logarithmic_entropy (projected_law p (fun z => (z.2,initial_coordinates hj z.1)))
    let cost := fun i : Fin m => -conditional_log_score
      (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i)))
    (∑ i, cost i) = H m le_rfl - H 0 (Nat.zero_le m) := by
  dsimp only
  exact telescope_dependent_chain
    (fun j hj => logarithmic_entropy (projected_law p
      (fun z => (z.2,initial_coordinates hj z.1))))
    (fun i => -conditional_log_score
      (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i))))
    (fun i => conditional_vector_increment p i.isLt h0) m le_rfl


/-- The conditional chain rule telescopes along vector coordinates (Kamae–Weiss, Lemma O). -/
theorem vector_conditional_total
    {A Y : Type*} [Fintype A] [Fintype Y] {m : ℕ}
    (p : (Fin m → A) × Y → ℝ) (h0 : ∀ z, 0 ≤ p z) :
    (∑ i : Fin m, -conditional_log_score
      (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i)))) =
      logarithmic_entropy p - logarithmic_entropy (projected_law p Prod.snd) := by
  have h := vector_conditional_chain p h0
  dsimp only at h
  have hfull : logarithmic_entropy
      (projected_law p (fun z => (z.2, initial_coordinates (le_rfl : m ≤ m) z.1))) =
      logarithmic_entropy p := by
    exact logarithmic_entropy_equiv p (Equiv.prodComm _ _)
  let e : Y ≃ Y × (Fin 0 → A) :=
    { toFun := fun y => (y, fun i => Fin.elim0 i)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (funext fun i => Fin.elim0 i) }
  have hz : projected_law (projected_law p Prod.snd) e =
      projected_law p (fun z => (z.2, initial_coordinates (Nat.zero_le m) z.1)) := by
    rw [projected_law_comp]
    congr 1
    funext z
    exact Prod.ext rfl (funext fun i => Fin.elim0 i)
  have hemp : logarithmic_entropy
      (projected_law p (fun z => (z.2, initial_coordinates (Nat.zero_le m) z.1))) =
      logarithmic_entropy (projected_law p Prod.snd) :=
    hz ▸ logarithmic_entropy_equiv _ e
  exact h.trans (congrArg₂ HSub.hSub hfull hemp)

private theorem conditional_entropy_nonnegative
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (h0 : ∀ v, 0 ≤ p v) :
    0 ≤ logarithmic_entropy p - logarithmic_entropy (fun a => ∑ b, p (a,b)) := by
  have hscore : conditional_log_score p ≤ 0 := by
    unfold conditional_log_score
    apply Finset.sum_nonpos
    intro a _
    apply Finset.sum_nonpos
    intro b _
    let s := ∑ d, p (a,d)
    have hp : 0 ≤ p (a,b) := h0 (a,b)
    have hn : p (a,b) ≤ s :=
      Finset.single_le_sum (fun d _ => h0 (a,d)) (Finset.mem_univ b)
    by_cases hz : p (a,b) = 0
    · simp [hz]
    · have hpos : 0 < p (a,b) := lt_of_le_of_ne hp (Ne.symm hz)
      have sp : 0 < s := hpos.trans_le hn
      exact mul_nonpos_of_nonneg_of_nonpos hp
        (Real.log_nonpos (div_nonneg hp sp.le) ((div_le_one sp).mpr hn))
  rw [conditional_log_score_eq p h0] at hscore
  exact sub_nonneg.mpr (sub_nonpos.mp hscore)


/-- Coordinate information charges sum to vector mutual information (Kamae–Weiss, Lemma O). -/
theorem vector_information_charge_total
    {A Y : Type*} [Fintype A] [Fintype Y] {m : ℕ}
    (p : (Fin m → A) × Y → ℝ) (h0 : ∀ z, 0 ≤ p z)
    (independent_entropy :
      (∑ i : Fin m, logarithmic_entropy (projected_law p (fun z => z.1 i))) =
        logarithmic_entropy (projected_law p Prod.fst)) :
    let charge := fun i : Fin m =>
      logarithmic_entropy (projected_law p (fun z => z.1 i)) +
        conditional_log_score
          (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i)))
    (∑ i, charge i) =
      logarithmic_entropy (projected_law p Prod.fst) +
        logarithmic_entropy (projected_law p Prod.snd) - logarithmic_entropy p ∧
    (∑ i, charge i) ≤ logarithmic_entropy (projected_law p Prod.snd) := by
  dsimp only
  have hc := vector_conditional_total p h0
  rw [Finset.sum_neg_distrib] at hc
  have hs := congrArg Neg.neg hc
  rw [neg_neg, neg_sub] at hs
  rw [Finset.sum_add_distrib, independent_entropy, hs]
  have total : logarithmic_entropy (projected_law p Prod.fst) ≤ logarithmic_entropy p := by
    have q := conditional_entropy_nonnegative p h0
    rw [sub_nonneg] at q
    have e : projected_law p Prod.fst = fun a => ∑ b, p (a,b) :=
      funext (projected_law_fst p)
    rw [e]
    exact q
  constructor
  · exact (add_sub_assoc _ _ _).symm
  · rw [← add_sub_assoc]
    apply (sub_le_iff_le_add).mpr
    rw [add_comm (logarithmic_entropy (projected_law p Prod.snd)) _]
    exact add_le_add_left total _



end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.projected_law_nonneg

#print axioms Agafonov.Algthermo.projected_law_sum

#print axioms Agafonov.Algthermo.projected_law_comp

#print axioms Agafonov.Algthermo.projected_law_drop_middle

#print axioms Agafonov.Algthermo.forget_conditioning_log_score

#print axioms Agafonov.Algthermo.conditional_log_score_eq

#print axioms Agafonov.Algthermo.logarithmic_entropy_eq_sum

#print axioms Agafonov.Algthermo.conditional_entropy_forget

#print axioms Agafonov.Algthermo.logarithmic_entropy_equiv

#print axioms Agafonov.Algthermo.conditional_log_score_reindex

#print axioms Agafonov.Algthermo.vector_conditioning_split

#print axioms Agafonov.Algthermo.projected_law_fst

#print axioms Agafonov.Algthermo.vector_conditional_total

#print axioms Agafonov.Algthermo.vector_information_charge_total
