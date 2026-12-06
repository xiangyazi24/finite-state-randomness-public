module
public import Agafonov.Algthermo.KernelGroupProcess
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Data.Fintype.Pi
@[expose] public section

/-!
# Uniform group laws with one mixed moment prescribed

The group law in item 7, Lemma X works over any finite alphabet of
size at least two. A balanced letter contrast perturbs the full product
moment on a nonempty set of active slots.
-/

namespace Agafonov.Algthermo.Order

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The difference of the indicators of two distinct letters. -/
def letterContrast {A : Type*} [DecidableEq A] (a b : A) (x : A) : ℝ :=
  (if x = a then 1 else 0) - (if x = b then 1 else 0)

/-- A two-letter contrast has absolute value at most one. -/
theorem abs_letterContrast_le {A : Type*} [DecidableEq A] (a b x : A) :
    |letterContrast a b x| ≤ 1 := by
  unfold letterContrast
  split_ifs <;> norm_num

/-- The positive and negative contributions to the contrast cancel. -/
theorem sum_letterContrast {A : Type*} [Fintype A] [DecidableEq A] (a b : A) :
    ∑ x : A, letterContrast a b x = 0 := by
  simp [letterContrast, Finset.sum_sub_distrib]

/-- The squared contrast has mass two when its letters are distinct. -/
theorem sum_letterContrast_sq {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) (hab : a ≠ b) :
    ∑ x : A, (letterContrast a b x)^2 = 2 := by
  have eq (x : A) : (letterContrast a b x)^2 =
      (if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0) := by
    unfold letterContrast
    split_ifs with ha hb
    · exact (hab (ha.symm.trans hb)).elim
    all_goals norm_num
  norm_num [eq, Finset.sum_add_distrib]

/-- Uniform mass plus a multiple of a product of bounded contrasts. -/
def perturbedGroupMass {A J : Type*} [Fintype A] [Fintype J]
    (d : J → A → ℝ) (a : ℝ) (w : J → A) : ℝ :=
  ((Fintype.card A : ℝ)^Fintype.card J)⁻¹ * (1 + a * ∏ i, d i (w i))

/-- The contrast perturbation of a uniform group word has nonnegative mass. -/
theorem perturbedGroupMass_nonneg {A J : Type*} [Fintype A] [Fintype J]
    {d : J → A → ℝ} (hd : ∀ i x, |d i x| ≤ 1) {a : ℝ} (ha : |a| ≤ 1) (w : J → A) :
    0 ≤ perturbedGroupMass d a w := by
  have hw : |∏ i, d i (w i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hd _ _)
  have hb : |a * ∏ i, d i (w i)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul ha hw (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  unfold perturbedGroupMass
  exact mul_nonneg (by positivity) (by linarith [(abs_le.mp hb).1])

/-- Each term in the expectation of a product test factors into
its one-coordinate sums. -/
theorem perturbedGroupMass_product {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (d : J → A → ℝ) (a : ℝ) (f : J → A → ℝ) :
    (∑ w : J → A, perturbedGroupMass d a w * ∏ i, f i (w i)) =
      ((Fintype.card A : ℝ)^Fintype.card J)⁻¹ *
        ((∏ i, ∑ x, f i x) + a * ∏ i, ∑ x, d i x * f i x) := by
  classical
  rw [Fintype.prod_sum f, Fintype.prod_sum (fun i x => d i x * f i x),
    mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [perturbedGroupMass, Finset.prod_mul_distrib]
  ring

theorem perturbedGroupMass_sum {A J : Type*} [Fintype A] [Nonempty A] [Fintype J] [DecidableEq J]
    {d : J → A → ℝ} (i : J) (hd : ∑ x, d i x = 0) (a : ℝ) :
    ∑ w : J → A, perturbedGroupMass d a w = 1 := by
  have hzero : (∏ j, ∑ x, d j x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hd
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.prod_const, hzero, mul_zero, add_zero,
    inv_mul_cancel₀ (pow_ne_zero _ hcard)] using
    (perturbedGroupMass_product d a (fun _ _ => (1 : ℝ)))

/-- A product perturbation of uniform mass whose total is one. -/
def perturbedGroupPMF {A J : Type*} [Fintype A] [Nonempty A] [Fintype J] [DecidableEq J]
    (d : J → A → ℝ) (i : J) (hd : ∑ x, d i x = 0) (hb : ∀ j x, |d j x| ≤ 1)
    (a : ℝ) (ha : |a| ≤ 1) : PMF (J → A) :=
  PMF.ofFintype (fun w => ENNReal.ofReal (perturbedGroupMass d a w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun w _ => perturbedGroupMass_nonneg hb ha w),
      perturbedGroupMass_sum i hd, ENNReal.ofReal_one])

/-- Evaluate coordinate products under the perturbed probability mass. -/
theorem perturbedGroupPMF_product {A J : Type*} [Fintype A] [Nonempty A] [Fintype J] [DecidableEq J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (d : J → A → ℝ) (i : J) (hd : ∑ x, d i x = 0) (hb : ∀ j x, |d j x| ≤ 1)
    (a : ℝ) (ha : |a| ≤ 1) (f : J → A → ℝ) :
    (∫ w, (∏ j, f j (w j)) ∂(perturbedGroupPMF d i hd hb a ha).toMeasure) =
      ((Fintype.card A : ℝ)^Fintype.card J)⁻¹ *
        ((∏ j, ∑ x, f j x) + a * ∏ j, ∑ x, d j x * f j x) := by
  rw [← perturbedGroupMass_product, PMF.integral_eq_sum]
  simp only [perturbedGroupPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (perturbedGroupMass_nonneg hb ha _), smul_eq_mul]

/-- Apply a contrast on the chosen slots and the constant unit elsewhere. -/
def slotContrast {A J : Type*} [DecidableEq J]
    (S : Finset J) (d : A → ℝ) (i : J) (a : A) : ℝ :=
  if i ∈ S then d a else 1

/-- Perturb only a nonempty set of active slots. -/
def activeGroupPMF {A J : Type*} [Fintype A] [Nonempty A] [Fintype J] [DecidableEq J]
    (S : Finset J) (hS : S.Nonempty) (d : A → ℝ)
    (hd : ∑ x, d x = 0) (hb : ∀ a, |d a| ≤ 1) (t : ℝ) (ht : |t| ≤ 1) :
    PMF (J → A) :=
  perturbedGroupPMF (slotContrast S d) hS.choose
    (by simpa [slotContrast, hS.choose_spec] using hd)
    (fun i a => by by_cases h : i ∈ S <;> simp [slotContrast, h, hb]) t ht

private theorem prod_slot_weight {J : Type*} [Fintype J] [DecidableEq J]
    (Q : Finset J) (f : J → ℝ) (c : ℝ) :
    (∏ j : J, if j ∈ Q then f j else c) =
      (∏ j ∈ Q, f j) * c^(Fintype.card J - Q.card) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j => j ∈ Q)]
  have hQ : (Finset.univ.filter (fun j => j ∈ Q)) = Q := by ext; simp
  rw [hQ]
  have hcomp : (Finset.univ.filter (fun j => j ∉ Q)).card = Fintype.card J - Q.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => j ∈ Q)
    rw [hQ, Finset.card_univ] at h
    omega
  congr 1
  · exact Finset.prod_congr rfl (fun j hj => ite_eq_left hj)
  · rw [← hcomp, ← Finset.prod_const]
    exact Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.mem_filter.mp hj).2)

private theorem normalize_slot_weight {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    (Q : Finset J) :
    ((Fintype.card A : ℝ)^Fintype.card J)⁻¹ *
      (Fintype.card A : ℝ)^(Fintype.card J-Q.card) = ((Fintype.card A : ℝ)^Q.card)⁻¹ := by
  have hc : Q.card ≤ Fintype.card J := Finset.card_le_univ _
  have hb : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (Fintype.card A : ℝ)^Fintype.card J =
      (Fintype.card A : ℝ)^Q.card * (Fintype.card A : ℝ)^(Fintype.card J-Q.card) := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  rw [hpow, mul_inv_rev, mul_assoc, mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]

/-- An indicator cylinder has uniform mass times a correction precisely
when it specifies all active slots. -/
theorem activeGroup_cylinder {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    [DecidableEq A] [DecidableEq J] [MeasurableSpace A] [MeasurableSingletonClass A]
    (S : Finset J) (hS : S.Nonempty) (d : A → ℝ)
    (hd : ∑ x, d x = 0) (hb : ∀ a, |d a| ≤ 1) (t : ℝ) (ht : |t| ≤ 1)
    (Q : Finset J) (v : J → A) :
    (∫ w, (∏ j, slotContrast Q (fun x => if x = v j then 1 else 0) j (w j))
      ∂(activeGroupPMF S hS d hd hb t ht).toMeasure) =
      ((Fintype.card A : ℝ)^Q.card)⁻¹ * (1 + if S ⊆ Q then t * ∏ j ∈ S, d (v j) else 0) := by
  classical
  unfold activeGroupPMF
  rw [perturbedGroupPMF_product]
  let c := (Fintype.card A : ℝ)
  have hu (j : J) : (∑ x, slotContrast Q (fun y => if y = v j then 1 else 0) j x) =
      if j ∈ Q then 1 else c := by
    by_cases h : j ∈ Q <;> simp [slotContrast, c, h]
  have hp (j : J) : (∑ x, slotContrast S d j x *
      slotContrast Q (fun y => if y = v j then 1 else 0) j x) =
      if j ∈ Q then slotContrast S d j (v j) else if j ∈ S then 0 else c := by
    by_cases h : j ∈ Q <;> by_cases h' : j ∈ S <;>
      simp [slotContrast, c, h, h', hd, mul_ite]
  simp_rw [hu, hp]
  rw [prod_slot_weight]
  simp only [Finset.prod_const_one, one_mul]
  by_cases H : S ⊆ Q
  · have hprod : (∏ j : J,
        if j ∈ Q then slotContrast S d j (v j) else if j ∈ S then 0 else c) =
        (∏ j ∈ S, d (v j)) * c^(Fintype.card J - Q.card) := by
      rw [show (fun j : J =>
          if j ∈ Q then slotContrast S d j (v j) else if j ∈ S then 0 else c) =
          (fun j => if j ∈ Q then slotContrast S d j (v j) else c) by
        funext j
        by_cases h : j ∈ Q <;> simp [h, (show j ∉ Q → j ∉ S from fun hj hs => hj (H hs))],
        prod_slot_weight]
      congr 1
      simp only [slotContrast, ← Finset.prod_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨H h, h⟩⟩
    rw [ite_eq_left H, hprod]
    calc
      _ = (((Fintype.card A : ℝ)^Fintype.card J)⁻¹ *
              c^(Fintype.card J - Q.card)) * (1 + t * ∏ j ∈ S, d (v j)) := by ring
      _ = _ := by rw [normalize_slot_weight (A := A) Q]
  · have hprod : (∏ j : J,
        if j ∈ Q then slotContrast S d j (v j) else if j ∈ S then 0 else c) = 0 := by
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp H
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hj'])
    rw [hprod, ite_eq_right H]
    simpa [c] using normalize_slot_weight (A := A) Q

/-- A nonempty product of contrasts has zero mean except on the exact
active set, where its expectation is the bias times the normalized
second moment of the contrast to the number of active slots. -/
theorem activeGroup_contrast {A J : Type*} [Fintype A] [Nonempty A] [Fintype J]
    [DecidableEq J] [MeasurableSpace A] [MeasurableSingletonClass A]
    (S : Finset J) (hS : S.Nonempty) (d : A → ℝ)
    (hd : ∑ x, d x = 0) (hb : ∀ a, |d a| ≤ 1) (t : ℝ) (ht : |t| ≤ 1)
    (Q : Finset J) (hQ : Q.Nonempty) :
    (∫ w, (∏ j, slotContrast Q d j (w j)) ∂(activeGroupPMF S hS d hd hb t ht).toMeasure) =
      if S = Q then t * ((∑ x, (d x)^2) / (Fintype.card A : ℝ))^S.card else 0 := by
  classical
  unfold activeGroupPMF
  rw [perturbedGroupPMF_product]
  let c := (Fintype.card A : ℝ)
  have hu : (∏ j, ∑ x, slotContrast Q d j x) = 0 := by
    obtain ⟨j, hj⟩ := hQ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [slotContrast, hj, hd])
  rw [hu, zero_add]
  by_cases H : S = Q
  · subst Q
    have hp (j : J) :
        (∑ x, slotContrast S d j x * slotContrast S d j x) =
          if j ∈ S then ∑ x, (d x)^2 else c := by
      by_cases h : j ∈ S <;> simp [slotContrast, h, c, pow_two]
    simp_rw [hp]
    rw [ite_true, prod_slot_weight, Finset.prod_const]
    calc
      _ = t * (((Fintype.card A : ℝ)^Fintype.card J)⁻¹ *
          c^(Fintype.card J-S.card)) * (∑ x, (d x)^2)^S.card := by ring
      _ = _ := by
        rw [normalize_slot_weight (A := A) S, div_pow, div_eq_mul_inv]
        ring
  · have hp : (∏ j, ∑ x, slotContrast S d j x * slotContrast Q d j x) = 0 := by
      by_cases h : S ⊆ Q
      · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp
          (fun h' : Q ⊆ S => H (Finset.Subset.antisymm h h'))
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [slotContrast, hj, hj', hd])
      · obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [slotContrast, hj, hj', hd])
    rw [hp, ite_eq_right H, mul_zero, mul_zero]

end

end Agafonov.Algthermo.Order
