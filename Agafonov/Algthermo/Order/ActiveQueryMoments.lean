module
public import Agafonov.Algthermo.Order.GroupQueries
public import Agafonov.Algthermo.Order.PerturbedGroupLaw
@[expose] public section

/-!
# Cylinder and contrast expectations across independent groups

The two test statistics in item 7, Lemma X involve a specified source word
and a product of letter contrasts in the selected word.
-/

namespace Agafonov.Algthermo.Order

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {A I J K : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq K]

/-- Indices of queries resolved by a single label. -/
def queryFiber (label : J → I) (i : I) : Finset J :=
  Finset.univ.filter (fun j => label j = i)

/-- The slots visited by queries with a particular label. -/
def queriedSlots (label : J → I) (slot : J → K) (i : I) : Finset K :=
  (queryFiber label i).image slot

/-- Pick the specified letter of a visited slot. Unvisited slots use
an arbitrary letter, whose value never enters the cylinder. -/
def queriedWord (label : J → I) (slot : J → K) (w : J → A) (i : I) (k : K) : A :=
  if h : k ∈ queriedSlots label slot i then
    w (Classical.choose (Finset.mem_image.mp h))
  else Classical.arbitrary A

omit [Fintype K] [DecidableEq K] in
private theorem slot_injOn
    {label : J → I} {slot : J → K} (h : Function.Injective (fun j => (label j, slot j)))
    (i : I) : Set.InjOn slot (queryFiber label i) := by
  intro j hj j' hj' he
  exact h (Prod.ext ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hj').2.symm) he)

omit [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype K] in
/-- The queried word reads the letter prescribed by any query in its fiber. -/
theorem queriedWord_apply {label : J → I} {slot : J → K}
    (h : Function.Injective (fun j => (label j, slot j)))
    (w : J → A) (i : I) (j : J) (hj : j ∈ queryFiber label i) :
    queriedWord label slot w i (slot j) = w j := by
  let H : slot j ∈ queriedSlots label slot i := Finset.mem_image_of_mem _ hj
  rw [queriedWord, dite_eq_left H]
  obtain ⟨hj', he⟩ := Classical.choose_spec (Finset.mem_image.mp H)
  rw [slot_injOn h i hj' hj he]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem activeQuery_cylinder_factor {label : J → I} {slot : J → K}
    (h : Function.Injective (fun j => (label j, slot j))) (w : J → A)
    (i : I) (z : K → A) :
    (∏ j ∈ queryFiber label i, if z (slot j) = w j then (1 : ℝ) else 0) =
      ∏ k : K, slotContrast (queriedSlots label slot i)
        (fun a => if a = queriedWord label slot w i k then 1 else 0) k (z k) := by
  simp only [slotContrast, ← Finset.prod_filter]
  have hfilter :
      Finset.univ.filter (fun k => k ∈ queriedSlots label slot i) = queriedSlots label slot i := by
    ext k
    simp
  rw [hfilter, queriedSlots, Finset.prod_image (slot_injOn h i)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [queriedWord_apply h w i j hj]

/-- Cylinder probability over independent groups with a common set of
active slots. A factor differs from one only for labels that contain
all active slots among their queries. -/
theorem activeQuery_cylinder (S : Finset K) (hS : S.Nonempty)
    (d : A → ℝ) (hd : ∑ a, d a = 0) (hb : ∀ a, |d a| ≤ 1)
    (bias : I → ℝ) (hBias : ∀ i, |bias i| ≤ 1)
    (label : J → I) (slot : J → K) (w : J → A)
    (h : Function.Injective (fun j => (label j, slot j))) :
    let p (i : I) := (activeGroupPMF S hS d hd hb (bias i) (hBias i)).toMeasure
    (∫ z, (if ∀ j, z (label j) (slot j) = w j then (1 : ℝ) else 0)
      ∂Measure.infinitePi p) =
      ((Fintype.card A : ℝ)^Fintype.card J)⁻¹ *
        ∏ i ∈ Finset.univ.image label,
          (1 + if S ⊆ queriedSlots label slot i
            then bias i * ∏ k ∈ S, d (queriedWord label slot w i k)
            else 0) := by
  classical
  dsimp only
  let p (i : I) := (activeGroupPMF S hS d hd hb (bias i) (hBias i)).toMeasure
  have partition (z : I → K → A) :
      (if ∀ j, z (label j) (slot j) = w j then (1 : ℝ) else 0) =
        ∏ j, if z (label j) (slot j) = w j then (1 : ℝ) else 0 := by
    by_cases H : ∀ j, z (label j) (slot j) = w j
    · simp [H]
    · obtain ⟨j, hj⟩ := not_forall.mp H
      exact (ite_eq_right (not_forall.mpr ⟨j, hj⟩)).trans
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
  simp_rw [partition]
  rw [integral_label_product p label (fun j a => if a (slot j) = w j then 1 else 0)]
  change (∏ i ∈ Finset.univ.image label,
    ∫ a, ∏ j ∈ queryFiber label i, if a (slot j) = w j then (1 : ℝ) else 0 ∂p i) = _
  simp_rw [activeQuery_cylinder_factor h w]
  dsimp only [p]
  simp_rw [activeGroup_cylinder]
  rw [Finset.prod_mul_distrib]
  congr 1
  have hcard (i : I) : (queriedSlots label slot i).card = (queryFiber label i).card :=
    Finset.card_image_of_injOn (slot_injOn h i)
  simp_rw [hcard, ← inv_pow]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  simpa only [queryFiber, Finset.card_univ] using
    (Finset.card_eq_sum_card_image label (Finset.univ : Finset J)).symm

omit [Fintype A] [Nonempty A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem activeQuery_contrast_factor {label : J → I} {slot : J → K}
    (h : Function.Injective (fun j => (label j, slot j))) (d : A → ℝ)
    (i : I) (z : K → A) :
    (∏ j ∈ queryFiber label i, d (z (slot j))) =
      ∏ k : K, slotContrast (queriedSlots label slot i) d k (z k) := by
  classical
  simp only [slotContrast, ← Finset.prod_filter]
  have hfilter :
      Finset.univ.filter (fun k => k ∈ queriedSlots label slot i) = queriedSlots label slot i := by
    ext k
    simp
  rw [hfilter, queriedSlots, Finset.prod_image (slot_injOn h i)]

omit [DecidableEq A] in
/-- The contrast expectation for a query with one coordinate per active
slot. It is the full-group mean if a single label supplies exactly the
active slots, and is zero otherwise. -/
theorem activeQuery_contrast (S : Finset K) (hS : S.Nonempty)
    (d : A → ℝ) (hd : ∑ a, d a = 0) (hb : ∀ a, |d a| ≤ 1)
    (bias : I → ℝ) (hBias : ∀ i, |bias i| ≤ 1)
    (label : J → I) (slot : J → K)
    (h : Function.Injective (fun j => (label j, slot j)))
    (hcard : Fintype.card J = S.card) :
    let p (i : I) := (activeGroupPMF S hS d hd hb (bias i) (hBias i)).toMeasure
    (∫ z, (∏ j, d (z (label j) (slot j))) ∂Measure.infinitePi p) =
      ((∑ a, (d a)^2) / (Fintype.card A : ℝ))^S.card *
        ∑ i ∈ Finset.univ.image label, if S = queriedSlots label slot i then bias i else 0 := by
  classical
  dsimp only
  let p (i : I) := (activeGroupPMF S hS d hd hb (bias i) (hBias i)).toMeasure
  rw [integral_label_product p label (fun j a => d (a (slot j)))]
  let U := Finset.univ.image label
  let c : ℝ := ((∑ a, (d a)^2) / (Fintype.card A : ℝ))^S.card
  change (∏ i ∈ U, ∫ a, ∏ j ∈ queryFiber label i, d (a (slot j)) ∂p i) =
    c * ∑ i ∈ U, if S = queriedSlots label slot i then bias i else 0
  have H (i : I) (hi : i ∈ U) :
      (∫ a, ∏ j ∈ queryFiber label i, d (a (slot j)) ∂p i) =
        if S = queriedSlots label slot i then bias i * c else 0 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hne : (queriedSlots label slot i).Nonempty :=
      ⟨slot j, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    simp_rw [activeQuery_contrast_factor h d]
    exact activeGroup_contrast S hS d hd hb _ _ _ hne
  rw [Finset.prod_congr rfl H]
  have hU : U.Nonempty := by
    have hJ : Nonempty J := Fintype.card_pos_iff.mp (hcard.symm ▸ Finset.card_pos.mpr hS)
    obtain ⟨j⟩ := hJ
    exact ⟨label j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  by_cases hx : ∃ i ∈ U, S = queriedSlots label slot i
  · obtain ⟨i, hiU, hi⟩ := hx
    have hcard' : (queryFiber label i).card = Fintype.card J := by
      rw [hcard, hi, queriedSlots, Finset.card_image_of_injOn (slot_injOn h i)]
    have hall : queryFiber label i = Finset.univ := Finset.eq_univ_of_card _ hcard'
    have hconst (j : J) : label j = i := by
      apply (Finset.mem_filter.mp (show j ∈ queryFiber label i by rw [hall]; exact Finset.mem_univ _)).2
    have hUeq : U = {i} := by
      apply Finset.Subset.antisymm
      · intro k hk
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
        simpa using hconst j
      · exact Finset.singleton_subset_iff.mpr hiU
    simp [hUeq, hi, mul_comm]
  · have hz (i : I) (hi : i ∈ U) : S ≠ queriedSlots label slot i := fun H' => hx ⟨i, hi, H'⟩
    rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (hz i hi)),
      Finset.sum_congr rfl (fun i hi => ite_eq_right (hz i hi))]
    obtain ⟨i, hi⟩ := hU
    rw [Finset.prod_eq_zero hi (show (0 : ℝ) = 0 from rfl)]
    simp

end

end Agafonov.Algthermo.Order
