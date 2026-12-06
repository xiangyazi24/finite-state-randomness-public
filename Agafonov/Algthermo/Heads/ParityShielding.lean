module
public import Agafonov.Algthermo.Heads.ParityMarginals
@[expose] public section

/-!
# Finite-window shielding for a parity tape

The adaptive lower-bound side of the head-product sharpness theorem
(Selection-based multi-head Kamae–Weiss, §3.10.1) only needs the parity
constraints meeting the new leader window to have a missing role.
Complete constraints wholly in the old view are allowed.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem parityAddress_injective {d : ℕ} (hd : 0 < d) (embed : ℕ × Fin d → ℕ) :
    Function.Injective (fun n => (parityTapeLabel embed n, parityTapeSlot hd embed n)) := by
  intro n m h
  have hlabel := congrArg Prod.fst h
  have hslot := congrArg Prod.snd h
  by_cases hn : n ∈ Set.range embed <;> by_cases hm : m ∈ Set.range embed
  · have hef : (Classical.choose hn).1 = (Classical.choose hm).1 := by
      simpa only [parityTapeLabel, dite_eq_left hn, dite_eq_left hm, Sum.inl.injEq] using hlabel
    have hes : (Classical.choose hn).2 = (Classical.choose hm).2 := by
      simpa only [parityTapeSlot, dite_eq_left hn, dite_eq_left hm] using hslot
    exact (Classical.choose_spec hn).symm.trans
      ((congrArg embed (Prod.ext hef hes)).trans (Classical.choose_spec hm))
  · simp [parityTapeLabel, hn, hm] at hlabel
  · simp [parityTapeLabel, hn, hm] at hlabel
  · simpa [parityTapeLabel, hn, hm] using hlabel

private def labelRoles {d : ℕ} (hd : 0 < d) (embed : ℕ × Fin d → ℕ)
    (Q : Finset ℕ) (j : Sum ℕ ℕ) : Finset (Fin d) :=
  (Q.filter (fun n => parityTapeLabel embed n = j)).image (parityTapeSlot hd embed)

private theorem labelRoles_card {d : ℕ} (hd : 0 < d) (embed : ℕ × Fin d → ℕ)
    (Q : Finset ℕ) (j : Sum ℕ ℕ) :
    (labelRoles hd embed Q j).card = (Q.filter (fun t => parityTapeLabel embed t = j)).card := by
  apply Finset.card_image_of_injOn
  intro t ht t' ht' hslot
  have htj := (Finset.mem_filter.mp ht).2
  have ht'j := (Finset.mem_filter.mp ht').2
  exact parityAddress_injective hd embed (Prod.ext (htj.trans ht'j.symm) hslot)

private theorem label_cylinder_fair {d : ℕ} (hd : 0 < d) (embed : ℕ × Fin d → ℕ)
    (Q : Finset ℕ) (word : ℕ → Fin 2) (j : Sum ℕ ℕ)
    (a : ℝ) (ha : |a| ≤ 1) (hproper : a = 0 ∨ ∃ i, i ∉ labelRoles hd embed Q j) :
    (biasedParityGroupPMF hd a ha).toMeasure
      (queriedLabelEvent (parityTapeLabel embed)
        (fun t (w : Fin d → Fin 2) => w (parityTapeSlot hd embed t)) Q word j) =
      ((2 : ℝ≥0∞)⁻¹)^(Q.filter (fun t => parityTapeLabel embed t = j)).card := by
  let L := labelRoles hd embed Q j
  have hget (i : Fin d) (hi : i ∈ L) :
      ∃ t : ℕ, t ∈ Q ∧ parityTapeLabel embed t = j ∧ parityTapeSlot hd embed t = i := by
    obtain ⟨t,ht,heq⟩ := Finset.mem_image.mp hi
    exact ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2,heq⟩
  let v (i : Fin d) := if hi : i ∈ L then word (Classical.choose (hget i hi)) else 0
  have hv (t : ℕ) (ht : t ∈ Q) (hj : parityTapeLabel embed t = j) :
      v (parityTapeSlot hd embed t) = word t := by
    have hi : parityTapeSlot hd embed t ∈ L :=
      Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,hj⟩, rfl⟩
    change (if hi : parityTapeSlot hd embed t ∈ L then _ else 0) = word t
    rw [dite_eq_left hi]
    obtain ⟨hu, hl, hs⟩ := Classical.choose_spec (hget (parityTapeSlot hd embed t) hi)
    rw [parityAddress_injective hd embed (Prod.ext (hl.trans hj.symm) hs)]
  have hset : queriedLabelEvent (parityTapeLabel embed)
      (fun t (w : Fin d → Fin 2) => w (parityTapeSlot hd embed t)) Q word j =
      {w | ∀ i ∈ L, w i = v i} := by
    ext w
    constructor
    · intro hw i hi
      obtain ⟨t,ht,hj,hs⟩ := hget i hi
      rw [← hs, hv t ht hj]
      exact hw t ht hj
    · intro hw t ht hj
      have hi : parityTapeSlot hd embed t ∈ L :=
        Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,hj⟩, rfl⟩
      exact (hw _ hi).trans (hv t ht hj)
  rw [hset, parityGroup_cylinder_uniform hd a ha L v hproper, labelRoles_card hd embed]

private theorem parity_cylinder_mass_on {d : ℕ} (hd : 0 < d) (a : ℕ → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (embed : ℕ × Fin d → ℕ)
    (Q : Finset ℕ) (word : ℕ → Fin 2) (D : Finset (Sum ℕ ℕ))
    (hQ : Q.image (parityTapeLabel embed) ⊆ D) :
    parityTapeMeasure hd a ha {labels | ∀ t ∈ Q,
      parityGroupTape hd embed labels t = word t} =
      ∏ j ∈ D, (parityLabelPMF hd a ha j).toMeasure
        (queriedLabelEvent (parityTapeLabel embed)
          (fun t (w : Fin d → Fin 2) => w (parityTapeSlot hd embed t)) Q word j) := by
  unfold parityTapeMeasure parityGroupTape
  rw [groupedTape_cylinder_mass]
  apply Finset.prod_subset hQ
  intro j _ hj
  have he : queriedLabelEvent (parityTapeLabel embed)
      (fun t (w : Fin d → Fin 2) => w (parityTapeSlot hd embed t)) Q word j = Set.univ := by
    ext w
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _ t ht hlabel
      exact (hj (Finset.mem_image.mpr ⟨t, ht, hlabel⟩)).elim
  rw [he, measure_univ]

/-- In a union of old and new read coordinates, the joint event fixes a
fair new word independently of the old word when every parity constraint
meeting the new coordinates has an unobserved role. -/
theorem parityTape_window_mass {d : ℕ} (hd : 0 < d) (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (embed : ℕ × Fin d → ℕ)
    (old leader : Finset ℕ) (hdisj : Disjoint old leader) (word : ℕ → Fin 2)
    (hmiss : ∀ m, (∃ t ∈ leader, parityTapeLabel embed t = Sum.inl m) →
      ∃ i : Fin d, ∀ t ∈ old ∪ leader, parityTapeLabel embed t = Sum.inl m →
        parityTapeSlot hd embed t ≠ i) :
    parityTapeMeasure hd a ha {labels | ∀ t ∈ old ∪ leader,
      parityGroupTape hd embed labels t = word t} =
      parityTapeMeasure hd a ha {labels | ∀ t ∈ old,
        parityGroupTape hd embed labels t = word t} * ((2 : ℝ≥0∞)⁻¹)^leader.card := by
  let label := parityTapeLabel embed
  let D := (old ∪ leader).image label
  let B (j : Sum ℕ ℕ) := leader.filter (fun t => label t = j)
  have hold : old.image label ⊆ D := Finset.image_subset_image Finset.subset_union_left
  rw [parity_cylinder_mass_on hd a ha embed (old ∪ leader) word D (by rfl),
    parity_cylinder_mass_on hd a ha embed old word D hold]
  have hsum : leader.card = ∑ j ∈ D, (B j).card :=
    Finset.card_eq_sum_card_fiberwise (fun t ht => Finset.mem_image.mpr
      ⟨t, Finset.mem_union.mpr (Or.inr ht), rfl⟩)
  have hprod (S : Finset (Sum ℕ ℕ)) : ((2 : ℝ≥0∞)⁻¹) ^ (∑ j ∈ S, (B j).card) =
      ∏ j ∈ S, ((2 : ℝ≥0∞)⁻¹) ^ (B j).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, ih]
  rw [hsum, hprod D, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : (B j).Nonempty
  · have hcard : ((old ∪ leader).filter (fun t => label t = j)).card =
        (old.filter (fun t => label t = j)).card + (B j).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hm (Q : Finset ℕ) (hQ : Q ⊆ old ∪ leader) :
        (parityLabelPMF hd a ha j).toMeasure
          (queriedLabelEvent label (fun t (w : Fin d → Fin 2) => w (parityTapeSlot hd embed t))
            Q word j) = ((2 : ℝ≥0∞)⁻¹)^(Q.filter (fun t => label t = j)).card := by
      cases j with
      | inr t =>
        exact label_cylinder_fair hd embed Q word (Sum.inr t) 0 (by simp) (Or.inl rfl)
      | inl m =>
        obtain ⟨t,ht⟩ := hj
        have ht' := Finset.mem_filter.mp ht
        obtain ⟨i,hi⟩ := hmiss m ⟨t,ht'.1,ht'.2⟩
        apply label_cylinder_fair hd embed Q word (Sum.inl m) (a m) (ha m)
        refine Or.inr ⟨i, ?_⟩
        intro himem
        obtain ⟨u,hu,hs⟩ := Finset.mem_image.mp himem
        have hu' := Finset.mem_filter.mp hu
        exact hi u (hQ hu'.1) hu'.2 hs
    rw [hm (old ∪ leader) (by rfl), hm old Finset.subset_union_left, hcard, pow_add]
  · have hnil : B j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
    rw [hnil, Finset.card_empty, pow_zero, mul_one]
    congr 1
    ext w
    constructor
    · intro hw t ht htj
      exact hw t (Finset.mem_union.mpr (Or.inl ht)) htj
    · intro hw t ht htj
      rcases Finset.mem_union.mp ht with ho | hl
      · exact hw t ho htj
      · exact (hj ⟨t,Finset.mem_filter.mpr ⟨hl,htj⟩⟩).elim

end
end Agafonov.Algthermo.Heads
