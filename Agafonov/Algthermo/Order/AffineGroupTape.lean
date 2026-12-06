module
public import Agafonov.Algthermo.Order.ActiveQueryMoments
public import Agafonov.Algthermo.Order.AffineGroupNormality
@[expose] public section

/-!
# Independent words on disjoint affine groups

Item 7, Theorem P places one perturbed word on each group of a
chosen affine chart. All cells outside those disjoint groups carry
independent uniform letters.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Group cells use the left label, and every other cell has a private label. -/
def affineGroupAddress {r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm) (t : ℕ) :
    (ℕ ⊕ ℕ) × Fin r :=
  if h : ∃ a : ℕ × Fin r, (g a.2).cell a.1 = t then
    (Sum.inl h.choose.1, h.choose.2)
  else (Sum.inr t, ⟨0, hr⟩)

/-- Every address within a group is recovered by its unique label and slot. -/
theorem affineGroupAddress_in_group {r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm)
    (hg : Function.Injective (fun a : ℕ × Fin r => (g a.2).cell a.1)) (n : ℕ) (i : Fin r) :
    affineGroupAddress hr g ((g i).cell n) = (Sum.inl n, i) := by
  unfold affineGroupAddress
  split_ifs with H
  · have h : H.choose = (n, i) := hg H.choose_spec
    rw [h]
  · exact (H ⟨(n, i), rfl⟩).elim

/-- A cell outside all groups is recovered by its private label. -/
theorem affineGroupAddress_outside {r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm) (t : ℕ)
    (ht : ∀ n i, (g i).cell n ≠ t) :
    affineGroupAddress hr g t = (Sum.inr t, ⟨0, hr⟩) := by
  unfold affineGroupAddress
  exact dite_eq_right (fun ⟨a, ha⟩ => ht a.1 a.2 ha)

/-- Different physical cells never share both their label and their slot. -/
theorem affineGroupAddress_injective {r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm) :
    Function.Injective (affineGroupAddress hr g) := by
  let restore (w : (ℕ ⊕ ℕ) × Fin r) := w.1.elim (fun n => (g w.2).cell n) id
  have H (t : ℕ) : restore (affineGroupAddress hr g t) = t := by
    unfold affineGroupAddress
    split_ifs with h
    · exact h.choose_spec
    · rfl
  exact Function.LeftInverse.injective H

/-- The label fibers have uniformly bounded cardinality. -/
theorem affineGroupLabel_finite_fibers {r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm) :
    ∃ F : ℕ ⊕ ℕ → Finset ℕ,
      (∀ t, t ∈ F (affineGroupAddress hr g t).1) ∧ ∀ a, (F a).card ≤ r := by
  let F : ℕ ⊕ ℕ → Finset ℕ := Sum.elim
    (fun n => Finset.univ.image (fun i => (g i).cell n)) (fun t => {t})
  refine ⟨F, ?_, ?_⟩
  · intro t
    unfold affineGroupAddress
    split_ifs with H
    · exact Finset.mem_image.mpr ⟨H.choose.2, Finset.mem_univ _, H.choose_spec⟩
    · exact Finset.mem_singleton_self t
  · intro a
    cases a with
    | inl n => simpa [F] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin r)))
        (f := fun i => (g i).cell n))
    | inr t => simpa [F] using (Nat.succ_le_of_lt hr)

/-- Read each cell from its associated group word. -/
def affineGroupTape {b r : ℕ} (hr : 0 < r) (g : Fin r → AffineForm)
    (z : (ℕ ⊕ ℕ) → Fin r → Fin b) (t : ℕ) : Fin b :=
  z (affineGroupAddress hr g t).1 (affineGroupAddress hr g t).2

/-- Only the affine groups are perturbed. -/
def affineGroupBias (v : ℕ → ℝ) : ℕ ⊕ ℕ → ℝ := Sum.elim v (fun _ => 0)

/-- The uniform product law with a signed perturbation on each affine group. -/
def affineGroupLaw {b r : ℕ} [Nonempty (Fin b)] (hr : 0 < r) (d : Fin b → ℝ)
    (hd : ∑ a, d a = 0) (hD : ∀ a, |d a| ≤ 1)
    (v : ℕ → ℝ) (hV : ∀ n, |v n| ≤ 1) (a : ℕ ⊕ ℕ) : Measure (Fin r → Fin b) :=
  (activeGroupPMF Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ d hd hD (affineGroupBias v a)
    (by cases a with | inl n => exact hV n | inr _ => simp [affineGroupBias])).toMeasure

/-- Each group law is the probability measure of the contrast distribution. -/
instance affineGroupLaw_isProbabilityMeasure {b r : ℕ} [Nonempty (Fin b)]
    (hr : 0 < r) (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hD : ∀ a, |d a| ≤ 1)
    (v : ℕ → ℝ) (hV : ∀ n, |v n| ≤ 1) (a : ℕ ⊕ ℕ) :
    IsProbabilityMeasure (affineGroupLaw hr d hd hD v hV a) := by
  unfold affineGroupLaw
  infer_instance

end

end Agafonov.Algthermo.Order
