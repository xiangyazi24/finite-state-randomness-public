module
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Algthermo.Order.PrimeSlopeBudget
@[expose] public section

/-!
# Slope budgets for two complete affine groups

In item 7, Theorems 1 and 5, comparing the source slopes of full
groups forces the group-index forms to have a single slope.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo
open scoped BigOperators Classical

/-- An admissible source slope set contains at most one dilation of
all the physical group slopes. -/
def AffineGroupSlopeBudget {r : ℕ} (g : Fin r → AffineForm) (h : ℕ) : Prop :=
  ∀ (T : Finset ℕ), T.card ≤ h → ∀ u v : ℕ, 0 < u → 0 < v →
    (∀ i, u * (g i).slope ∈ T) → (∀ i, v * (g i).slope ∈ T) → u = v

/-- A set with at most r slopes contains at most one dilation
of the r distinct positive physical group slopes. -/
theorem affineGroupSlopeBudget_same {r : ℕ} (hr : 0 < r) {g : Fin r → AffineForm}
    (hg : Function.Injective (fun i => (g i).slope)) : AffineGroupSlopeBudget g r := by
  intro T hT u v hu hv hU hV
  let R := (Finset.univ : Finset (Fin r)).image (fun i => (g i).slope)
  have hR : R.Nonempty := ⟨(g ⟨0, hr⟩).slope, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let m := R.max' hR
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (R.max'_mem hR)
  have hm (j : Fin r) : (g j).slope ≤ m :=
    Finset.le_max' R _ (Finset.mem_image_of_mem (fun i => (g i).slope) (Finset.mem_univ j))
  change (g i).slope = m at hi
  have hpos : 0 < m := hi ▸ (g i).positive
  have hfull {a : ℕ} (ha : 0 < a) (haT : ∀ i, a * (g i).slope ∈ T) :
      (Finset.univ : Finset (Fin r)).image (fun i => a * (g i).slope) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      exact haT j
    · rw [Finset.card_image_of_injective _ (fun _ _ he => hg (Nat.eq_of_mul_eq_mul_left ha he)),
        Finset.card_univ, Fintype.card_fin]
      exact hT
  have hdom {a b : ℕ} (ha : 0 < a) (haT : ∀ i, a * (g i).slope ∈ T)
      (hbT : ∀ i, b * (g i).slope ∈ T) : b ≤ a := by
    have hbmem := hbT i
    rw [← hfull ha haT] at hbmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hbmem
    have H : b * m ≤ a * m := calc
      _ = b * (g i).slope := by rw [hi]
      _ = a * (g j).slope := hj.symm
      _ ≤ _ := Nat.mul_le_mul_left a (hm j)
    exact Nat.le_of_mul_le_mul_right H hpos
  exact le_antisymm (hdom hv hV hU) (hdom hu hU hV)

/-- The mixed-order prime choice allows up to 2r−2 distinct source
slopes even when the physical group has r slopes. -/
theorem affineGroupSlopeBudget_primes {r h D : ℕ} (hD : 0 < D) (hr : 2 ≤ r)
    (hh : h ≤ 2*r-2) (g : Fin r → AffineForm) (q : Fin r → ℕ)
    (hq : Function.Injective q) (hprime : ∀ i, q i = 1 ∨ (q i).Prime)
    (heq : ∀ i, (g i).slope = D * q i) : AffineGroupSlopeBudget g h := by
  intro T hT u v hu hv hU hV
  by_contra H
  let R := Finset.univ.image q
  have hp (a : ℕ) (ha : a ∈ R) : a = 1 ∨ a.Prime := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hprime i
  have hR : R.card = r := by simp [R, Finset.card_image_of_injective _ hq]
  have sub {a : ℕ} (ha : ∀ i, a * (g i).slope ∈ T) :
      R.image (fun i => (a*D)*i) ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simpa only [mul_assoc, ← heq] using ha j
  have hmm : u*D ≠ v*D := fun e => H (Nat.eq_of_mul_eq_mul_right hD e)
  have hc := primeDilates_budget R T hp (Nat.mul_pos hu hD) (Nat.mul_pos hv hD) hmm (sub hU) (sub hV)
  omega

end Agafonov.Algthermo.Order
