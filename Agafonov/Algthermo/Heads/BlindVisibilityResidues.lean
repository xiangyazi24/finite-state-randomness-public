module
public import Agafonov.Algthermo.Heads.BlindBlockExposure
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Combining physical intervals and residues for blind visibility

The copied-law test in the restricted blind separator (§2.4)
partitions source coordinates into physical intervals and splits
each interval into three residues. Each permitted center belongs
to one exposure sum, regardless of the number of rejected slots.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

/-- The ordered index of a source coordinate within its residue. -/
def blindResidueAddress (a r j : ℕ) : ℕ := a+r+3*j

private theorem blindResidueAddress_image (a R r : ℕ) (hr : r < 3) :
    ((Finset.range R).filter (fun j => blindResidueAddress a r j < a+R)).image
        (blindResidueAddress a r) =
      (Finset.Ico a (a+R)).filter (fun c => (c-a)%3 = r) := by
  ext c
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨j,⟨_,hj⟩,rfl⟩
    dsimp [blindResidueAddress] at hj ⊢
    omega
  · rintro ⟨⟨hlo,hhi⟩,hrc⟩
    have he := Nat.mod_add_div (c-a) 3
    rw [hrc] at he
    refine ⟨(c-a)/3,⟨by omega,?_⟩,?_⟩ <;>
      dsimp [blindResidueAddress] <;> omega

/-- Tests indexed by the residue's exposure order give the same
sum as the corresponding physical coordinates in the interval. -/
theorem blindResidue_sum (a R r : ℕ) (hr : r < 3) (f : ℕ → ℝ) :
    ∑ c ∈ (Finset.Ico a (a+R)).filter (fun c => (c-a)%3 = r), f c =
      ∑ j ∈ Finset.range R,
        if blindResidueAddress a r j < a+R then f (blindResidueAddress a r j) else 0 := by
  rw [← blindResidueAddress_image a R r hr,
    Finset.sum_image (fun i _ j _ h => by dsimp [blindResidueAddress] at h; omega),
    Finset.sum_filter]

/-- Bounds for each interval and residue add to a bound for the
entire source range, with three terms charged per interval. -/
theorem blindVisibility_residue_charge (R n : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ a < n, ∀ r < 3,
      |∑ c ∈ (Finset.Ico (a*R) (a*R+R)).filter (fun c => (c-a*R)%3 = r), f c| ≤ B) :
    |∑ c ∈ Finset.range (n*R), f c| ≤ 3*(n : ℝ)*B := by
  let piece (a r : ℕ) :=
    ∑ c ∈ (Finset.Ico (a*R) (a*R+R)).filter (fun c => (c-a*R)%3 = r), f c
  have hsplit (a : ℕ) :
      ∑ r ∈ Finset.range 3, piece a r = ∑ c ∈ Finset.Ico (a*R) (a*R+R), f c := by
    have hmap : ((Finset.Ico (a*R) (a*R+R) : Finset ℕ) : Set ℕ).MapsTo
        (fun c => (c-a*R)%3) (Finset.range 3) :=
      fun c _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    exact Finset.sum_fiberwise_of_maps_to hmap f
  have htotal (s : ℕ) : ∑ a ∈ Finset.range s, ∑ r ∈ Finset.range 3, piece a r =
      ∑ c ∈ Finset.range (s*R), f c := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ,ih,hsplit,Nat.succ_mul,
        Finset.sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]
  rw [← htotal n]
  calc
    _ ≤ ∑ a ∈ Finset.range n, |∑ r ∈ Finset.range 3, piece a r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Finset.range n, 3*B := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ ∑ r ∈ Finset.range 3, |piece a r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range 3, B :=
          Finset.sum_le_sum (fun r hr => h a (Finset.mem_range.mp ha) r (Finset.mem_range.mp hr))
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end
end Agafonov.Algthermo.Heads
