module
public import Agafonov.Algthermo.Order.AffineQueries
@[expose] public section

/-!
# Periodic group addresses

Item 7, Lemma X puts disjoint random words on a periodic grid.
The translate and slot recover every physical address after the origin.
-/

namespace Agafonov.Algthermo.Order

open scoped BigOperators

noncomputable section

/-- The translate containing a cell. Cells before the origin use label zero. -/
def periodicLabel (P o t : ℕ) : ℕ := (t - o) / P

/-- The slot of a cell relative to the origin. -/
def periodicSlot {P : ℕ} (hP : 0 < P) (o t : ℕ) : Fin P :=
  ⟨(t - o) % P, Nat.mod_lt _ hP⟩

/-- Read a tape from the independent period words. -/
def periodicTape {A : Type*} {P : ℕ} (hP : 0 < P) (o : ℕ)
    (z : ℕ → Fin P → A) (t : ℕ) : A :=
  z (periodicLabel P o t) (periodicSlot hP o t)

/-- A position inside a block has that block as its label. -/
theorem periodicLabel_block {P : ℕ} (hP : 0 < P) (o j : ℕ) (s : Fin P) :
    periodicLabel P o (j * P + o + s.val) = j := by
  rw [periodicLabel, show j * P + o + s.val - o = j * P + s.val by omega,
    Nat.mul_comm j P, Nat.mul_add_div hP, Nat.div_eq_of_lt s.isLt, add_zero]

/-- A position inside a block has the specified relative slot. -/
theorem periodicSlot_block {P : ℕ} (hP : 0 < P) (o j : ℕ) (s : Fin P) :
    periodicSlot hP o (j * P + o + s.val) = s := by
  apply Fin.ext
  change (j * P + o + s.val - o) % P = s.val
  rw [show j * P + o + s.val - o = j * P + s.val by omega,
    Nat.mul_comm j P, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]

/-- The block and slot recover a position after the origin. -/
theorem periodicLabel_slot_reconstruct {P : ℕ} (hP : 0 < P) (o t : ℕ) (ht : o ≤ t) :
    periodicLabel P o t * P + o + (periodicSlot hP o t).val = t := by
  have he := Nat.div_add_mod (t - o) P
  rw [Nat.mul_comm P] at he
  change (t - o) / P * P + o + (t - o) % P = t
  omega

/-- A period label is read by at most a period's worth of cells plus the
finite initial segment. -/
theorem periodicLabel_finite_fibers {P : ℕ} (hP : 0 < P) (o : ℕ) :
    ∃ F : ℕ → Finset ℕ, (∀ t, t ∈ F (periodicLabel P o t)) ∧
      ∀ i, (F i).card ≤ P + o := by
  let F (i : ℕ) :=
    (Finset.univ.image (fun s : Fin P => i * P + o + s.val)) ∪ Finset.range o
  refine ⟨F, ?_, ?_⟩
  · intro t
    by_cases ht : t < o
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr ht)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨periodicSlot hP o t, Finset.mem_univ _, periodicLabel_slot_reconstruct hP o t (by omega)⟩)
  · intro i
    exact (Finset.card_union_le _ _).trans
      (by simpa [Finset.card_range] using
        Nat.add_le_add_right (Finset.card_image_le (s := Finset.univ) (f := fun s : Fin P => i * P + o + s.val)) o)

end

end Agafonov.Algthermo.Order
