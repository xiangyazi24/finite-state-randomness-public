module
public import Agafonov.Algthermo.Affine.PastCoordinates
@[expose] public section

/-!
# Affine rank equations and monotone affine queries

The rank matching of KN Theorem 3.2 and the rank patches of KR §3.2 use
affine equations in the physical positions of the selected ranks.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter

/-- The equation determining an affine line in the pair of physical ranks. -/
def rankLine (e : ℕ → ℕ) (q : ℕ) (v : ℕ × ℕ × ℤ) (m : ℕ) : Prop :=
  (v.1 : ℤ) * (e (q * m) : ℤ) - (v.2.1 : ℤ) * (e m : ℤ) = v.2.2

/-- An affine address is strictly increasing after a finite initial segment. -/
theorem exists_strictMonoOn_affineCell (a : AffineForm) :
    ∃ K : ℕ, StrictMonoOn a.cell (Set.Ici K) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_cell_cast a)
  refine ⟨K, fun m hm n hn hmn => ?_⟩
  have h : (a.cell m : ℤ) < (a.cell n : ℤ) := by
    rw [hK m hm, hK n hn, integerAddress, integerAddress]
    have hpos : (0 : ℤ) < a.slope := by exact_mod_cast a.positive
    have hmn' : (m : ℤ) < n := by exact_mod_cast hmn
    simpa only [add_comm a.offset] using
      add_lt_add_right (mul_lt_mul_of_pos_left hmn' hpos) a.offset
  exact_mod_cast h

/-- Distinct affine forms eventually read different physical addresses. -/
theorem eventually_affineCell_ne {a b : AffineForm} (hab : a ≠ b) :
    ∀ᶠ n in atTop, a.cell n ≠ b.cell n := by
  have hne : a.slope ≠ b.slope ∨ a.offset ≠ b.offset := by
    by_contra! he
    exact hab (affineForm_pair_injective (Prod.ext he.1 he.2))
  have h : (a.slope < b.slope ∨ a.slope = b.slope ∧ a.offset < b.offset) ∨
      (b.slope < a.slope ∨ b.slope = a.slope ∧ b.offset < a.offset) := by
    omega
  rcases h with h | h
  · filter_upwards [eventually_integerAddress_lt h, eventually_cell_cast a,
      eventually_cell_cast b] with n hn ha hb
    intro he
    exact hn.ne (ha.symm.trans ((congrArg (fun z : ℕ => (z : ℤ)) he).trans hb))
  · filter_upwards [eventually_integerAddress_lt h, eventually_cell_cast a,
      eventually_cell_cast b] with n hn ha hb
    intro he
    exact hn.ne (hb.symm.trans ((congrArg (fun z : ℕ => (z : ℤ)) he.symm).trans ha))

end Agafonov.Algthermo.Affine
