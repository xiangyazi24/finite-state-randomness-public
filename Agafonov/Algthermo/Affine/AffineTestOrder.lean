module
public import Agafonov.Algthermo.Affine.PastCoordinates
public import Mathlib.Data.Nat.ModEq
@[expose] public section

/-!
# Top coordinates of affine tests

The lexicographically largest affine form is eventually the
largest coordinate. Its residue class can be used in place of
the testing parameter (note 35, §§3.2 and 3.4.1).
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter
noncomputable section

/-- Every nonempty finite family has a unique form above every other
form in slope-offset order. -/
theorem exists_top_affineForm (S : Finset AffineForm) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, b ≠ a →
      b.slope < a.slope ∨ b.slope = a.slope ∧ b.offset < a.offset := by
  classical
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image S AffineForm.slope hS
  let T := S.filter fun a => a.slope = f.slope
  have hT : T.Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
  obtain ⟨a, ha, hlast⟩ := Finset.exists_max_image T AffineForm.offset hT
  obtain ⟨haS, haslope⟩ := Finset.mem_filter.mp ha
  refine ⟨a, haS, ?_⟩
  intro b hb hne
  rcases lt_or_eq_of_le ((hmax b hb).trans_eq haslope.symm) with hs | hs
  · exact Or.inl hs
  · have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hb, hs.trans haslope⟩
    have ho := hlast b hbT
    refine Or.inr ⟨hs, lt_of_le_of_ne ho ?_⟩
    intro he
    exact hne (affineForm_pair_injective (Prod.ext hs he))

/-- Two unclipped addresses differ by the slope times the increment of
the testing parameter. -/
theorem affineCell_add_of_unclipped (a : AffineForm) (K j : ℕ)
    (hK : (a.cell K : ℤ) = integerAddress a K)
    (hj : (a.cell (K+j) : ℤ) = integerAddress a (K+j)) :
    a.cell (K+j) = a.cell K + a.slope * j := by
  apply Int.ofNat_inj.mp
  rw [hj, Nat.cast_add, Nat.cast_mul, hK]
  unfold integerAddress
  push_cast
  ring

/-- At or above the first unclipped address, its residue class is
exactly the range of the affine form along the corresponding tail. -/
theorem exists_affineCell_of_modeq {a : AffineForm} {K t : ℕ}
    (hK : ∀ n ≥ K, (a.cell n : ℤ) = integerAddress a n)
    (ht : a.cell K ≤ t) (hr : a.cell K ≡ t [MOD a.slope]) :
    ∃ n ≥ K, a.cell n = t := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' ht).mp hr
  refine ⟨K+j, Nat.le_add_right _ _, ?_⟩
  have hk : K ≤ K + j := by omega
  rw [affineCell_add_of_unclipped a K j (hK _ le_rfl) (hK _ hk)]
  omega

/-- An unclipped tail is strictly increasing. -/
theorem affineCell_strictMonoOn (a : AffineForm) {K : ℕ}
    (hK : ∀ n ≥ K, (a.cell n : ℤ) = integerAddress a n) :
    StrictMonoOn a.cell (Set.Ici K) := by
  intro s hs t ht hst
  have hprod : (a.slope : ℤ) * (s : ℤ) < (a.slope : ℤ) * (t : ℤ) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hst) (by exact_mod_cast a.positive)
  have hc : (a.cell s : ℤ) < a.cell t := by
    rw [hK _ hs, hK _ ht]
    unfold integerAddress
    omega
  exact_mod_cast hc

end

end Agafonov.Algthermo.Affine
