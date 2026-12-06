module
public import Agafonov.Algthermo.Heads.SharpnessGroups
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
@[expose] public section

/-!
# Proper parity marginals in square windows

The adaptive input bound of *Selection-based multi-head Kamae–Weiss*
(§3.10.1) uses fewer windows than the number of parity roles.
At late square cutoffs every such window contains at most one
coordinate from any group meeting the leader block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

private theorem sharpnessGroup_of_label {d : ℕ} (hd : 0 < d) (t m : ℕ)
    (hlabel : parityTapeLabel (sharpnessGroupCell d) t = Sum.inl m) :
    sharpnessGroupCell d (m, parityTapeSlot hd (sharpnessGroupCell d) t) = t := by
  by_cases h : t ∈ Set.range (sharpnessGroupCell d)
  · have hm : (Classical.choose h).1 = m := by simpa [parityTapeLabel,h] using hlabel
    rw [parityTapeSlot, dite_eq_left h, ← hm]
    exact Classical.choose_spec h
  · simp [parityTapeLabel, h] at hlabel

/-- At late square cutoffs, the leader and any `k` old tail windows with
`k+1<d` omit at least one role of every group touching the leader block. -/
theorem sharpnessGroup_windows_miss {d k : ℕ} (hd : 0 < d) (hk : k+1 < d) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (p : Fin k → ℕ) (m : ℕ),
      (∃ t ∈ Finset.Ico (n*n) (n*n+(2*n+1)),
        parityTapeLabel (sharpnessGroupCell d) t = Sum.inl m) →
      ∃ i : Fin d, ∀ t ∈ oldReadWindow (n*n) (2*n+1) p ∪
        Finset.Ico (n*n) (n*n+(2*n+1)),
        parityTapeLabel (sharpnessGroupCell d) t = Sum.inl m →
        parityTapeSlot hd (sharpnessGroupCell d) t ≠ i := by
  let A := 2^d * sharpnessGroupPeriod d
  let B := 2^d * 2
  filter_upwards [Filter.eventually_ge_atTop (4*(A+B+1))] with n hn
  intro p m hm
  have hslope (i : Fin d) : sharpnessGroupSlope i ≤ A :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) i.isLt.le)
  have hoffset (i : Fin d) : sharpnessGroupOffset i ≤ B :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) i.isLt.le)
  obtain ⟨t, ht, htlabel⟩ := hm
  let touch := parityTapeSlot hd (sharpnessGroupCell d) t
  have hsite : sharpnessGroupCell d (m,touch) = t := sharpnessGroup_of_label hd t m htlabel
  have hgroup : n*n ≤ A*m+B := by
    calc
      _ ≤ t := (Finset.mem_Ico.mp ht).1
      _ = sharpnessGroupSlope touch * m + sharpnessGroupOffset touch := by
        exact hsite.symm.trans (sharpnessGroupCell_affine m touch)
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (hslope touch)) (hoffset touch)
  have hwide := affineGroup_square_window A B hn hgroup
  have hinj : Function.Injective (@sharpnessGroupSlope d) := by
    intro a b hab
    apply sharpnessGroup_powers_inj d
    exact Nat.mul_right_cancel (by unfold sharpnessGroupPeriod; positivity) hab
  let start : Fin (k+1) → ℕ := Fin.cons (α := fun _ => ℕ) (n*n) p
  obtain ⟨i, hi⟩ := affineGroup_exists_unseen sharpnessGroupSlope sharpnessGroupOffset
    hinj hoffset hwide hk start
  refine ⟨i, ?_⟩
  intro u hu hlabel heq
  have hu' := sharpnessGroup_of_label hd u m hlabel
  rw [heq, sharpnessGroupCell_affine] at hu'
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨j,hleft,hright⟩ := (Finset.mem_filter.mp hu).2
    apply hi j.succ
    simpa only [start, Fin.cons_succ, hu'] using And.intro hleft hright
  · have hup := Finset.mem_Ico.mp hu
    apply hi 0
    simpa only [start, Fin.cons_zero, hu'] using And.intro hup.1 hup.2.le

end Agafonov.Algthermo.Heads
