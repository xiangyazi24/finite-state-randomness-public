module
public import Agafonov.Algthermo.Heads.AffineWindows
public import Agafonov.Algthermo.Heads.ParityMarginals
@[expose] public section

/-!
# Disjoint parity groups for head-product sharpness

The construction of *Selection-based multi-head Kamae–Weiss* (§3.10.1)
samples its output on separated affine tracks. One parity role lies on
each track, with a common translation period. Neighbouring offset-one
candidates are outside the parity groups.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical

/-- A common period larger than the residues of the parity coordinates. -/
def sharpnessGroupPeriod (d : ℕ) : ℕ := 2 * 2^d + 2

/-- Coordinate `i` in independent parity group `m`. -/
def sharpnessGroupCell (d : ℕ) (z : ℕ × Fin d) : ℕ :=
  2^z.2.val * (sharpnessGroupPeriod d * z.1 + 2)

/-- The coefficient of the group index in one physical role. -/
def sharpnessGroupSlope {d : ℕ} (i : Fin d) : ℕ :=
  2^i.val * sharpnessGroupPeriod d

/-- The residue at group zero of one physical role. -/
def sharpnessGroupOffset {d : ℕ} (i : Fin d) : ℕ := 2^i.val * 2

/-- Every physical role follows its own affine progression. -/
theorem sharpnessGroupCell_affine {d : ℕ} (m : ℕ) (i : Fin d) :
    sharpnessGroupCell d (m,i) = sharpnessGroupSlope i * m + sharpnessGroupOffset i := by
  simp [sharpnessGroupCell, sharpnessGroupSlope, sharpnessGroupOffset, Nat.mul_add, Nat.mul_assoc]

/-- Distinct role exponents give distinct powers of two. -/
theorem sharpnessGroup_powers_inj (d : ℕ) :
    Function.Injective (fun i : Fin d => (2 : ℕ)^i.val) := by
  have hs : StrictMono (fun i : Fin d => (2 : ℕ)^i.val) := by
    intro i j hij
    exact Nat.pow_lt_pow_right (by decide) hij
  exact hs.injective

/-- Each parity slot is occupied by a different physical cell. -/
theorem sharpnessGroupCell_injective (d : ℕ) : Function.Injective (sharpnessGroupCell d) := by
  have hperiod : 0 < sharpnessGroupPeriod d := by unfold sharpnessGroupPeriod; positivity
  have hpos (i : Fin d) : 0 < (2 : ℕ)^i.val := Nat.two_pow_pos _
  have hoffset (i : Fin d) : sharpnessGroupOffset i < sharpnessGroupPeriod d := by
    have hp : 2^i.val ≤ (2 : ℕ)^d := Nat.pow_le_pow_right (by decide) i.isLt.le
    unfold sharpnessGroupOffset sharpnessGroupPeriod
    omega
  have hi : Function.Injective (@sharpnessGroupOffset d) := by
    intro i j he
    apply sharpnessGroup_powers_inj d
    exact Nat.mul_right_cancel (by decide : 0 < 2) he
  have H := affineGroup_injective (fun i : Fin d => 2^i.val) sharpnessGroupOffset
    hperiod hpos hoffset hi
  have hform (z : ℕ × Fin d) : sharpnessGroupCell d z =
      sharpnessGroupPeriod d * (2^z.2.val * z.1) + sharpnessGroupOffset z.2 := by
    simp only [sharpnessGroupCell, sharpnessGroupOffset, Nat.mul_add]
    ring
  intro z w hzw
  exact H ((hform z).symm.trans (hzw.trans (hform w)))

private theorem sharpnessGroupCell_even (d : ℕ) (z : ℕ × Fin d) :
    2 ∣ sharpnessGroupCell d z := by
  obtain ⟨m,i⟩ := z
  refine ⟨2^i.val * ((2^d + 1)*m+1), ?_⟩
  change 2^i.val * ((2 * 2^d + 2) * m + 2) = _
  ring

/-- Every next-offset data candidate is a filler of the parity tape. -/
theorem sharpnessGroup_succ_not_mem (d : ℕ) (z : ℕ × Fin d) :
    sharpnessGroupCell d z + 1 ∉ Set.range (sharpnessGroupCell d) := by
  rintro ⟨w, hw⟩
  obtain ⟨m, hm⟩ := sharpnessGroupCell_even d z
  obtain ⟨n, hn⟩ := sharpnessGroupCell_even d w
  omega

noncomputable section

/-- The sharpness input is the independent parity-group tape of bias one,
with fair filler labels. -/
def sharpnessLaw {d : ℕ} (hd : 0 < d) : Measure (Sum ℕ ℕ → Fin d → Fin 2) :=
  parityTapeMeasure hd (fun _ => 1) (fun _ => by norm_num)

/-- The independent label law has total mass one. -/
instance {d : ℕ} (hd : 0 < d) : IsProbabilityMeasure (sharpnessLaw hd) := by
  unfold sharpnessLaw
  infer_instance

end

end Agafonov.Algthermo.Heads
