module
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

/-!
# Lag bands of a signed pairing walk

The physical lag in the adaptive three-head separation (§5.1)
is `|4d+1|` for signed displacement `d`. Every physical band of
width `4w` is covered by at most `4w` signed atoms when `w` is positive.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal

/-- Signed displacements which can produce a lag in the given band. -/
def pairingLagCandidates (z w : ℕ) : Finset ℤ :=
  let I := Finset.Icc (z/4) (z/4+w)
  I.image (fun n : ℕ => (n : ℤ)) ∪ I.image (fun n : ℕ => -(n : ℤ))

/-- A displacement producing a lag in the band belongs to the finite list. -/
theorem pairingLag_mem_candidates {z w : ℕ} {d : ℤ}
    (hlo : z ≤ Int.natAbs (4*d+1)) (hhi : Int.natAbs (4*d+1) < z+4*w) :
    d ∈ pairingLagCandidates z w := by
  let l := Int.natAbs (4*d+1)
  change z ≤ l at hlo
  change l < z+4*w at hhi
  by_cases hd : 0 ≤ d
  · have hde : (l : ℤ) = 4*d+1 := by
      dsimp [l]
      exact Int.ofNat_natAbs_of_nonneg (by omega)
    have he : ((l/4 : ℕ) : ℤ) = d := by omega
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨l/4,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
  · have hde : (l : ℤ) = -(4*d+1) := by
      dsimp [l]
      rw [← Int.natAbs_neg]
      exact Int.ofNat_natAbs_of_nonneg (by omega)
    have he : -(((l+1)/4 : ℕ) : ℤ) = d := by omega
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(l+1)/4,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,he⟩

/-- The number of signed candidates is at most the physical band width. -/
theorem pairingLagCandidates_card (z w : ℕ) (hw : 0 < w) :
    (pairingLagCandidates z w).card ≤ 4*w := by
  let I := Finset.Icc (z/4) (z/4+w)
  have hI : I.card = w+1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ (I.image (fun n : ℕ => (n : ℤ))).card + (I.image (fun n : ℕ => -(n : ℤ))).card :=
      Finset.card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := by omega

/-- A uniform bound on each signed displacement atom gives the
corresponding physical lag-band bound, without regularity assumptions
on the starting displacement. -/
theorem pairingLagBand_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → ℤ) (z w : ℕ) (hw : 0 < w) (q : ℝ≥0∞)
    (hatom : ∀ d : ℤ, μ {ω | D ω = d} ≤ q) :
    μ {ω | z ≤ Int.natAbs (4*D ω+1) ∧ Int.natAbs (4*D ω+1) < z+4*w} ≤ (4*w : ℕ)*q := by
  let I := pairingLagCandidates z w
  have hsub : {ω | z ≤ Int.natAbs (4*D ω+1) ∧ Int.natAbs (4*D ω+1) < z+4*w} ⊆
      ⋃ d ∈ I, {ω | D ω = d} := by
    intro ω hω
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨D ω,pairingLag_mem_candidates hω.1 hω.2,rfl⟩
  calc
    _ ≤ μ (⋃ d ∈ I, {ω | D ω = d}) := measure_mono hsub
    _ ≤ ∑ d ∈ I, μ {ω | D ω = d} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _d ∈ I, q := Finset.sum_le_sum (fun d _ => hatom d)
    _ = (I.card : ℝ≥0∞)*q := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (Nat.cast_le.mpr (pairingLagCandidates_card z w hw)) _

end Agafonov.Algthermo.Heads
