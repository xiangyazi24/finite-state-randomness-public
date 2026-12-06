module
public import Agafonov.Algthermo.Order.RankPatchCover
public import Agafonov.Algthermo.Order.ClockWindows
public import Agafonov.Algthermo.SelectedLetterBias
@[expose] public section

/-!
# Effective affine patches and their counting clocks

The patch criterion in item 7, Theorem S reads only the mask and
the zero tests of finitely many bounded-increment clocks.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The clock compares the actual physical rank of a patch cell to its
rank prescribed by the output affine test. -/
def rankPatchClock {r : ℕ} (p : RankPatch r) (D : ℕ)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) (i : Fin r) (n : ℕ) : ℤ :=
  (rangeOneCount e ((p.queries i).cell n) : ℤ) -
    ((f i).slope : ℤ) * rangeOneCount e (D * n + p.residue) - (f i).offset

/-- An effective patch certifies membership and exact ranks. -/
def RankPatch.effective {r : ℕ} (p : RankPatch r) (D : ℕ)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) (n : ℕ) : Prop :=
  rangeIndicator e (D * n + p.residue) = true ∧ ∀ i,
    rangeIndicator e ((p.queries i).cell n) = true ∧ rankPatchClock p D e f i n = 0

/-- An effective patch reconstructs the original affine rank queries. -/
theorem rankPatch_describes_of_effective {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} {p : RankPatch r} {f : Fin r → AffineForm} {n : ℕ}
    (h : p.effective D e f n) :
    p.describes D e f (rangeOneCount e (D * n + p.residue)) := by
  obtain ⟨t, ht⟩ := (rangeIndicator_eq_true_iff _ _).mp h.1
  rw [← ht, rangeIndicator_count_below he]
  refine ⟨n, ht, ?_⟩
  intro i
  obtain ⟨hm, hclock⟩ := h.2 i
  obtain ⟨j, hj⟩ := (rangeIndicator_eq_true_iff _ _).mp hm
  unfold rankPatchClock at hclock
  rw [← ht, ← hj, rangeIndicator_count_below he, rangeIndicator_count_below he] at hclock
  have heq : (f i).cell t = j := by unfold AffineForm.cell; omega
  rw [heq, hj]

/-- A matching physical chart is effective once the rank forms are nonnegative. -/
theorem rankPatch_effective_of_describes {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} {p : RankPatch r} {f : Fin r → AffineForm} {t n : ℕ}
    (hnonneg : ∀ i, 0 ≤ ((f i).slope : ℤ) * t + (f i).offset)
    (hanchor : e t = D * n + p.residue)
    (hquery : ∀ i, e ((f i).cell t) = (p.queries i).cell n) :
    p.effective D e f n := by
  refine ⟨(rangeIndicator_eq_true_iff _ _).mpr ⟨t, hanchor⟩, fun i => ?_⟩
  refine ⟨(rangeIndicator_eq_true_iff _ _).mpr ⟨(f i).cell t, hquery i⟩, ?_⟩
  unfold rankPatchClock
  rw [← hanchor, ← hquery i, rangeIndicator_count_below he, rangeIndicator_count_below he]
  have H : ((f i).cell t : ℤ) = ((f i).slope : ℤ) * t + (f i).offset :=
    Int.toNat_of_nonneg (hnonneg i)
  omega

/-- A chart with duplicate physical forms ceases to describe an
injective affine rank test after its finite initial collisions. -/
theorem eventually_not_describes_of_duplicate {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} {p : RankPatch r} {f : Fin r → AffineForm} (hf : Function.Injective f)
    (hdup : ¬ Function.Injective p.queries) :
    ∀ᶠ t : ℕ in atTop, ¬ p.describes D e f t := by
  filter_upwards [eventually_injective_cells f hf] with t ht h
  obtain ⟨n, _, hn⟩ := h
  apply hdup
  intro i j hij
  apply ht (he.injective _)
  rw [hn i, hn j, hij]

private theorem rankCount_eq_sum (e : ℕ → ℕ) (N : ℕ) :
    rangeOneCount e N = ∑ i ∈ Finset.range N, if rangeIndicator e i then 1 else 0 := by
  unfold rangeOneCount
  rw [← Finset.sum_filter]
  simp

private theorem rankCount_add_increment (e : ℕ → ℕ) (n a : ℕ) :
    (rangeOneCount e (n + a) : ℤ) = rangeOneCount e n +
      ∑ k ∈ Finset.range a, if rangeIndicator e (n + k) then 1 else 0 := by
  simp only [rankCount_eq_sum, Nat.cast_sum]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The mask letters sufficient to determine one increment of a clock. -/
def rankPatchClockTrace {r : ℕ} (p : RankPatch r) (D : ℕ)
    (e : ℕ → ℕ) (i : Fin r) (n : ℕ) :
    (Fin ((p.queries i).slope) → Bool) × (Fin D → Bool) :=
  (fun j => rangeIndicator e ((p.queries i).cell n + j.val),
    fun j => rangeIndicator e (D * n + p.residue + j.val))

/-- The step computed by the two finite mask windows. -/
def rankPatchClockStep {r : ℕ} (p : RankPatch r) (D : ℕ) (f : Fin r → AffineForm)
    (i : Fin r) (w : (Fin ((p.queries i).slope) → Bool) × (Fin D → Bool)) : ℤ :=
  (∑ j, if w.1 j then 1 else 0) - (f i).slope * ∑ j, if w.2 j then 1 else 0

/-- Far from the initial clipping, the clock transition is the count in one mask interval. -/
theorem rankPatchClock_eventually_step {r : ℕ} (p : RankPatch r) (D : ℕ)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) (i : Fin r) :
    ∀ᶠ n : ℕ in atTop, rankPatchClock p D e f i (n + 1) =
      rankPatchClock p D e f i n + rankPatchClockStep p D f i (rankPatchClockTrace p D e i n) := by
  let F := p.queries i
  filter_upwards [eventually_nonnegative_slope_bases
    (fun _ : Unit => F.slope) (fun _ => F.offset) (fun _ => F.positive)] with n hn
  have hcell : F.cell (n + 1) = F.cell n + F.slope := by
    have H : ((F.slope : ℤ) * ((n + 1 : ℕ) : ℤ) + F.offset) =
        (((F.cell n + F.slope : ℕ) : ℤ)) := by
      have h := Int.toNat_of_nonneg (hn ())
      change ((F.cell n : ℕ) : ℤ) = _ at h
      push_cast
      rw [h]
      ring
    change (((F.slope : ℤ) * ((n + 1 : ℕ) : ℤ) + F.offset).toNat) = F.cell n + F.slope
    rw [H, Int.toNat_natCast]
  have ha : D * (n + 1) + p.residue = D * n + p.residue + D := by ring
  have hsum (u a : ℕ) :
      (∑ j : Fin a, if rangeIndicator e (u + j.val) then (1 : ℤ) else 0) =
        ∑ j ∈ Finset.range a, if rangeIndicator e (u + j) then (1 : ℤ) else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if rangeIndicator e (u + j) then (1 : ℤ) else 0) a
  unfold rankPatchClock
  change (rangeOneCount e (F.cell (n + 1)) : ℤ) -
      ((f i).slope : ℤ) * rangeOneCount e (D * (n + 1) + p.residue) - (f i).offset = _
  rw [hcell, ha, rankCount_add_increment, rankCount_add_increment]
  dsimp only [F, rankPatchClockStep, rankPatchClockTrace]
  rw [hsum ((p.queries i).cell n) ((p.queries i).slope), hsum (D * n + p.residue) D]
  ring

end

end Agafonov.Algthermo.Order
