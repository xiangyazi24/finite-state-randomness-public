module
public import Agafonov.Algthermo.Order.RankPatchClock
public import Agafonov.Algthermo.Order.MaskFiniteTraces
public import Mathlib.Data.Bool.Basic
@[expose] public section

/-!
# Deterministic weights for affine rank patches

In item 7, Theorem S, all tests of an effective patch are finite-window
mask observations and zero tests of a counting clock. A first effective
patch is selected separately in each residue class.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem anchor_form_cell {D s t : ℕ} (hD : 0 < D) :
    (⟨D, hD, s⟩ : AffineForm).cell t = D * t + s := by
  simp only [AffineForm.cell, ← Nat.cast_mul, ← Int.natCast_add, Int.toNat_natCast]

/-- The effective-patch indicator has vanishing block entropy under a
completely deterministic selector mask. -/
theorem rankPatch_effective_vanishing {e : ℕ → ℕ} (hcd : ConditionFour e)
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r) (f : Fin r → AffineForm) :
    VanishingBlockEntropy (fun t => decide (p.effective D e f t)) := by
  let z := rangeIndicator e
  let a : AffineForm := ⟨D, hD, p.residue⟩
  have hanchor : VanishingBlockEntropy (fun t => z (D * t + p.residue)) := by
    simpa only [a, add_zero, anchor_form_cell] using cd_affine_read z hcd a 0
  have htrace (i : Fin r) : VanishingBlockEntropy (rankPatchClockTrace p D e i) := by
    have hfirst : VanishingBlockEntropy (fun t (j : Fin ((p.queries i).slope)) =>
        z ((p.queries i).cell t + j.val)) :=
      VanishingBlockEntropy.fin_vector (A := fun _ => Bool)
        (fun (j : Fin ((p.queries i).slope)) t => z ((p.queries i).cell t + j.val))
        (fun j => cd_affine_read z hcd (p.queries i) j.val)
    have hsecond : VanishingBlockEntropy (fun t (j : Fin D) => z (D * t + p.residue + j.val)) :=
      VanishingBlockEntropy.fin_vector (A := fun _ => Bool)
        (fun (j : Fin D) t => z (D * t + p.residue + j.val))
        (fun j => by simpa only [a, anchor_form_cell] using cd_affine_read z hcd a j.val)
    exact hfirst.pair hsecond
  have hsupport (i : Fin r) :
      VanishingBlockEntropy (fun t =>
        (z ((p.queries i).cell t), decide (rankPatchClock p D e f i t = 0))) := by
    have h₁ : VanishingBlockEntropy (fun t => z ((p.queries i).cell t)) := by
      simpa only [add_zero] using cd_affine_read z hcd (p.queries i) 0
    have hclock : VanishingBlockEntropy (fun t => (rankPatchClockTrace p D e i t,
        decide (rankPatchClock p D e f i t = 0))) :=
      (htrace i).clock_zero_eventually (step := rankPatchClockStep p D f i)
        (clock := rankPatchClock p D e f i) (rankPatchClock_eventually_step p D e f i)
    have h₂ : VanishingBlockEntropy (fun t => decide (rankPatchClock p D e f i t = 0)) :=
      hclock.map Prod.snd
    exact h₁.pair h₂
  let y (t : ℕ) : Bool × (Fin r → Bool × Bool) := (z (D * t + p.residue),
    fun i => (z ((p.queries i).cell t), decide (rankPatchClock p D e f i t = 0)))
  have hvector := VanishingBlockEntropy.fin_vector (A := fun _ => Bool × Bool)
    (fun (i : Fin r) t => (z ((p.queries i).cell t), decide (rankPatchClock p D e f i t = 0))) hsupport
  have hy : VanishingBlockEntropy y := hanchor.pair hvector
  let read (w : Bool × (Fin r → Bool × Bool)) : Bool :=
    decide (w.1 = true ∧ ∀ i, (w.2 i).1 = true ∧ (w.2 i).2 = true)
  have he : (fun t => decide (p.effective D e f t)) = read ∘ y := by
    funext t
    change decide (p.effective D e f t) = decide ((y t).1 = true ∧
      ∀ i, ((y t).2 i).1 = true ∧ ((y t).2 i).2 = true)
    refine @Bool.decide_congr _ _ _ _ ?_
    simp [y, z, RankPatch.effective]
  rw [he]
  exact hy.map read

/-- A patch is chosen at a parameter if effective and preceding all
effective charts in that residue in the fixed finite ordering. -/
def firstEffectivePatch {r D k : ℕ} (p : Fin k → RankPatch r)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) (i : Fin k) (n : ℕ) : Prop :=
  (p i).effective D e f n ∧
    ∀ j < i, (p j).residue = (p i).residue → ¬ (p j).effective D e f n

/-- At a given residue and parameter, the first effective patch is unique. -/
theorem firstEffectivePatch_unique {r D k : ℕ} (p : Fin k → RankPatch r)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) {i j : Fin k} {n : ℕ}
    (hi : firstEffectivePatch (D := D) p e f i n)
    (hj : firstEffectivePatch (D := D) p e f j n)
    (hr : (p i).residue = (p j).residue) : i = j := by
  rcases lt_trichotomy i j with H | H | H
  · exact (hj.2 i H hr hi.1).elim
  · exact H
  · exact (hi.2 j H hr.symm hj.1).elim

/-- Every effective patch has a first effective patch at the same residue. -/
theorem exists_firstEffectivePatch_of_effective {r D k : ℕ} (p : Fin k → RankPatch r)
    (e : ℕ → ℕ) (f : Fin r → AffineForm) {i : Fin k} {n : ℕ}
    (h : (p i).effective D e f n) :
    ∃ j, (p j).residue = (p i).residue ∧ firstEffectivePatch (D := D) p e f j n := by
  let V := Finset.univ.filter
    (fun j : Fin k => (p j).residue = (p i).residue ∧ (p j).effective D e f n)
  have hi : i ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h⟩
  let j := V.min' ⟨i, hi⟩
  have hj : j ∈ V := V.min'_mem _
  obtain ⟨hr, hj'⟩ := (Finset.mem_filter.mp hj).2
  refine ⟨j, hr, hj', ?_⟩
  intro a ha hra hactive
  exact (not_le_of_gt ha) (V.min'_le _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hra.trans hr, hactive⟩))

/-- The first effective patch indicator is a deterministic finite
observation of the vector of all individual effectivity tests. -/
theorem firstEffectivePatch_vanishing {e : ℕ → ℕ} (hcd : ConditionFour e)
    {r D k : ℕ} (hD : 0 < D) (p : Fin k → RankPatch r) (f : Fin r → AffineForm) (i : Fin k) :
    VanishingBlockEntropy (fun n => decide (firstEffectivePatch (D := D) p e f i n)) := by
  let y (t : ℕ) (j : Fin k) : Bool := decide ((p j).effective D e f t)
  have hy : VanishingBlockEntropy y := VanishingBlockEntropy.fin_vector (A := fun _ => Bool)
    (fun (j : Fin k) t => y t j)
    (fun j => rankPatch_effective_vanishing hcd hD (p j) f)
  let g (w : Fin k → Bool) : Bool := decide (w i = true ∧
    ∀ j < i, (p j).residue = (p i).residue → w j = false)
  have he : (fun n => decide (firstEffectivePatch (D := D) p e f i n)) = g ∘ y := by
    funext n
    change decide (firstEffectivePatch (D := D) p e f i n) =
      decide (y n i = true ∧ ∀ j < i, (p j).residue = (p i).residue → y n j = false)
    refine @Bool.decide_congr _ _ _ _ ?_
    simp [y, firstEffectivePatch]
  rw [he]
  exact hy.map g

end

end Agafonov.Algthermo.Order
