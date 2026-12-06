module
public import Agafonov.MatrixNormality.ClassifierMachine.SourceSpace
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# A folded representation of two-way work tapes

Each physical cell represents the corresponding nonnegative and negative
source addresses. The physical origin denotes only source address zero.
The marker of each virtual head selects one signed track.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)

/-- A physical row stores two source symbols per tape and a head marker
whose Boolean distinguishes the negative track from the nonnegative one. -/
@[ext]
structure FoldedRow (k : ℕ) where
  origin : Bool
  positive : Fin k → Option Bool
  negative : Fin k → Option Bool
  marker : Fin k → Option Bool

noncomputable instance (k : ℕ) : Fintype (FoldedRow k) := derive_fintype% (FoldedRow k)

/-- The uniform blank outside the physical origin. -/
def FoldedRow.blank (k : ℕ) : FoldedRow k :=
  ⟨false, fun _ => none, fun _ => none, fun _ => none⟩

/-- The row at the initial position of every source head. -/
def FoldedRow.initial (k : ℕ) : FoldedRow k :=
  ⟨true, fun _ => none, fun _ => none, fun _ => some false⟩

/-- The two track fields decode the symbol at a signed address.
At zero the nonnegative track is used. -/
def foldedTape {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (n : ℕ) : FoldedRow k :=
  ⟨decide (n = 0),
    fun i => c.workTapes i (n : ℤ),
    fun i => if n = 0 then none else c.workTapes i (-(n : ℤ)),
    fun i => if (c.workTapePos i).natAbs = n then
        some (decide (c.workTapePos i < 0)) else none⟩

/-- A folded row can reveal the source symbol at its marked head. -/
def FoldedRow.symbol {k : ℕ} (r : FoldedRow k) (i : Fin k) (neg : Bool) :
    Option Bool := if neg then r.negative i else r.positive i

/-- The head marker is present at precisely the absolute head position. -/
theorem foldedTape_marker {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) (n : ℕ) :
    (foldedTape c n).marker i =
      some (decide (c.workTapePos i < 0)) ↔ (c.workTapePos i).natAbs = n := by
  by_cases h : (c.workTapePos i).natAbs = n <;> simp [foldedTape, h]

/-- Reading the marked track reads the source head symbol. -/
theorem foldedTape_read {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) :
    (foldedTape c (c.workTapePos i).natAbs).symbol i
      (decide (c.workTapePos i < 0)) = c.workTapeSymbols i := by
  unfold FoldedRow.symbol foldedTape Cfg.workTapeSymbols
  by_cases h : c.workTapePos i < 0
  · have hne : (c.workTapePos i).natAbs ≠ 0 := by omega
    have he : -((c.workTapePos i).natAbs : ℤ) = c.workTapePos i := by omega
    simp [h, hne, he]
  · have he : ((c.workTapePos i).natAbs : ℤ) = c.workTapePos i := by omega
    simp [h, he]

/-- Physical rows outside the source storage window are blank. -/
theorem foldedTape_blank {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (s n : ℕ)
    (h : c.storage.FitsIn (fun _ => s)) (hn : s < n) :
    foldedTape c n = FoldedRow.blank k := by
  have h0 : n ≠ 0 := by omega
  have hp (i : Fin k) : c.workTapes i (n : ℤ) = none := by
    by_cases hh : c.workTapes i (n : ℤ) = none
    · exact hh
    · have hb := h.cell_le i (n : ℤ) hh
      change (n : ℤ).natAbs ≤ s at hb
      omega
  have hm (i : Fin k) : c.workTapes i (-(n : ℤ)) = none := by
    by_cases hh : c.workTapes i (-(n : ℤ)) = none
    · exact hh
    · have hb := h.cell_le i (-(n : ℤ)) hh
      change (-(n : ℤ)).natAbs ≤ s at hb
      omega
  have ht (i : Fin k) : (c.workTapePos i).natAbs ≠ n := by
    have hb := h.pos_le i
    change (c.workTapePos i).natAbs ≤ s at hb
    omega
  unfold foldedTape FoldedRow.blank
  simp [h0, hp, hm, ht]

/-- The physical motion of a signed virtual head, with the destination
side prior to normalization at the origin. -/
def foldedMotion (origin neg : Bool) (m : SignType) : Move × Bool :=
  match m with
  | .zero => (.stay, neg)
  | .neg => if origin then (.right, true) else if neg then (.right, true) else (.left, false)
  | .pos => if neg then (.left, true) else (.right, false)

/-- The folded physical index moves exactly as the absolute source
address, even when the source moves left from zero. -/
theorem foldedMotion_apply (z : ℤ) (m : SignType) :
    ((foldedMotion (decide (z.natAbs = 0)) (decide (z < 0)) m).1.apply z.natAbs)
      = (z + (m.cast : ℤ)).natAbs := by
  cases m with
  | zero =>
    change z.natAbs = (z + (0 : ℤ)).natAbs
    omega
  | neg =>
    by_cases hz : z = 0
    · subst z
      rfl
    · have hOrigin : decide (z.natAbs = 0) = false :=
        decide_eq_false_iff_not.mpr (by omega)
      rw [hOrigin]
      by_cases hn : z < 0
      · rw [decide_eq_true hn]
        change z.natAbs + 1 = (z + (-1 : ℤ)).natAbs
        omega
      · rw [decide_eq_false_iff_not.mpr hn]
        change z.natAbs - 1 = (z + (-1 : ℤ)).natAbs
        omega
  | pos =>
    by_cases hn : z < 0
    · rw [decide_eq_true hn]
      change z.natAbs - 1 = (z + (1 : ℤ)).natAbs
      omega
    · rw [decide_eq_false_iff_not.mpr hn]
      change z.natAbs + 1 = (z + (1 : ℤ)).natAbs
      omega

/-- The stored destination side becomes nonnegative when the destination
row is the origin. -/
def foldedNormalize (origin neg : Bool) : Bool := if origin then false else neg

/-- Update only the scanned source symbol, and remove its old marker.
If the action does not write, the symbol is kept. -/
def FoldedRow.remove {k : ℕ} (b : FoldedRow k) (i : Fin k) (neg : Bool)
    (o : Option (Option Bool)) : FoldedRow k :=
  let next := o.getD (b.symbol i neg)
  { b with
    positive := if neg then b.positive else Function.update b.positive i next
    negative := if neg then Function.update b.negative i next else b.negative
    marker := Function.update b.marker i none }

/-- A fresh marker records the proper side of the new virtual position. -/
def FoldedRow.install {k : ℕ} (b : FoldedRow k) (i : Fin k)
    (neg : Bool) : FoldedRow k :=
  { b with marker := Function.update b.marker i (some (foldedNormalize b.origin neg)) }

/-- Normalization of the physical destination side gives the sign of
the destination address. -/
theorem foldedMotion_sign (z : ℤ) (m : SignType) :
    foldedNormalize (decide ((z + (m.cast : ℤ)).natAbs = 0))
      (foldedMotion (decide (z.natAbs = 0)) (decide (z < 0)) m).2
    = decide (z + (m.cast : ℤ) < 0) := by
  have hOrigin (x : ℤ) : decide (x.natAbs = 0) = decide (x = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have hNormalize (a b : Bool) : foldedNormalize a b = (!a && b) := by
    cases a <;> rfl
  simp only [hOrigin, hNormalize]
  cases m with
  | zero =>
    change (!decide (z + (0 : ℤ) = 0) && decide (z < 0)) = decide (z + 0 < 0)
    simp only [add_zero]
    by_cases hz : z = 0
    · subst z
      rfl
    · rw [decide_eq_false_iff_not.mpr hz]; rfl
  | neg =>
    by_cases hz : z = 0
    · subst z
      rfl
    · rw [decide_eq_false_iff_not.mpr hz]
      by_cases hn : z < 0
      · rw [decide_eq_true hn]
        change (!decide (z + (-1 : ℤ) = 0) && true) = decide (z + (-1 : ℤ) < 0)
        have hne : z + (-1 : ℤ) ≠ 0 := by omega
        have hneg : z + (-1 : ℤ) < 0 := by omega
        rw [decide_eq_false_iff_not.mpr hne, decide_eq_true hneg]; rfl
      · rw [decide_eq_false_iff_not.mpr hn]
        change (!decide (z + (-1 : ℤ) = 0) && false) = decide (z + (-1 : ℤ) < 0)
        have hneg : ¬ z + (-1 : ℤ) < 0 := by omega
        rw [decide_eq_false_iff_not.mpr hneg]; simp
  | pos =>
    by_cases hn : z < 0
    · rw [decide_eq_true hn]
      change (!decide (z + (1 : ℤ) = 0) && true) = decide (z + (1 : ℤ) < 0)
      by_cases hz : z + (1 : ℤ) = 0
      · have hneg : ¬ z + (1 : ℤ) < 0 := by omega
        rw [decide_eq_true hz, decide_eq_false_iff_not.mpr hneg]; rfl
      · have hneg : z + (1 : ℤ) < 0 := by omega
        rw [decide_eq_false_iff_not.mpr hz, decide_eq_true hneg]; rfl
    · rw [decide_eq_false_iff_not.mpr hn]
      change (!decide (z + (1 : ℤ) = 0) && false) = decide (z + (1 : ℤ) < 0)
      have hneg : ¬ z + (1 : ℤ) < 0 := by omega
      rw [decide_eq_false_iff_not.mpr hneg]; simp

end Agafonov.MatrixNormality.ClassifierMachine
