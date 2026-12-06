module
public import Agafonov.MatrixNormality.ClassifierMachine.FoldedTape

@[expose] public section

/-!
# Signed tape updates

Removing the head marker at its old row, changing the scanned symbol and
placing the marker at its new row implements the source action on one
virtual tape. All other tracks and the origin flag are preserved.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Holzer.Logspace
open Turing (MultiTapeTM Cfg)

/-- Applying a work-tape action to one source tape, leaving all other
configuration fields untouched. -/
def sourceWriteOne {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) (write : Option (Option Bool))
    (m : SignType) : Cfg k Bool Q w :=
  { c with
    workTapes := Function.update c.workTapes i
      (Function.update (c.workTapes i) (c.workTapePos i)
        (write.getD (c.workTapeSymbols i)))
    workTapePos := Function.update c.workTapePos i (c.workTapePos i + (m.cast : ℤ)) }

/-- Removing a virtual marker rewrites just the relevant stored symbol. -/
def foldedRemoved {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) (write : Option (Option Bool)) :
    ℕ → FoldedRow k :=
  let n := (c.workTapePos i).natAbs
  Function.update (foldedTape c) n ((foldedTape c n).remove i
    (decide (c.workTapePos i < 0)) write)

/-- The normalized side of the moved marker is the sign of the new
source head. -/
def foldedInstalled {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) (write : Option (Option Bool))
    (m : SignType) : ℕ → FoldedRow k :=
  let z := c.workTapePos i
  let n := (z + (m.cast : ℤ)).natAbs
  let t := foldedRemoved c i write
  Function.update t n ((t n).install i
    (foldedMotion (decide (z.natAbs = 0)) (decide (z < 0)) m).2)

/-- Removing the marker never alters the origin flag. -/
theorem foldedRemoved_origin {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) (wr : Option (Option Bool)) (n : ℕ) :
    (foldedRemoved c i wr n).origin = decide (n = 0) := by
  by_cases h : n = (c.workTapePos i).natAbs
  · subst n
    simp [foldedRemoved, FoldedRow.remove, foldedTape]
  · simp [foldedRemoved, Function.update_of_ne h, foldedTape]

/-- Removing the marker clears precisely that tape's marker function. -/
theorem foldedRemoved_marker {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i j : Fin k) (wr : Option (Option Bool)) (n : ℕ) :
    (foldedRemoved c i wr n).marker j =
      if j = i then none else (foldedTape c n).marker j := by
  by_cases h : n = (c.workTapePos i).natAbs
  · subst n
    by_cases hj : j = i
    · subst j
      simp [foldedRemoved, FoldedRow.remove]
    · simp [foldedRemoved, FoldedRow.remove, hj]
  · by_cases hj : j = i
    · subst j
      simp [foldedRemoved, Function.update_of_ne h, foldedTape, Ne.symm h]
    · simp [foldedRemoved, Function.update_of_ne h, hj]

/-- The nonnegative tracks of the folded result represent exactly the
nonnegative source addresses after writing one tape. -/
theorem foldedRemoved_positive {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i j : Fin k) (wr : Option (Option Bool))
    (m : SignType) (n : ℕ) :
    (foldedRemoved c i wr n).positive j =
      (foldedTape (sourceWriteOne c i wr m) n).positive j := by
  by_cases hj : j = i
  · subst j
    let z := c.workTapePos i
    by_cases hz : z < 0
    · have hne : (n : ℤ) ≠ z := by omega
      by_cases hn : n = z.natAbs
      · subst n
        simp [foldedRemoved, FoldedRow.remove, foldedTape,
          sourceWriteOne, Function.update_of_ne hne, hz, z]
      · simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne,
          Function.update_of_ne hn, Function.update_of_ne hne, z]
    · by_cases hn : n = z.natAbs
      · subst n
        have he : ((c.workTapePos i).natAbs : ℤ) = c.workTapePos i := by
          change (z.natAbs : ℤ) = z
          omega
        simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne,
          he, z, hz, FoldedRow.symbol, Cfg.workTapeSymbols]
      · have hne : (n : ℤ) ≠ z := by omega
        simp [foldedRemoved, foldedTape, sourceWriteOne,
          Function.update_of_ne hn, Function.update_of_ne hne, z]
  · by_cases hn : n = (c.workTapePos i).natAbs
    · subst n
      cases hs : decide (c.workTapePos i < 0) <;>
        simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne,
          Function.update_of_ne hj, hs]
    · simp [foldedRemoved, foldedTape, sourceWriteOne,
        Function.update_of_ne hn, Function.update_of_ne hj]

/-- The negative tracks of the folded result represent exactly the
negative source addresses after writing one tape. The unused negative
track at physical zero remains blank. -/
theorem foldedRemoved_negative {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i j : Fin k) (wr : Option (Option Bool))
    (m : SignType) (n : ℕ) :
    (foldedRemoved c i wr n).negative j =
      (foldedTape (sourceWriteOne c i wr m) n).negative j := by
  by_cases hj : j = i
  · subst j
    let z := c.workTapePos i
    by_cases hz : z < 0
    · by_cases hn : n = z.natAbs
      · subst n
        have h0 : c.workTapePos i ≠ 0 := ne_of_lt hz
        have he : -((c.workTapePos i).natAbs : ℤ) = c.workTapePos i := by
          change -(z.natAbs : ℤ) = z
          omega
        simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne,
          h0, he, z, hz, FoldedRow.symbol, Cfg.workTapeSymbols]
      · have hne : -(n : ℤ) ≠ z := by omega
        simp [foldedRemoved, foldedTape, sourceWriteOne, z,
          Function.update_of_ne hn, Function.update_of_ne hne]
    · by_cases h0 : n = 0
      · subst n
        by_cases hn : z.natAbs = 0
        · have hn' : (0 : ℕ) = z.natAbs := hn.symm
          simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne, hn', hz, z]
        · have hn' : (0 : ℕ) ≠ z.natAbs := Ne.symm hn
          simp [foldedRemoved, foldedTape, sourceWriteOne, Function.update_of_ne hn', z]
      · have hne : -(n : ℤ) ≠ z := by omega
        by_cases hn : n = z.natAbs
        · subst n
          simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne,
            hz, z, Function.update_of_ne hne]
        · simp [foldedRemoved, foldedTape, sourceWriteOne,
            Function.update_of_ne hn, Function.update_of_ne hne, z]
  · by_cases hn : n = (c.workTapePos i).natAbs
    · subst n
      cases hs : decide (c.workTapePos i < 0) <;>
        simp [foldedRemoved, FoldedRow.remove, foldedTape, sourceWriteOne,
          Function.update_of_ne hj, hs]
    · simp [foldedRemoved, foldedTape, sourceWriteOne,
        Function.update_of_ne hn, Function.update_of_ne hj]

/-- The folded physical update realizes exactly the source action on
one virtual tape. -/
theorem foldedInstalled_eq {k : ℕ} {Q : Type} {w : List Bool}
    (c : Cfg k Bool Q w) (i : Fin k) (wr : Option (Option Bool)) (m : SignType) :
    foldedInstalled c i wr m = foldedTape (sourceWriteOne c i wr m) := by
  funext n
  let z := c.workTapePos i
  let h := (z + (m.cast : ℤ)).natAbs
  apply FoldedRow.ext
  · by_cases hn : n = h
    · subst n
      simp [foldedInstalled, FoldedRow.install, foldedRemoved_origin, foldedTape, z, h]
    · simp [foldedInstalled, Function.update_of_ne hn, foldedRemoved_origin, foldedTape, z, h]
  · funext j
    by_cases hn : n = h
    · subst n
      simp [foldedInstalled, FoldedRow.install, z, h]
      exact foldedRemoved_positive c i j wr m _
    · simp [foldedInstalled, Function.update_of_ne hn, z, h]
      exact foldedRemoved_positive c i j wr m _
  · funext j
    by_cases hn : n = h
    · subst n
      simp [foldedInstalled, FoldedRow.install, z, h]
      exact foldedRemoved_negative c i j wr m _
    · simp [foldedInstalled, Function.update_of_ne hn, z, h]
      exact foldedRemoved_negative c i j wr m _
  · funext j
    by_cases hn : n = h
    · subst n
      by_cases hj : j = i
      · subst j
        simp [foldedInstalled, FoldedRow.install, foldedRemoved_origin,
          foldedTape, sourceWriteOne, z, h]
        simpa only [Int.natAbs_eq_zero] using foldedMotion_sign (c.workTapePos i) m
      · simp [foldedInstalled, FoldedRow.install, foldedRemoved_marker, foldedTape,
          sourceWriteOne, hj, z, h]
    · by_cases hj : j = i
      · subst j
        simp [foldedInstalled, Function.update_of_ne hn, foldedRemoved_marker, foldedTape,
          sourceWriteOne, Ne.symm hn, z, h]
      · simp [foldedInstalled, Function.update_of_ne hn, foldedRemoved_marker,
          foldedTape, sourceWriteOne, hj, z, h]

end Agafonov.MatrixNormality.ClassifierMachine
