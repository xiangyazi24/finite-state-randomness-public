module
public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import Agafonov.Holzer.LogSpaceDefinitions

@[expose] public section

/-!
# Work-tape windows of the deterministic multi-tape model

The source space bound charges all computation prefixes, not only the
halting configuration. Here the bound is converted to a signed cell window
for the two-way source tapes.
-/

namespace Agafonov.MatrixNormality.ClassifierMachine

open Turing

/-- Every source work head and nonblank cell is in the signed window
given by the total visited-cell bound, at every deterministic iterate. -/
theorem sourceStorage_fitsIn {k : ℕ} {Q : Type}
    (tm : MultiTapeTM k Bool Q) (w : List Bool) (s : ℕ)
    (hs : tm.RunsInSpace w s) (t : ℕ) :
    (tm.runFrom (tm.initCfg w) t).storage.FitsIn (fun _ => s) := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w t
  have hp := p.storage_fitsIn
  have hb (i : Fin k) : p.spaceUsedByTape i ≤ s := by
    have h : p.spaceUsedByTape i ≤ ∑ j, p.spaceUsedByTape j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h.trans (hs p)
  have hf := Storage.FitsIn_mono hb hp
  rw [MultiTapeTM.computationPath_last_eq_runFrom] at hf
  exact hf

/-- Both marked input boundaries of the target are blank in the source. -/
def sourceInputSymbol : Holzer.Logspace.InputSymbol → Option Bool
  | .leftEnd => none
  | .rightEnd => none
  | .bit b => some b

/-- The models agree on the input symbol when their shifted positions agree. -/
theorem sourceInputSymbol_eq {k : ℕ} {Q : Type} {w : List Bool}
    (c : Turing.Cfg k Bool Q w) :
    sourceInputSymbol (Holzer.Logspace.readInput w c.inputPos.val) = c.inputSymbol := by
  unfold Cfg.inputSymbol
  split
  · rename_i h
    have h0 : c.inputPos.val = 0 := by grind
    simp [h0, Holzer.Logspace.readInput, sourceInputSymbol]
  next h0 =>
    split
    · rename_i h
      have h1 : c.inputPos.val = w.length + 1 := by grind
      simp [h1, Holzer.Logspace.readInput, sourceInputSymbol]
    next h1 =>
      have hz : c.inputPos.val ≠ 0 := by
        intro h
        exact h0 (Fin.ext h)
      have hr : c.inputPos.val ≠ w.length + 1 := by grind
      have hp := c.inputPos.isLt
      have hj : c.inputPos.val - 1 < w.length := by omega
      conv_lhs => rw [show c.inputPos.val = (c.inputPos.val - 1) + 1 by omega]
      simp only [Holzer.Logspace.readInput, List.getElem?_eq_getElem hj, sourceInputSymbol]

/-- The source action's input movement is clipped exactly as in the target. -/
def sourceMove : SignType → Holzer.Logspace.Move
  | .neg => .left
  | .zero => .stay
  | .pos => .right

/-- Shifted input positions after the same input movement coincide. -/
theorem sourceMove_eq {n : ℕ} (p : Fin (n + 2)) (m : SignType) :
    (Turing.moveInputPos p m).val =
      min ((sourceMove m).apply p.val) (n + 1) := by
  have h := Turing.val_moveInputPos_eq p m
  have hp := p.isLt
  cases m <;> simp [sourceMove, Holzer.Logspace.Move.apply, SignType.cast] at h ⊢ <;> omega

end Agafonov.MatrixNormality.ClassifierMachine
