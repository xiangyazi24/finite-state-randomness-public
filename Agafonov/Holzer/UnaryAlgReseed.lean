module
public import Agafonov.Holzer.UnaryAlgInitGate
@[expose] public section

/-!
# Resetting the simulator after table encoding

The encoder uses temporary registers during table construction. At the switch
to the inner machine of Holzer's Theorem 17 the code, its count and the input
width have their new values. Clear the remaining registers and initialize
the anchor and head permutation.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

def keepHeader (n : ℕ) (r : Fin (Rn n)) : Bool :=
  decide (r = rWd n ∨ r = rE0 n ∨ r = rQ n)

def clearRest {R S : ℕ} (keep : Fin R → Bool) : List (Fin R) → RMCmd R S
  | [] => .skip
  | r :: l => .seq (if keep r then .skip else clearRegister r) (clearRest keep l)

private theorem clearRest_run {R S B W M : ℕ} (keep : Fin R → Bool)
    (l : List (Fin R)) (ρ : Fin R → ℕ) :
    registerRun B W M (clearRest (S := S) keep l) ρ
      (fun r => if r ∈ l ∧ keep r = false then 0 else ρ r) := by
  induction l generalizing ρ with
  | nil => simpa [clearRest] using (registerRun.skip (B := B) (W := W) (M := M) (S := S) ρ)
  | cons r l ih =>
    cases h : keep r with
    | true =>
      simp only [clearRest, h, ite_true]
      refine Ex.RunR_of_eq (registerRun.seq (registerRun.skip ρ) (ih ρ)) ?_
      funext j
      by_cases he : j = r
      · subst j; simp [h]
      · simp only [List.mem_cons, he, false_or]
    | false =>
      have hseq := registerRun.seq (clrR_run (B := B) (M := M) (W := W) (S := S) r ρ)
        (ih (Function.update ρ r 0))
      simp only [clearRest, h, Bool.false_eq_true, ite_false]
      refine Ex.RunR_of_eq hseq ?_
      funext j
      by_cases he : j = r
      · subst j
        simp [h]
      · simp only [Function.update_of_ne he, List.mem_cons, he, false_or]

/-- Return to the initializer's layout after generating a table. -/
def reseedCode (n : ℕ) : RMCmd (Rn n) n :=
  .seq (clearRest (keepHeader n) (List.finRange (Rn n))) (prepareCmd n)

theorem reseedCode_run {n B W M e : ℕ} (s : RMState (Rn n) n) (hw : 2 ≤ W) (hn : n ≤ W)
    (hwd : s.reg (rWd n) = W) (he : s.reg (rE0 n) = e) (hq : s.reg (rQ n) = codeQ e)
    (hs : s.slot = fun _ => 1) :
    RMExec B W M (reseedCode n) s (startRM n W e) := by
  have h := clearRest_run (B := B) (W := W) (M := M) (S := n) (keepHeader n)
    (List.finRange (Rn n)) s.reg
  have hregs : (fun r => if r ∈ List.finRange (Rn n) ∧ keepHeader n r = false then 0 else s.reg r) =
      headerRegs n W e (codeQ e) 0 0 := by
    funext r
    simp only [List.mem_finRange, true_and, keepHeader, decide_eq_false_iff_not]
    by_cases h₁ : r = rWd n
    · subst r; simp [headerRegs, hwd]
    by_cases h₂ : r = rE0 n
    · subst r; simp [headerRegs, h₁, he]
    by_cases h₃ : r = rQ n
    · subst r; simp [headerRegs, h₁, h₂, hq]
    · simp [headerRegs, h₁, h₂, h₃]
  rw [hregs] at h
  have hh := h.exec s.slot
  conv at hh => rhs; rw [hs]
  exact RMExec.seq hh (prepareCmd_run W e hw hn)


end Agafonov.Holzer.Alg
