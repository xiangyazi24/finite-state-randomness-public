module
public import Agafonov.Holzer.UnaryAlgTotalCode
public import Agafonov.Holzer.UnaryAlgFieldPack
public import Agafonov.Holzer.UnaryAlgReseed
@[expose] public section

/-!
# Appending the state flags and header to the encoded rows

The numbered table in Holzer's Theorem 17 has a single nonfinal state, with
index one. The program uses the closed form for this field, then restores
the initial layout for the inner loop.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

abbrev packUnit (n : ℕ) := rg n 55
abbrev packStates (n : ℕ) := rg n 56

def tableWordE (n : ℕ) : Ex (Rn n) :=
  let u := Ex.reg (packUnit n)
  .add (.sub (.mul (.const 2) u) (.const 1))
    (.mul (.mul (.const 4) u)
      (.add (.sub u (.const 3)) (.mul u (.reg (packAcc n)))))

/-- Complete the numeric code, copy its state count, and reset the layout. -/
def finishTable (n : ℕ) : RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (rE0 n) (tableWordE n))
    (.seq (assign (registerEnv n) (rQ n) (.reg (packStates n))) (reseedCode n))

theorem finishTable_run {n B W M e : ℕ} (s : RMState (Rn n) n)
    (hcap : RMInv B W M s) (hc : Ex.Clean (registerEnv n) 0 s.reg)
    (hq : 0 < codeQ e) (hpad : paddedCutoff n B e ≤ W) (he : Odd e)
    (hwidth : s.reg (rWd n) = W) (hslot : s.slot = fun _ => 1)
    (hstates : s.reg (packStates n) = (transformTable (n + 1) e).q)
    (hunit : s.reg (packUnit n) = 2 ^ (transformTable (n + 1) e).q)
    (hrows : s.reg (packAcc n) = rowPack (transformTable (n + 1) e)) :
    RMExec B W M (finishTable n) s (startRM n W (transformCode (n + 1) e)) := by
  let t := transformTable (n + 1) e
  let E := transformCode (n + 1) e
  let U := 2 ^ t.q
  let R := rowPack t
  have hcount := transformTable_count (n + 1) e
  obtain ⟨_, hhead, hcut, _⟩ := transformCode_spec (n := n) (B := B) hq
  change codeQ E = _ at hhead
  have hE : E ≤ W :=
    (Nat.le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) E)
      (Nat.le_mul_of_pos_left _ (pow_pos (show 0 < initScale n B from Nat.succ_pos _) _))).trans
      (hcut.trans hpad)
  have hU : 4 ≤ U := by
    have hp : 2 ≤ t.q := by change 2 ≤ (transformTable (n + 1) e).q; rw [hcount]; unfold totalStateCount; omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hword : E = 2 * U - 1 + (4 * U) * (U - 3 + U * R) := by
    change codeNum t = _
    rw [codeNum_split, transform_finPack]
    simp only [pow_succ]
    dsimp only [U, R, t]
    ring_nf
  have hlarge : (4 * U) * (U - 3 + U * R) ≤ W := by omega
  have hrest : U - 3 + U * R ≤ (4 * U) * (U - 3 + U * R) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hscale : 4 * U ≤ (4 * U) * (U - 3 + U * R) := Nat.le_mul_of_pos_right _ (by omega)
  have hmuls : Ex.ok W s.reg (tableWordE n) := by
    simp only [tableWordE, Ex.ok, Ex.eval, hunit, hrows]
    change ((2 ≤ W ∧ U ≤ W ∧ 2 * U ≤ W) ∧ 1 ≤ W) ∧ ((4 ≤ W ∧ U ≤ W ∧ 4 * U ≤ W) ∧
      ((U ≤ W ∧ 3 ≤ W) ∧ (U ≤ W ∧ R ≤ W ∧ U * R ≤ W) ∧ U - 3 + U * R ≤ W) ∧
      (4 * U) * (U - 3 + U * R) ≤ W) ∧ 2 * U - 1 + (4 * U) * (U - 3 + U * R) ≤ W
    have hR : R ≤ U * R := Nat.le_mul_of_pos_left _ (by omega)
    repeat' apply And.intro
    all_goals omega
  have hr : (registerEnv n).RegsOk (tableWordE n) := by
    intro r hi
    simp [tableWordE, Ex.regs] at hi
    rcases hi with rfl | rfl <;> exact plain_ge (by omega) (by omega)
  have hval : Ex.eval s.reg (tableWordE n) = E := by
    simpa only [tableWordE, Ex.eval, hunit, hrows] using hword.symm
  have hfirst := assign_run (B := B) (W := W) (M := M) (S := n) (registerEnv n) (rE0 n)
    (tableWordE n) s.reg hr hmuls hc (by simp [tableWordE, Ex.dep, registerEnv])
    (plain_lt (n := n) (i := 4) (by omega)).1
  rw [hval] at hfirst
  let x := s.setReg (rE0 n) E
  have hx : x.reg (packStates n) = codeQ E := by
    rw [hhead, ← hcount, ← hstates]
    exact Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)) _ _
  have hfirst' := hfirst.exec s.slot
  have hsecond := assign_run (B := B) (W := W) (M := M) (S := n) (registerEnv n) (rQ n)
    (.reg (packStates n)) x.reg (regsOk_reg _ (plain_ge (by omega) (by omega)))
    (show x.reg (packStates n) ≤ W from (rm_exec_inv hfirst' hcap).1 _)
    (clean_updP hc (plain_lt (n := n) (i := 4) (by omega)) E) (by change 1 ≤ 12; omega)
    (plain_lt (n := n) (i := 5) (by omega)).1
  change registerRun B W M _ x.reg (Function.update x.reg (rQ n) (x.reg (packStates n))) at hsecond
  rw [hx] at hsecond
  have hW := (initCutoff_ge he).trans ((initCutoff_le_paddedCutoff n B e).trans hpad)
  have hn := (initCutoff_heads (n := n) (B := B) he).trans ((initCutoff_le_paddedCutoff n B e).trans hpad)
  refine RMExec.seq hfirst' (RMExec.seq (hsecond.exec s.slot) (reseedCode_run _ hW hn ?_ ?_ ?_ hslot))
  · simpa (disch := omega) [x, RMState.setReg, Function.update_apply, Agafonov.Holzer.rg_eq_iff] using hwidth
  · simp (disch := omega) [x, E, RMState.setReg, Function.update_apply, Agafonov.Holzer.rg_eq_iff]
  · change Function.update x.reg (rQ n) (codeQ E) (rQ n) = codeQ E
    exact Function.update_self ..


end Agafonov.Holzer.Alg
