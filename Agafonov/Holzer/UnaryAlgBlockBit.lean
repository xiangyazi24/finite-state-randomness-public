module
public import Agafonov.Holzer.UnaryAlgLoopRun
public import Agafonov.Holzer.UnaryAlgOrd
@[expose] public section

/-!
# Reading the terminal bit of a simulated table

The ordinary step retains the blocked configuration. For Holzer's Theorem 17
the return value is the complement of its state's final bit.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

def finPosE (n : ℕ) : Ex (Rn n) :=
  .add (.add (.reg (rQ n)) (.const 2)) (.reg (rS n))

def nonfinalE (n : ℕ) : Ex (Rn n) :=
  .sub (.const 1) (.mod (.reg (rX n)) (.const 2))

/-- Read the table's final bit at the current state and complement it. -/
def blockBitCmd (n : ℕ) : RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (rPos n) (finPosE n)) <|
    .seq (shrCmd (registerEnv n) (rE0 n) (rPos n) (rX n) (rC n))
      (assign (registerEnv n) (rAccept n) (nonfinalE n))

theorem blockBit_run {B W M : ℕ} (a : Gh n) (s : RMState (Rn n) n)
    (hrep : Rep n W a.Z a.e (B * M) a.st s) :
    ∃ t, RMExec B W M (blockBitCmd n) s t ∧ t.reg (rDef n) = s.reg (rDef n) ∧
      t.reg (rAccept n) = (if (codeTab (n + 1) a.e).fin a.st.s then 0 else 1) := by
  let idx := codeQ a.e + 2 + a.st.s
  let u := Function.update s.reg (rPos n) idx
  let v := Function.update (Function.update u (rX n) (a.e / 2 ^ idx)) (rC n) 0
  have hs : a.st.s < codeQ a.e := hrep.hI.hs
  have hZ := hrep.hz4
  have hZW := hrep.zW
  have hidx : idx ≤ W := by unfold idx; omega
  have hcap := hrep.good.hb _ (smallReg_rg (i := 4) (by omega) (by omega) (by omega) (by omega))
  rw [hrep.re0] at hcap
  have hE : a.e ≤ W := hcap.trans hZW
  have hc := hrep.good.hc
  have pp : (registerEnv n).Plain (rPos n) := plain_ge (by omega) (by omega)
  have px : (registerEnv n).Plain (rX n) := plain_ge (by omega) (by omega)
  have pc : (registerEnv n).Plain (rC n) := plain_ge (by omega) (by omega)
  have hrun : registerRun B W M (assign (registerEnv n) (rPos n) (finPosE n) : RMCmd (Rn n) n) s.reg u := by
    have hr : (registerEnv n).RegsOk (finPosE n) := by
      intro r h
      simp [finPosE, Ex.regs] at h
      rcases h with rfl | rfl <;> exact plain_lt (by omega)
    have hok : Ex.ok W s.reg (finPosE n) := by
      simp only [finPosE, Ex.ok, Ex.eval, hrep.rq, hrep.rs]
      omega
    simpa only [finPosE, Ex.eval, hrep.rq, hrep.rs, idx, u] using
      (assign_run (B := B) (M := M) (S := n) (registerEnv n) (rPos n) (finPosE n) s.reg
        hr hok hc (by change 4 ≤ 12; omega) pp.1)
  have hu := clean_updP hc pp idx
  have hcode : u (rE0 n) = a.e := by
    simpa (disch := omega) [u, Function.update_apply, Agafonov.Holzer.rg_eq_iff] using hrep.re0
  have hpos : u (rPos n) = idx := Function.update_self ..
  have hshift : registerRun B W M (shrCmd (registerEnv n) (rE0 n) (rPos n) (rX n) (rC n) : RMCmd (Rn n) n) u v := by
    simpa only [v, hcode, hpos] using (shr_run (B := B) (W := W) (M := M) (S := n) (registerEnv n)
      (rE0 n) (rPos n) (rX n) (rC n) (plain_lt (by omega)) pp px pc
      (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega)) (by change 4 ≤ 12; decide) u hu (hcode ▸ hE) (hpos ▸ hidx) (by omega))
  have hv := clean_updP (clean_updP hu px (a.e / 2 ^ idx)) pc 0
  have hx : v (rX n) = a.e / 2 ^ idx := by
    simp (disch := omega) [v, Function.update_apply, Agafonov.Holzer.rg_eq_iff]
  have hr : (registerEnv n).RegsOk (nonfinalE n) := by simpa [Env.RegsOk, nonfinalE, Ex.regs] using px
  have hok : Ex.ok W v (nonfinalE n) := by
    simp only [nonfinalE, Ex.ok, Ex.eval, hx]
    have := Nat.div_le_self a.e (2 ^ idx)
    omega
  have hw := assign_run (B := B) (W := W) (M := M) (S := n) (registerEnv n) (rAccept n) (nonfinalE n) v
    hr hok hv (by change 5 ≤ 12; omega) (plain_ge (by omega) (by omega)).1
  refine ⟨_, (registerRun.seq hrun (registerRun.seq hshift hw)).exec s.slot, ?_, ?_⟩
  · simp (disch := omega) [u, v, Function.update_apply, Agafonov.Holzer.rg_eq_iff]
  · change Function.update v (rAccept n) _ (rAccept n) = _
    rw [Function.update_self]
    simp only [nonfinalE, Ex.eval, hx, codeTab, decide_eq_true hs, Bool.true_and, bitN]
    change 1 - a.e / 2 ^ idx % 2 =
      (if decide (a.e / 2 ^ idx % 2 = 1) = true then 0 else 1)
    split
    · rename_i h
      have h' := of_decide_eq_true h
      omega
    · rename_i h
      have h' : a.e / 2 ^ idx % 2 ≠ 1 := fun he => h (decide_eq_true he)
      omega


end Agafonov.Holzer.Alg
