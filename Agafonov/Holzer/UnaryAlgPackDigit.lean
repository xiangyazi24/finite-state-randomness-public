module
public import Agafonov.Holzer.UnaryAlgDfsRow
public import Agafonov.Holzer.UnaryAlgPackMove
@[expose] public section

/-!
# Encoding a decoded transition in a row field (Holzer, Theorem 17)

The field is zero for an absent transition. For a present transition the
low bit is one, followed by the destination and the two-bit move digits.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

def entryE (n : ℕ) : Ex (Rn n) :=
  .add (.add (.const 1) (.mul (.const 2) (.reg (rDst n))))
    (.mul (.mul (.const 2) (.reg (rg n 55))) (.reg (packDigit n)))

/-- Write a decoded transition as the next binary field. -/
def writeEntry (n : ℕ) : RMCmd (Rn n) n :=
  .ifZ (rDef n) (clearRegister (packDigit n)) (.seq (writeMoves n 0 (n + 1))
    (assign (registerEnv n) (packDigit n) (entryE n)))

theorem writeEntry_run {B W M : ℕ} (t : Tab (n + 1)) (ht : TabOk t)
    (s : RMState (Rn n) n) (i : ℕ) (hi : i < t.q) (v : Fin (n + 1) → Fin 3)
    (hc : Ex.Clean (registerEnv n) 0 s.reg) (hu : s.reg (rg n 55) = 2 ^ t.q)
    (hbase : 2 ^ rowW (n + 1) t.q ≤ W) (hr : RowResult n (t.act i v) s.reg) :
    RMExec B W M (writeEntry n) s (s.setReg (packDigit n) (rowEntry t i v)) := by
  have hmoves : 2 ^ ((n + 1) * 2) ≤ W :=
    (Nat.pow_le_pow_right (by decide) (by unfold rowW; omega : (n + 1) * 2 ≤ rowW (n + 1) t.q)).trans hbase
  have hunit : 2 * 2 ^ t.q ≤ W := by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (by unfold rowW; omega : t.q + 1 ≤ rowW (n + 1) t.q)).trans hbase
  cases ha : t.act i v with
  | none =>
    rw [ha] at hr
    simpa only [RMState.setReg, writeEntry, rowEntry, ha] using
      (RMExec.ifZ_z (d := .seq (writeMoves n 0 (n + 1)) (assign (registerEnv n) (packDigit n) (entryE n))) hr ((clrR_run (B := B) (W := W) (M := M) (S := n)
        (packDigit n) s.reg).exec s.slot))
  | some a =>
    obtain ⟨d, m⟩ := a
    rw [ha] at hr
    obtain ⟨hdef, hdst, hmv⟩ := hr
    have h1 := writeMoves_run (B := B) (M := M) s.reg hc hmoves m hmv
    let ρ := Function.update s.reg (packDigit n) (movePack m)
    have hcap := (rowEntry_lt t ht hi v).le.trans hbase
    have heq : rowEntry t i v = 1 + 2 * d + (2 * 2 ^ t.q) * movePack m := by
      simp only [rowEntry, ha, pow_succ']
    rw [heq] at hcap
    have hρd : ρ (rDst n) = d := by
      simpa only [ρ, Function.update_of_ne (rg_ne (by omega) (by omega) (by omega) : rDst n ≠ packDigit n)] using hdst
    have hρu : ρ (rg n 55) = 2 ^ t.q := by
      simpa only [ρ, Function.update_of_ne (rg_ne (by omega) (by omega) (by omega) : rg n 55 ≠ packDigit n)] using hu
    have hρm : ρ (packDigit n) = movePack m := Function.update_self ..
    have hdepth : (entryE n).dep ≤ (registerEnv n).D := by simp [entryE, Ex.dep, registerEnv]
    have hok : Ex.ok W ρ (entryE n) := by
      have hM := (movePack_lt m).le
      rw [Nat.mul_comm 2 (n + 1)] at hM
      simp only [entryE, Ex.ok, Ex.eval, hρd, hρu, hρm]
      have := Nat.two_pow_pos t.q
      repeat' constructor <;> omega
    have hp : (registerEnv n).Plain (packDigit n) := plain_ge (by omega) (by omega)
    have hregs : (registerEnv n).RegsOk (entryE n) := by
      intro r hr
      simp [entryE, Ex.regs] at hr
      rcases hr with rfl | rfl | rfl
      · exact plain_lt (by omega)
      · exact plain_ge (by omega) (by omega)
      · exact hp
    have h2 := assign_run (B := B) (M := M) (S := n) (registerEnv n) (packDigit n) (entryE n)
      ρ hregs hok (clean_updP hc hp _) hdepth hp.1
    have hv : Ex.eval ρ (entryE n) = rowEntry t i v := by
      simp only [entryE, Ex.eval, hρd, hρu, hρm, heq]
    rw [hv] at h2
    have hseq := (registerRun.seq h1 h2).exec s.slot
    simpa only [RMState.setReg, writeEntry, ρ, Function.update_idem] using
      (RMExec.ifZ_nz (c := clearRegister (packDigit n)) (show 0 < s.reg (rDef n) by omega) hseq)


end Agafonov.Holzer.Alg
