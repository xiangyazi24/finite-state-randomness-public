module
public import Agafonov.Holzer.UnaryAlgPackHeader
public import Agafonov.Holzer.UnaryAlgPaddedGate
@[expose] public section

/-!
# Preparing the registers for search-table encoding

For a positive source state count the padded cutoff bounds both the number of
rows and the binary place values used to append them in Holzer's Theorem 17.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

/-- Data needed throughout the register loop that emits the rows. -/
structure PackEnv (n W e : ℕ) (s : RMState (Rn n) n) : Prop where
  clean : Ex.Clean (registerEnv n) 0 s.reg
  wd : s.reg (rWd n) = W
  code : s.reg (rE0 n) = e
  sourceCount : s.reg (rQ n) = codeQ e
  slots : s.slot = fun _ => 1
  states : s.reg (packStates n) = (transformTable (n + 1) e).q
  unit : s.reg (packUnit n) = 2 ^ (transformTable (n + 1) e).q
  base : s.reg (packBase n) = 2 ^ rowW (n + 1) (transformTable (n + 1) e).q

def rowBaseE (n : ℕ) : Ex (Rn n) :=
  .mul (.reg (packUnit n)) (.const (2 ^ (1 + 2 * (n + 1))))

def rowsCountE (n : ℕ) : Ex (Rn n) :=
  .mul (.reg (packStates n)) (.const (3 ^ (n + 1)))

/-- Initialize the field width, row count, and power used for the final bits. -/
def startTable (n : ℕ) : RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (packStates n) (paddedStatesE n)) <|
  .seq (pow2Cmd (registerEnv n) (packStates n) (packUnit n) (rC n)) <|
  .seq (assign (registerEnv n) (packBase n) (rowBaseE n))
    (assign (registerEnv n) (packIndex n) (rowsCountE n))

theorem encoder_capacity {n B e W : ℕ} (hq : 0 < codeQ e) (hg : paddedCutoff n B e ≤ W) :
    2 ^ codeBits (n + 1) (transformTable (n + 1) e).q ≤ W := by
  rw [transformTable_count]
  unfold paddedCutoff at hg
  rw [ite_eq_right (Nat.ne_of_gt hq), max_le_iff] at hg
  let x := 2 ^ codeBits (n + 1) (totalStateCount (n + 1) (codeQ e))
  have hS : 0 < initScale n B := Nat.succ_pos _
  exact (Nat.le_self_pow (by decide : 12 ≠ 0) x).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos hS 12)).trans hg.2)

theorem startTable_run {n B W M e : ℕ} (hq : 0 < codeQ e) (hg : paddedCutoff n B e ≤ W)
    (s : RMState (Rn n) n) (hs : s = startRM n W e) :
    ∃ t, RMExec B W M (startTable n) s t ∧ PackEnv n W e t ∧
      t.reg (packIndex n) = (transformTable (n + 1) e).q * 3 ^ (n + 1) ∧
      t.reg (packAcc n) = 0 := by
  subst s
  let s := startRM n W e
  let P := (transformTable (n + 1) e).q
  let H := 3 ^ (n + 1)
  let j := rowW (n + 1) P
  have hP := transformTable_count (n + 1) e
  change P = _ at hP
  have hB := encoder_capacity hq hg
  change 2 ^ codeBits (n + 1) P ≤ W at hB
  have hpos : 0 < P := by rw [hP]; unfold totalStateCount; omega
  have hH : 0 < H := pow_pos (by decide) _
  have hj : 0 < j := by unfold j rowW; omega
  have hPH : 0 < P * H := Nat.mul_pos hpos hH
  have hrow : j ≤ P * H * j := Nat.le_mul_of_pos_left _ hPH
  have hrows : P * H ≤ P * H * j := Nat.le_mul_of_pos_right _ hj
  have hbits : P + 2 + (P + P * H * j) = codeBits (n + 1) P := rfl
  have htotal : codeBits (n + 1) P ≤ W := (show codeBits (n + 1) P < 2 ^ _ from Nat.lt_two_pow_self).le.trans hB
  have hpW : P ≤ W := by omega
  have hbase : 2 ^ j ≤ W :=
    (Nat.pow_le_pow_right (by decide) (by omega : j ≤ codeBits (n + 1) P)).trans hB
  have hunit : 2 ^ P ≤ W :=
    (Nat.pow_le_pow_right (by decide) (by omega : P ≤ codeBits (n + 1) P)).trans hB
  have hbaseEq : 2 ^ P * 2 ^ (1 + 2 * (n + 1)) = 2 ^ j := by
    rw [← pow_add]; congr 1; dsimp [j, rowW]; omega
  have hcn := startRM_count n W e
  have hc := startClean n W e
  have hreg : (registerEnv n).RegsOk (paddedStatesE n) := by
    simpa [Env.RegsOk, paddedStatesE, Ex.regs] using (plain_lt (n := n) (i := 5) (by omega))
  let x := Function.update s.reg (packStates n) P
  have hfirst : registerRun B W M (assign (registerEnv n) (packStates n) (paddedStatesE n) : RMCmd (Rn n) n)
      s.reg x := by
    simpa only [x, s, paddedStatesE, Ex.eval, hcn, hP, totalStateCount] using
      (assign_run (B := B) (M := M) (S := n) (registerEnv n) (packStates n) (paddedStatesE n)
        s.reg hreg (paddedStates_ok (show s.reg (rQ n) = codeQ e from hcn) (hP ▸ hpW))
        hc (by simp [paddedStatesE, Ex.dep, registerEnv]) (plain_ge (by omega) (by omega)).1)
  have hx : x (packStates n) = P := Function.update_self ..
  have hxc := clean_updP hc (plain_ge (n := n) (i := 56) (by omega) (by omega)) P
  let y := Function.update (Function.update x (packUnit n) (2 ^ P)) (rC n) 0
  have hpow : registerRun B W M (pow2Cmd (registerEnv n) (packStates n) (packUnit n) (rC n) : RMCmd (Rn n) n)
      x y := by
    simpa only [y, hx] using (pow2_run (B := B) (W := W) (M := M) (S := n) (registerEnv n)
      (packStates n) (packUnit n) (rC n) (plain_ge (by omega) (by omega))
      (plain_ge (by omega) (by omega)) (plain_ge (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega)) (by change 4 ≤ 12; decide) x hxc (hx ▸ hunit))
  have hyc : Ex.Clean (registerEnv n) 0 y :=
    clean_updP (clean_updP hxc (plain_ge (by omega) (by omega)) _) (plain_ge (by omega) (by omega)) _
  let z := Function.update y (packBase n) (2 ^ j)
  have hy : y (packUnit n) = 2 ^ P := by
    simp (disch := omega) [y, Function.update_apply, Agafonov.Holzer.rg_eq_iff]
  have hbaseRun : registerRun B W M (assign (registerEnv n) (packBase n) (rowBaseE n) : RMCmd (Rn n) n)
      y z := by
    have hr : (registerEnv n).RegsOk (rowBaseE n) := by
      simpa [rowBaseE, Env.RegsOk, Ex.regs] using (plain_ge (n := n) (i := 55) (by omega) (by omega))
    have hok : Ex.ok W y (rowBaseE n) := by
      simp only [rowBaseE, Ex.ok, Ex.eval, hy, hbaseEq]
      exact ⟨hunit, (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos P)).trans (hbaseEq.le.trans hbase), hbase⟩
    simpa only [rowBaseE, Ex.eval, hy, hbaseEq, z] using
      (assign_run (B := B) (M := M) (S := n) (registerEnv n) (packBase n) (rowBaseE n) y hr hok hyc
        (by change 4 ≤ 12; omega) (plain_ge (by omega) (by omega)).1)
  have hzc := clean_updP hyc (plain_ge (n := n) (i := 54) (by omega) (by omega)) (2 ^ j)
  have hzp : z (packStates n) = P := by
    simp (disch := omega) [z, y, x, Function.update_apply, Agafonov.Holzer.rg_eq_iff]
  have hr : (registerEnv n).RegsOk (rowsCountE n) := by
    simpa [rowsCountE, Env.RegsOk, Ex.regs] using (plain_ge (n := n) (i := 56) (by omega) (by omega))
  have hok : Ex.ok W z (rowsCountE n) := by
    have h := Nat.le_mul_of_pos_left H hpos
    simp only [rowsCountE, Ex.ok, Ex.eval, hzp]
    change P ≤ W ∧ H ≤ W ∧ P * H ≤ W
    omega
  have hlast := assign_run (B := B) (M := M) (S := n) (registerEnv n) (packIndex n) (rowsCountE n) z
    hr hok hzc (by change 4 ≤ 12; omega) (plain_ge (by omega) (by omega)).1
  change registerRun B W M _ z (Function.update z (packIndex n) (z (packStates n) * H)) at hlast
  rw [hzp] at hlast
  refine ⟨_, (registerRun.seq hfirst (registerRun.seq hpow (registerRun.seq hbaseRun hlast))).exec s.slot, ?_, Function.update_self .., ?_⟩
  · constructor
    · exact clean_updP hzc (plain_ge (by omega) (by omega)) _
    all_goals first
      | rfl
      | simp (disch := omega) [z, y, x, s, j, P, Function.update_apply, Agafonov.Holzer.rg_eq_iff,
          startRM_width, startRM_code, startRM_count]
  · have hzero := startScalar_zero (n := n) W e 69 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa (disch := omega) [z, y, x, s, Function.update_apply, Agafonov.Holzer.rg_eq_iff] using hzero


end Agafonov.Holzer.Alg
