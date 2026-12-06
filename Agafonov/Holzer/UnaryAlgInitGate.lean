module
public import Agafonov.Holzer.UnaryAlgInitHeader
@[expose] public section

/-!
# Bounded initialization for the unary hierarchy

Holzer's Theorem 17 uses a threshold for the width that grows polynomially in
the decoded table code. The test divides the width before comparing it with
a constant. Thus even an input below the threshold is rejected within its own
register capacity.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n B W M : ℕ}

def divideCode (n : ℕ) : RMCmd (Rn n) n :=
  assign (registerEnv n) (rX n) (.div (.reg (rX n)) (.reg (rE0 n)))

private theorem divideCode_run (w e x : ℕ) (he : 0 < e) (hcap : e ≤ W) (hx : x ≤ W) :
    registerRun B W M (divideCode n) (headerRegs n w e (codeQ e) x 0)
      (headerRegs n w e (codeQ e) (x / e) 0) := by
  let ρ := headerRegs n w e (codeQ e) x 0
  let a : Ex (Rn n) := .div (.reg (rX n)) (.reg (rE0 n))
  have hr : (registerEnv n).RegsOk a := by
    intro r h
    simp only [a, Ex.regs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact plain_ge (by omega) (by omega)
    · exact plain_lt (by omega)
  have hok : Ex.ok W ρ a := by
    simp only [a, ρ, Ex.ok, Ex.eval, headerRegs_bits, headerRegs_code]
    exact ⟨hx, hcap, he⟩
  have h := assign_run (B := B) (W := W) (M := M) (S := n) (registerEnv n) (rX n) a ρ hr hok
    (headerRegs_clean ..) (by change 4 ≤ 12; omega) (plain_ge (n := n) (i := 25) (by omega) (by omega)).1
  simpa only [divideCode, ρ, a, Ex.eval, headerRegs_bits, headerRegs_code,
    headerRegs_update_bits] using h

private theorem cutoffDigits_run (w e x d : ℕ) (he : 0 < e) (hcap : e ≤ W) (hx : x ≤ W) :
    registerRun B W M (repeatC d (divideCode n)) (headerRegs n w e (codeQ e) x 0)
      (headerRegs n w e (codeQ e) (x / e ^ d) 0) := by
  induction d generalizing x with
  | zero => simpa [repeatC] using
      (registerRun.skip (B := B) (W := W) (M := M) (S := n) (headerRegs n w e (codeQ e) x 0))
  | succ d ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact registerRun.seq (ih x hx)
      (divideCode_run w e (x / e ^ d) he hcap ((Nat.div_le_self _ _).trans hx))

private theorem cutoffLoad_run (w e : ℕ) (hc : w ≤ W) :
    registerRun B W M (assign (registerEnv n) (rX n) (.reg (rWd n)) : RMCmd (Rn n) n)
      (headerRegs n w e (codeQ e) 0 0) (headerRegs n w e (codeQ e) w 0) := by
  have hh := assign_run (B := B) (W := W) (M := M) (S := n)
    (registerEnv n) (rX n) (.reg (rWd n)) (headerRegs n w e (codeQ e) 0 0)
    (regsOk_reg _ (plain_lt (by omega)))
    (by simpa only [Ex.ok, headerRegs_width] using hc) (headerRegs_clean ..)
    (by change 1 ≤ 12; omega) (plain_ge (n := n) (i := 25) (by omega) (by omega)).1
  simpa only [Ex.eval, headerRegs_width, headerRegs_update_bits] using hh

private theorem cutoffScan_exec {R S : ℕ} (r : Fin R) (c d : RMCmd R S)
    (m : ℕ) (s t : RMState R S)
    (hh : RMExec B W M (if s.reg r < m then c else d) (s.setReg r 0) t) :
    RMExec B W M (cmpCScan r c d d m) s t := by
  induction m generalizing s with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero _)] at hh
    by_cases hz : s.reg r = 0
    · rw [s.setReg_self r 0 hz] at hh
      exact RMExec.ifZ_z hz hh
    · have hc : RMExec B W M (clearRegister r) s (s.setReg r 0) := by
        cases s with
        | mk reg slot => exact clrR_run r reg slot
      exact RMExec.ifZ_nz (Nat.pos_of_ne_zero hz) (RMExec.seq hc hh)
  | succ m ih =>
    by_cases hz : s.reg r = 0
    · rw [ite_eq_left (by omega), s.setReg_self r 0 hz] at hh
      exact RMExec.ifZ_z hz hh
    · have hlt : (s.setReg r (s.reg r - 1)).reg r < m ↔ s.reg r < m + 1 := by
        simp only [RMState.setReg, Function.update_self]; omega
      have h' := ih (s.setReg r (s.reg r - 1)) (by
        simpa only [hlt, RMState.setReg_setReg] using hh)
      exact RMExec.ifZ_nz (Nat.pos_of_ne_zero hz) (RMExec.seq (RMExec.dec _ _) h')

def seedHeadsCmd (n : ℕ) : ℕ → RMCmd (Rn n) n
  | 0 => .skip
  | j + 1 => .seq (seedHeadsCmd n j) (setC (rHd n j) j)

private theorem seedHeadsCmd_run (k : ℕ) (ρ : Fin (Rn n) → ℕ) (h : k ≤ W + 1) :
    registerRun B W M (seedHeadsCmd n k) ρ (seedHeads n k ρ) := by
  induction k with
  | zero => exact registerRun.skip _
  | succ k ih =>
    exact registerRun.seq (ih (by omega)) (setC_run _ _ _ (by omega))

def prepareCmd (n : ℕ) : RMCmd (Rn n) n :=
  .seq (.inc (rE n)) (seedHeadsCmd n (n + 1))

theorem prepareCmd_run (w e : ℕ) (hW : 2 ≤ W) (hn : n ≤ W) :
    RMExec B W M (prepareCmd n) ⟨headerRegs n w e (codeQ e) 0 0, fun _ => 1⟩
      (startRM n w e) := by
  have hz : headerRegs n w e (codeQ e) 0 0 (rE n) = 0 := by
    simp (disch := omega) [headerRegs, rg_eq_iff]
  have hi : registerRun B W M (.inc (rE n) : RMCmd (Rn n) n)
      (headerRegs n w e (codeQ e) 0 0) (Function.update (headerRegs n w e (codeQ e) 0 0) (rE n) 1) := by
    simpa only [hz, Nat.zero_add] using
      (registerRun.inc (B := B) (W := W) (M := M) (S := n) (r := rE n)
        (x := headerRegs n w e (codeQ e) 0 0) (by omega))
  exact (registerRun.seq hi (seedHeadsCmd_run (n + 1) _ (by omega))).exec _

/-- Parse the length code and enter the continuation only after the cutoff test succeeds. -/
def initCmd (n B : ℕ) (c : RMCmd (Rn n) n) : RMCmd (Rn n) n :=
  .seq (headerCmd n) <|
    .seq (assign (registerEnv n) (rX n) (.reg (rWd n))) <|
    .seq (repeatC 12 (divideCode n)) <|
    cmpCScan (rX n) .skip (.seq (prepareCmd n) c) (.seq (prepareCmd n) c) (initScale n B ^ 12)

private theorem header_reject (w e : ℕ) : headerRegs n w e (codeQ e) 0 0 (rAccept n) = 0 := by
  simp (disch := omega) [headerRegs, rg_eq_iff]

/-- The initializer supplies precisely the admissible start state to its continuation.
An input below the width threshold returns zero in the accept register. -/
theorem initCmd_run (c : RMCmd (Rn n) n) (hW : 2 ≤ W)
    (hinit : RMInv B W M (widthSeed n W)) (Q : ℕ → RMState (Rn n) n → Prop)
    (hnext : ∀ e j, Odd e → W = e * 2 ^ j → initCutoff n B e ≤ W →
      RMInv B W M (startRM n W e) →
      ∃ t, Q e t ∧ RMExec B W M c (startRM n W e) t) :
    ∃ e j t, Odd e ∧ W = e * 2 ^ j ∧
      (if initCutoff n B e ≤ W then Q e t else t.reg (rAccept n) = 0) ∧
      RMExec B W M (initCmd n B c) (widthSeed n W) t := by
  obtain ⟨e, j, he, hj, hew, hhead⟩ := headerCmd_run (n := n) (B := B) (M := M) W hW
    (by omega) le_rfl
  let ready : RMState (Rn n) n := ⟨headerRegs n W e (codeQ e) 0 0, fun _ => 1⟩
  let tested : RMState (Rn n) n := ⟨headerRegs n W e (codeQ e) (W / e ^ 12) 0, fun _ => 1⟩
  have hload := cutoffLoad_run (n := n) (B := B) (M := M) W e (le_refl W)
  have hdivide := cutoffDigits_run (n := n) (B := B) (M := M) W e W 12 he.pos hew (le_refl W)
  have hreset : tested.setReg (rX n) 0 = ready := by
    apply RMState.ext'
    · exact headerRegs_update_bits ..
    · rfl
  have hready : RMInv B W M ready := by
    rw [← hreset]
    exact (rm_exec_inv (hdivide.exec _) (rm_exec_inv (hload.exec _)
      (rm_exec_inv (hhead.exec _) hinit))).setReg _ (Nat.zero_le _)
  have htest : ¬ tested.reg (rX n) < initScale n B ^ 12 ↔ initCutoff n B e ≤ W := by
    rw [not_lt, show tested.reg (rX n) = W / e ^ 12 from headerRegs_bits ..,
      Nat.le_div_iff_mul_le (pow_pos he.pos _)]
    rfl
  have hfinish : ∃ t, (if initCutoff n B e ≤ W then Q e t else t.reg (rAccept n) = 0) ∧
      RMExec B W M
        (cmpCScan (rX n) .skip (.seq (prepareCmd n) c) (.seq (prepareCmd n) c) (initScale n B ^ 12))
        tested t := by
    by_cases hg : initCutoff n B e ≤ W
    · have hp := prepareCmd_run (B := B) (M := M) W e hW ((initCutoff_heads he).trans hg)
      obtain ⟨t, hQ, hc⟩ := hnext e j he hj hg (rm_exec_inv hp hready)
      refine ⟨t, by simpa only [ite_eq_left hg] using hQ, cutoffScan_exec _ _ _ _ _ _ ?_⟩
      rw [ite_eq_right (htest.mpr hg), hreset]
      exact RMExec.seq hp hc
    · refine ⟨ready, by simpa only [ite_eq_right hg] using header_reject (n := n) W e,
        cutoffScan_exec _ _ _ _ _ _ ?_⟩
      rw [ite_eq_left (by by_contra hn; exact hg (htest.mp hn)), hreset]
      exact RMExec.skip _
  obtain ⟨t, ht, htail⟩ := hfinish
  exact ⟨e, j, t, he, hj, ht, RMExec.seq (hhead.exec _) (RMExec.seq (hload.exec _)
    (RMExec.seq (hdivide.exec _) htail))⟩


end Agafonov.Holzer.Alg
