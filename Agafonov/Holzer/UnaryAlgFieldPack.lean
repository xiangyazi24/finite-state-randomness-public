module
public import Agafonov.Holzer.UnaryDiagCodeEx
public import Agafonov.Holzer.UnaryAlgStepA
@[expose] public section

/-!
# Writing the fields of a table code

The encoder for Holzer's Theorem 17 reads fields in descending index order.
The accumulator holds the fields above the current index, shifted down to
the origin. Every multiply and add fits in the final field interval.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n : ℕ}

abbrev packIndex (n : ℕ) := rg n 68
abbrev packAcc (n : ℕ) := rg n 69
abbrev packDigit (n : ℕ) := rg n 53
abbrev packBase (n : ℕ) := rg n 54

def appendField (n : ℕ) : Ex (Rn n) :=
  .add (.reg (packDigit n)) (.mul (.reg (packBase n)) (.reg (packAcc n)))

/-- The field supplier reads the index after the decrement. -/
def packFieldsCmd (n : ℕ) (fetch : RMCmd (Rn n) n) : RMCmd (Rn n) n :=
  .whileNZ (packIndex n) (.seq (.dec (packIndex n))
    (.seq fetch (assign (registerEnv n) (packAcc n) (appendField n))))

private def highFields (w m j : ℕ) (digit : ℕ → ℕ) : ℕ :=
  fieldPack w (m - j) (fun i => digit (j + i))

private theorem highFields_succ (w m j : ℕ) (digit : ℕ → ℕ) (hj : j < m) :
    highFields w m j digit = digit j + 2 ^ w * highFields w m (j + 1) digit := by
  unfold highFields
  rw [show m - j = (m - (j + 1)) + 1 by omega]
  simp only [fieldPack, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem highFields_lt {w m : ℕ} {digit : ℕ → ℕ}
    (hd : ∀ j, j < m → digit j < 2 ^ w) {j : ℕ} (hj : j ≤ m) :
    highFields w m j digit < 2 ^ (m * w) := by
  apply lt_of_lt_of_le (fieldPack_lt w (m - j) _ ?_)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (Nat.sub_le m j)))
  intro i hi
  exact hd (j + i) (by omega)

private theorem appendField_run {B W M : ℕ} (s : RMState (Rn n) n)
    (hc : Ex.Clean (registerEnv n) 0 s.reg) (hs : RMInv B W M s)
    (hz : s.reg (packDigit n) + s.reg (packBase n) * s.reg (packAcc n) ≤ W) :
    RMExec B W M (assign (registerEnv n) (packAcc n) (appendField n)) s
      (s.setReg (packAcc n) (s.reg (packDigit n) + s.reg (packBase n) * s.reg (packAcc n))) := by
  have hp {i : ℕ} (h : i = 53 ∨ i = 54 ∨ i = 69) : (registerEnv n).Plain (rg n i) :=
    plain_ge (by rcases h with h | h | h <;> omega) (by rcases h with h | h | h <;> omega)
  have hr : (registerEnv n).RegsOk (appendField n) := by
    intro r h
    simp only [appendField, Ex.regs, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hp (Or.inl rfl)
    · exact hp (Or.inr (Or.inl rfl))
    · exact hp (Or.inr (Or.inr rfl))
  have hprod : s.reg (packBase n) * s.reg (packAcc n) ≤ W := by omega
  have hok : Ex.ok W s.reg (appendField n) :=
    ⟨hs.1 _, ⟨hs.1 _, hs.1 _, hprod⟩, hz⟩
  exact (assign_run (registerEnv n) _ _ _ hr hok hc (by simp [appendField, Ex.dep, registerEnv]) (hp (Or.inr (Or.inr rfl))).1).exec _

/-- Pack a dynamic number of fields with a single command. The predicate
`P` carries the source table and register frame across field reads. -/
theorem packFields_run {B W M w m : ℕ} (fetch : RMCmd (Rn n) n)
    (digit : ℕ → ℕ) (hd : ∀ j, j < m → digit j < 2 ^ w) (hcap : 2 ^ (m * w) ≤ W)
    (P : RMState (Rn n) n → Prop)
    (hdec : ∀ s, P s → ∀ j, P (s.setReg (packIndex n) j))
    (hacc : ∀ s, P s → ∀ x, P (s.setReg (packAcc n) x))
    (hfetch : ∀ s j, RMInv B W M s → P s → j < m → s.reg (packIndex n) = j →
      ∃ t, RMExec B W M fetch s t ∧ P t ∧ Ex.Clean (registerEnv n) 0 t.reg ∧
        t.reg (packIndex n) = j ∧ t.reg (packAcc n) = s.reg (packAcc n) ∧
        t.reg (packBase n) = 2 ^ w ∧ t.reg (packDigit n) = digit j)
    (s : RMState (Rn n) n) (hs : RMInv B W M s) (hp : P s)
    (hi : s.reg (packIndex n) = m) (ha : s.reg (packAcc n) = 0) :
    ∃ t, RMExec B W M (packFieldsCmd n fetch) s t ∧ P t ∧
      t.reg (packIndex n) = 0 ∧ t.reg (packAcc n) = fieldPack w m digit := by
  have hne : packAcc n ≠ packIndex n := rg_ne (by omega) (by omega) (by omega)
  have loop (j : ℕ) (hj : j ≤ m) (x : RMState (Rn n) n) (hx : RMInv B W M x)
      (hP : P x) (hidx : x.reg (packIndex n) = j)
      (hval : x.reg (packAcc n) = highFields w m j digit) :
      ∃ t, RMExec B W M (packFieldsCmd n fetch) x t ∧ P t ∧
        t.reg (packIndex n) = 0 ∧ t.reg (packAcc n) = highFields w m 0 digit := by
    induction j generalizing x with
    | zero => exact ⟨x, RMExec.whileNZ_done hidx, hP, hidx, hval⟩
    | succ j ih =>
      let y := x.setReg (packIndex n) j
      have hy : RMExec B W M (.dec (packIndex n)) x y := by
        simpa only [hidx, Nat.add_sub_cancel] using (RMExec.dec (B := B) (W := W) (M := M) (packIndex n) x)
      obtain ⟨t, hr, ht, hc, hti, hta, htb, htd⟩ := hfetch y j (rm_exec_inv hy hx)
        (hdec x hP j) hj (Function.update_self ..)
      have hprev : y.reg (packAcc n) = highFields w m (j + 1) digit := by
        simpa only [y, RMState.setReg, Function.update_of_ne hne] using hval
      have heq : t.reg (packDigit n) + t.reg (packBase n) * t.reg (packAcc n) =
          highFields w m j digit := by
        rw [htd, htb, hta, hprev, highFields_succ w m j digit hj]
      have hle := (highFields_lt hd (Nat.le_of_lt hj)).le.trans hcap
      have hpush := appendField_run t hc (rm_exec_inv hr (rm_exec_inv hy hx))
        (heq.le.trans hle)
      rw [heq] at hpush
      obtain ⟨u, hu, hup, hui, hua⟩ := ih (Nat.le_of_lt hj) _
        (rm_exec_inv hpush (rm_exec_inv hr (rm_exec_inv hy hx))) (hacc t ht _)
        (by simpa only [RMState.setReg, Function.update_of_ne (Ne.symm hne)] using hti)
        (Function.update_self ..)
      exact ⟨u, RMExec.whileNZ_step (by omega) (RMExec.seq hy (RMExec.seq hr hpush)) hu,
        hup, hui, hua⟩
  have hzero : highFields w m m digit = 0 := by simp [highFields, fieldPack]
  obtain ⟨t, h, hP, hi', ha'⟩ := loop m le_rfl s hs hp hi (ha.trans hzero.symm)
  exact ⟨t, h, hP, hi', by simpa [highFields] using ha'⟩


end Agafonov.Holzer.Alg
