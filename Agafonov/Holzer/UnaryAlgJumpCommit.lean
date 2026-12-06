module
public import Agafonov.Holzer.UnaryAlgJumpSchedule
public import Agafonov.Holzer.UnaryAlgWin
@[expose] public section

/-!
# Installing the new anchor after slot updates (Holzer, Theorem 17)

The physical slot jump is complete before this block changes the anchor metadata or
the location-to-head map. A physical winner swaps its location with the old anchor.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim

variable {n : ℕ}

/-- Ghost state for the register-only update that installs the winning anchor. -/
structure JumpCommitInput (n : ℕ) where
  entry : RMState (Rn n) n
  Z : ℕ

/-- Only the counter, anchor representation and the two swapped map entries are written. -/
def JumpCommitWrites (n : ℕ) (winner : Option (Fin n)) (i : ℕ) : Prop :=
  i = 1 ∨ i = 2 ∨ i = 3 ∨
    ∃ j ∈ winner, i = 80 + 8 * j.val + 1 ∨ i = 80 + 8 * n + 1

private def jumpCounterAssign (n : ℕ) : Fin (Rn n) × Ex (Rn n) := (rM n, .const 0)

private def jumpOffsetAssign (n : ℕ) : Fin (Rn n) × Ex (Rn n) :=
  (rE n, .reg (rJumpOffset n))

private def jumpSideAssign (n : ℕ) (right : Bool) : Fin (Rn n) × Ex (Rn n) :=
  (rAl n, .const (if right then 1 else 0))

private def jumpOldHeadAssign (winner : Fin n) : Fin (Rn n) × Ex (Rn n) :=
  (rHd n winner.val, .reg (rHd n n))

private def jumpNewHeadAssign (n : ℕ) : Fin (Rn n) × Ex (Rn n) :=
  (rHd n n, .reg (rWinHead n))

private def jumpCommitList (n : ℕ) (right : Bool) (winner : Option (Fin n)) :
    List (Fin (Rn n) × Ex (Rn n)) :=
  [jumpCounterAssign n, jumpOffsetAssign n, jumpSideAssign n right] ++
    winner.elim [] (fun c => [jumpOldHeadAssign c, jumpNewHeadAssign n])

private theorem jumpCommitMem {p : Fin (Rn n) × Ex (Rn n)} {right : Bool} {winner : Option (Fin n)} :
    p ∈ jumpCommitList n right winner ↔
      p = jumpCounterAssign n ∨ p = jumpOffsetAssign n ∨ p = jumpSideAssign n right ∨
        ∃ j ∈ winner, p = jumpOldHeadAssign j ∨ p = jumpNewHeadAssign n := by
  cases winner <;> simp [jumpCommitList]

private theorem jumpCommitInd (right : Bool) (w : Option (Fin n)) : AsgInd (jumpCommitList n right w) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  cases w with
  | none =>
    simp (disch := omega) [jumpCommitList, jumpCounterAssign, jumpOffsetAssign, jumpSideAssign,
      AsgInd, Ex.regs, rg_eq_iff]
  | some c =>
    have hc := c.isLt
    simp (disch := omega) [jumpCommitList, jumpCounterAssign, jumpOffsetAssign, jumpSideAssign,
      jumpOldHeadAssign, jumpNewHeadAssign, AsgInd, Ex.regs, rg_eq_iff]
    omega

private theorem jumpCommitGood (right : Bool) (w : Option (Fin n)) :
    AsgGood (registerEnv n) (jumpCommitList n right w) := by
  have mainPl (i : ℕ) (hi : i < 80) (hp : i < 10 ∨ 24 ≤ i) :
      (registerEnv n).Plain (rg n i) := envR_plain (by omega) hp
  have cPl (i : ℕ) (hi : i ≤ n) : (registerEnv n).Plain (rHd n i) :=
    plain_arr (h := i) (c := 1) hi (by omega)
  have step {r : Fin (Rn n)} {e : Ex (Rn n)} (hr : (registerEnv n).Plain r) (he : (registerEnv n).RegsOk e)
      (hd : 1 = e.dep) :
      (registerEnv n).RegsOk e ∧ e.dep ≤ (registerEnv n).D ∧
        (∀ j, j < (registerEnv n).D → (registerEnv n).tmp j ≠ r) ∧ r ≠ (registerEnv n).z1 ∧ r ≠ (registerEnv n).z2 := by
    refine ⟨he, ?_, hr.1, hr.2.1, hr.2.2⟩
    rw [← hd]
    change 1 ≤ 12
    decide
  have constOk (v : ℕ) : (registerEnv n).RegsOk (.const v) := by
    intro r hr
    exact (List.not_mem_nil hr).elim
  intro p hp
  rcases jumpCommitMem.mp hp with rfl | rfl | rfl | ⟨j, hj, rfl | rfl⟩
  · exact step (mainPl 1 (by decide) (by decide)) (constOk 0) rfl
  · exact step (mainPl 2 (by decide) (by decide)) (regsOk_reg _ (mainPl 70 (by decide) (by decide))) rfl
  · exact step (mainPl 3 (by decide) (by decide)) (constOk _) rfl
  · have hj := j.isLt
    exact step (cPl j.val (by omega)) (regsOk_reg _ (cPl n le_rfl)) rfl
  · exact step (cPl n le_rfl) (regsOk_reg _ (mainPl 65 (by decide) (by decide))) rfl

/-- How a physical winner changes the old array of head names. -/
def JumpCommitInput.headAt (a : JumpCommitInput n) (w : Option (Fin n)) (j : Fin (n + 1)) : ℕ :=
  w.elim (a.entry.reg (rHd n j.val)) fun c =>
    if j = Fin.last n then a.entry.reg (rWinHead n)
    else if j = c.castSucc then a.entry.reg (rHd n n)
    else a.entry.reg (rHd n j.val)

/-- Install the computed offset and the winning side, reset the phase, and exchange the two
head names when the winner was occupying a physical slot. -/
theorem jumpCommit (B : ℕ) (right : Bool) (winner : Option (Fin n)) :
    RT (S := n) B
      (fun W _ (a : JumpCommitInput n) s => s = a.entry ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z (JumpCommitWrites n winner) (fun _ => False) a.entry s ∧
        s.reg (rM n) = 0 ∧ s.reg (rE n) = a.entry.reg (rJumpOffset n) ∧
        s.reg (rAl n) = (if right then 1 else 0) ∧
        ∀ j : Fin (n + 1), s.reg (rHd n j.val) = a.headAt winner j) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  let l := jumpCommitList n right winner
  have hG := jumpCommitGood (n := n) right winner
  have hI := jumpCommitInd (n := n) right winner
  have vals {W : ℕ} {a : JumpCommitInput n} (hg : Good n W a.Z a.entry.reg)
      {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ l) : p.2.eval a.entry.reg ≤ a.Z := by
    rcases jumpCommitMem.mp hp with rfl | rfl | rfl | ⟨j, hj, rfl | rfl⟩
    · exact Nat.zero_le _
    · exact hg.hb _ (smallReg_rg (by omega) (by omega) (by omega) (by omega))
    · change (if right then 1 else 0) ≤ a.Z
      have := hg.hZ
      split <;> omega
    · exact hg.hb _ (smallReg_rg (by omega) (by omega) (by omega) (by omega))
    · exact hg.hb _ (smallReg_rg (by omega) (by omega) (by omega) (by omega))
  have writes {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ l) :
      ∃ i < Rn n, p.1 = rg n i ∧ JumpCommitWrites n winner i ∧ i ≠ 29 := by
    rcases jumpCommitMem.mp hp with rfl | rfl | rfl | ⟨j, hj, rfl | rfl⟩
    · exact ⟨1, by omega, rfl, Or.inl rfl, by decide⟩
    · exact ⟨2, by omega, rfl, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨3, by omega, rfl, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · have hj' := j.isLt
      exact ⟨80 + 8 * j.val + 1, by omega, rfl, Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩)), by omega⟩
    · exact ⟨80 + 8 * n + 1, by omega, rfl, Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr rfl⟩)), by omega⟩
  refine RT.stage (fun a : JumpCommitInput n => a.Z) l hG hI ?_ ?_
  · rintro W M a s hs ⟨rfl, hg⟩
    refine ⟨hg, fun p hp => ?_⟩
    have hb := (vals hg hp).trans hg.zle
    rcases jumpCommitMem.mp hp with rfl | rfl | rfl | ⟨j, hj, rfl | rfl⟩ <;> exact hb
  · rintro W M a s hs ⟨rfl, hg⟩
    have frame := (FrameT.refl (T := JumpCommitWrites n winner) (J := fun _ => False) hg).asg hG hI
      (fun p hp => by
        obtain ⟨i, hi, hreg, _, hne⟩ := writes hp
        rw [hreg]
        exact rg_ne hi (by omega) hne)
      (fun _ hp _ => vals hg hp)
      (fun p hp => by
        obtain ⟨i, hi, hreg, hw, _⟩ := writes hp
        exact ⟨i, hi, hreg, Or.inl hw⟩)
    have hget := asgRun_mem l a.entry.reg hI
    refine ⟨frame, ?_, ?_, ?_, ?_⟩
    · exact hget (jumpCounterAssign n) (jumpCommitMem.mpr (Or.inl rfl))
    · exact hget (jumpOffsetAssign n) (jumpCommitMem.mpr (Or.inr (Or.inl rfl)))
    · exact hget (jumpSideAssign n right) (jumpCommitMem.mpr (Or.inr (Or.inr (Or.inl rfl))))
    · intro j
      have hj := j.isLt
      cases winner with
      | none =>
        exact frame.reg (80 + 8 * j.val + 1) (by omega)
          (by simp [JumpCommitWrites]; omega)
      | some c =>
        have hc := c.isLt
        by_cases hl : j = Fin.last n
        · subst j
          change asgRun l a.entry.reg (rHd n n) = a.headAt (some c) (Fin.last n)
          rw [show a.headAt (some c) (Fin.last n) = a.entry.reg (rWinHead n) by simp [JumpCommitInput.headAt]]
          exact hget (jumpNewHeadAssign n) (jumpCommitMem.mpr (Or.inr (Or.inr (Or.inr ⟨c, by simp, Or.inr rfl⟩))))
        · by_cases he : j = c.castSucc
          · subst j
            rw [show a.headAt (some c) c.castSucc = a.entry.reg (rHd n n) by
              simp [JumpCommitInput.headAt, Fin.castSucc_lt_last c |>.ne]]
            exact hget (jumpOldHeadAssign c) (jumpCommitMem.mpr (Or.inr (Or.inr (Or.inr ⟨c, by simp, Or.inl rfl⟩))))
          · rw [show a.headAt (some c) j = a.entry.reg (rHd n j.val) by simp [JumpCommitInput.headAt, hl, he]]
            have hlast : j.val ≠ n := fun hh => hl (Fin.ext hh)
            have hcast : j.val ≠ c.val := fun hh => he (Fin.ext hh)
            exact frame.reg (80 + 8 * j.val + 1) (by omega)
              (by simp [JumpCommitWrites]; omega)


end Agafonov.Holzer.Alg
