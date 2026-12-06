module
public import Agafonov.Holzer.UnaryAlgIter
public import Agafonov.Holzer.UnaryAlgBnd
public import Agafonov.Holzer.UnaryDiag
@[expose] public section

/-!
# Shifts and powers of two on registers (Theorem 17, register layer)

`shrCmd` computes `X := E / 2 ^ P` by halving `P` times; `pow2Cmd` computes `Y := 2 ^ P`.
Both destroy the counter register `C`, which ends at `0`.
-/


namespace Agafonov.Holzer

variable {R S B W M : ℕ}

local notation "upd" => Function.update

theorem asgGood_two (E : Env R) (d1 d2 : Fin R) (e1 e2 : Ex R)
    (h1 : E.RegsOk e1) (h2 : E.RegsOk e2) (hd1 : E.Plain d1) (hd2 : E.Plain d2)
    (hD1 : Ex.dep e1 ≤ E.D) (hD2 : Ex.dep e2 ≤ E.D) :
    AsgGood E [(d1, e1), (d2, e2)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨h1, hD1, hd1.1, hd1.2.1, hd1.2.2⟩
  · exact ⟨h2, hD2, hd2.1, hd2.2.1, hd2.2.2⟩

theorem regsOk_reg (E : Env R) {r : Fin R} (h : E.Plain r) : E.RegsOk (.reg r) := by
  intro r' hr'
  simp [Ex.regs] at hr'
  subst hr'
  exact h

/-- `X := E / 2 ^ P`, destroying the counter `C`. -/
def shrCmd (E : Env R) (rE rP rX rC : Fin R) : RMCmd R S :=
  .seq (asgCmd E [(rX, .reg rE), (rC, .reg rP)])
    (.whileNZ rC (.seq (assign E rX (.div (.reg rX) (.const 2))) (.dec rC)))

theorem shr_run (E : Env R) (rE rP rX rC : Fin R)
    (pE : E.Plain rE) (pP : E.Plain rP) (pX : E.Plain rX) (pC : E.Plain rC)
    (hXE : rX ≠ rE) (hXP : rX ≠ rP) (hXC : rX ≠ rC) (_hCE : rC ≠ rE) (_hCP : rC ≠ rP)
    (hD : 4 ≤ E.D) (x : Fin R → ℕ) (hc : Ex.Clean E 0 x) (hE : x rE ≤ W) (hP : x rP ≤ W)
    (hW2 : 2 ≤ W) :
    registerRun B W M (shrCmd E rE rP rX rC : RMCmd R S) x (upd (upd x rX (x rE / 2 ^ x rP)) rC 0) := by
  let f : ℕ → Fin R → ℕ := fun i => upd (upd x rX (x rE / 2 ^ i)) rC (x rP - i)
  have hg := asgGood_two E rX rC (.reg rE) (.reg rP) (regsOk_reg E pE) (regsOk_reg E pP) pX pC
    (by simp [Ex.dep]; omega) (by simp [Ex.dep]; omega)
  have hk : asgOk W [(rX, (.reg rE : Ex R)), (rC, .reg rP)] x := by
    simp [asgOk, Ex.ok, Ex.eval, hE, hP, hXP.symm]
  have h1 := asg_run (B := B) (M := M) (S := S) E _ x hg hc hk
  have hf0 : asgRun [(rX, (.reg rE : Ex R)), (rC, .reg rP)] x = f 0 := by
    funext j
    simp only [asgRun, Ex.eval, f, Function.update_apply]
    split_ifs <;> simp_all
  rw [hf0] at h1
  have hcl : ∀ i, Ex.Clean E 0 (f i) := fun i =>
    Clean.upd_other (Clean.upd_other hc pX.1 pX.2.1 pX.2.2 _) pC.1 pC.2.1 pC.2.2 _
  have hfX : ∀ i, f i rX = x rE / 2 ^ i := fun i => by
    simp only [f, Function.update_apply]
    split_ifs <;> simp_all
  have hfC : ∀ i, f i rC = x rP - i := fun i => by simp [f]
  have hs : ∀ i < x rP, registerRun B W M (.seq (assign E rX (.div (.reg rX) (.const 2))) (.dec rC) :
      RMCmd R S) (f i) (f (i + 1)) := by
    intro i hi
    have hok : Ex.ok W (f i) (.div (.reg rX) (.const 2)) := by
      refine ⟨?_, ?_, ?_⟩
      · show f i rX ≤ W
        rw [hfX]
        exact le_trans (Nat.div_le_self _ _) hE
      · show 2 ≤ W
        exact hW2
      · show 0 < 2
        omega
    have ha := assign_run (B := B) (W := W) (M := M) (S := S) E rX (.div (.reg rX) (.const 2))
      (f i) (by
        intro r' hr'
        simp [Ex.regs] at hr'
        subst hr'
        exact pX) hok (hcl i) (by simp [Ex.dep]; omega) pX.1
    have hd := registerRun.dec (B := B) (W := W) (M := M) (S := S) rC (upd (f i) rX (Ex.eval (f i)
      (.div (.reg rX) (.const 2))))
    have hev : Ex.eval (f i) (.div (.reg rX) (.const 2)) = x rE / 2 ^ (i + 1) := by
      simp only [Ex.eval]
      rw [hfX, pow_succ, Nat.div_div_eq_div_mul]
    refine registerRun.seq ha (Ex.RunR_of_eq hd ?_)
    funext j
    rw [hev]
    simp only [f, Function.update_apply]
    split_ifs <;> simp_all
    omega
  have hw := countedWhile_run (B := B) (W := W) (M := M) (S := S) (r := rC) (x rP) f
    (by simp [f]) (fun i hi => by rw [hfC]; omega) hs
  refine registerRun.seq h1 (Ex.RunR_of_eq hw ?_)
  funext j
  simp only [f, Function.update_apply]
  split_ifs <;> simp_all

/-- `Y := 2 ^ P`, destroying the counter `C`. -/
def pow2Cmd (E : Env R) (rP rY rC : Fin R) : RMCmd R S :=
  .seq (asgCmd E [(rY, .const 1), (rC, .reg rP)])
    (.whileNZ rC (.seq (assign E rY (.mul (.reg rY) (.const 2))) (.dec rC)))

theorem pow2_run (E : Env R) (rP rY rC : Fin R)
    (pP : E.Plain rP) (pY : E.Plain rY) (pC : E.Plain rC)
    (hYP : rY ≠ rP) (hYC : rY ≠ rC) (_hCP : rC ≠ rP)
    (hD : 4 ≤ E.D) (x : Fin R → ℕ) (hc : Ex.Clean E 0 x) (hW : 2 ^ x rP ≤ W) :
    registerRun B W M (pow2Cmd E rP rY rC : RMCmd R S) x (upd (upd x rY (2 ^ x rP)) rC 0) := by
  let f : ℕ → Fin R → ℕ := fun i => upd (upd x rY (2 ^ i)) rC (x rP - i)
  have hPW : x rP < 2 ^ x rP := Nat.lt_two_pow_self
  have hg := asgGood_two E rY rC (.const 1) (.reg rP) (fun r hr => by simp [Ex.regs] at hr)
    (regsOk_reg E pP) pY pC (by simp [Ex.dep]; omega) (by simp [Ex.dep]; omega)
  have hk : asgOk W [(rY, (.const 1 : Ex R)), (rC, .reg rP)] x := by
    have : 1 ≤ 2 ^ x rP := Nat.one_le_two_pow
    simp [asgOk, Ex.ok, Ex.eval, hYP.symm]
    omega
  have h1 := asg_run (B := B) (M := M) (S := S) E _ x hg hc hk
  have hf0 : asgRun [(rY, (.const 1 : Ex R)), (rC, .reg rP)] x = f 0 := by
    funext j
    simp only [asgRun, Ex.eval, f, Function.update_apply]
    split_ifs <;> simp_all
  rw [hf0] at h1
  have hcl : ∀ i, Ex.Clean E 0 (f i) := fun i =>
    Clean.upd_other (Clean.upd_other hc pY.1 pY.2.1 pY.2.2 _) pC.1 pC.2.1 pC.2.2 _
  have hfY : ∀ i, f i rY = 2 ^ i := fun i => by
    simp only [f, Function.update_apply]
    split_ifs <;> simp_all
  have hfC : ∀ i, f i rC = x rP - i := fun i => by simp [f]
  have hs : ∀ i < x rP, registerRun B W M (.seq (assign E rY (.mul (.reg rY) (.const 2))) (.dec rC) :
      RMCmd R S) (f i) (f (i + 1)) := by
    intro i hi
    have hle : 2 ^ (i + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hW
    have hok : Ex.ok W (f i) (.mul (.reg rY) (.const 2)) := by
      refine ⟨?_, ?_, ?_⟩
      · show f i rY ≤ W
        rw [hfY]
        have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · show 2 ≤ W
        have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · show f i rY * 2 ≤ W
        rw [hfY, ← pow_succ]
        exact hle
    have ha := assign_run (B := B) (W := W) (M := M) (S := S) E rY (.mul (.reg rY) (.const 2))
      (f i) (by
        intro r' hr'
        simp [Ex.regs] at hr'
        subst hr'
        exact pY) hok (hcl i) (by simp [Ex.dep]; omega) pY.1
    have hd := registerRun.dec (B := B) (W := W) (M := M) (S := S) rC (upd (f i) rY (Ex.eval (f i)
      (.mul (.reg rY) (.const 2))))
    have hev : Ex.eval (f i) (.mul (.reg rY) (.const 2)) = 2 ^ (i + 1) := by
      simp only [Ex.eval]
      rw [hfY, pow_succ]
    refine registerRun.seq ha (Ex.RunR_of_eq hd ?_)
    funext j
    rw [hev]
    simp only [f, Function.update_apply]
    split_ifs <;> simp_all
    omega
  have hw := countedWhile_run (B := B) (W := W) (M := M) (S := S) (r := rC) (x rP) f
    (by simp [f]) (fun i hi => by rw [hfC]; omega) hs
  refine registerRun.seq h1 (Ex.RunR_of_eq hw ?_)
  funext j
  simp only [f, Function.update_apply]
  split_ifs <;> simp_all

end Agafonov.Holzer
