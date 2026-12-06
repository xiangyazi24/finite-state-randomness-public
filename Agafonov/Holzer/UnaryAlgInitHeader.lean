module
public import Agafonov.Holzer.UnaryAlgInitState
@[expose] public section

/-!
# Decode the unary diagonal code and its table header

For Holzer's Theorem 17 the code is the odd part of the width. The first loop
removes factors of two. The second counts consecutive low one bits after
discarding the least significant bit of the code.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n B W M : ℕ}

def evenFlag (r : Fin (Rn n)) : Ex (Rn n) :=
  .sub (.const 1) (.mod (.reg r) (.const 2))

def oddFlag (r : Fin (Rn n)) : Ex (Rn n) :=
  .mod (.reg r) (.const 2)

def halve (r : Fin (Rn n)) : Ex (Rn n) :=
  .div (.reg r) (.const 2)

private theorem headerAssign {w e q x f : ℕ} {d : Fin (Rn n)}
    {expr : Ex (Rn n)} (hd : (registerEnv n).Plain d)
    (hregs : (registerEnv n).RegsOk expr) (hdep : expr.dep ≤ 12)
    (hok : Ex.ok W (headerRegs n w e q x f) expr) :
    registerRun B W M (assign (registerEnv n) d expr : RMCmd (Rn n) n)
      (headerRegs n w e q x f)
      (Function.update (headerRegs n w e q x f) d (expr.eval (headerRegs n w e q x f))) :=
  assign_run _ _ _ _ hregs hok (headerRegs_clean ..) hdep hd.1

private theorem copyWidth_run (w : ℕ) (hw : w ≤ W) :
    registerRun B W M (assign (registerEnv n) (rE0 n) (.reg (rWd n)) : RMCmd (Rn n) n)
      (headerRegs n w 0 0 0 0) (headerRegs n w w 0 0 0) := by
  simpa only [Ex.eval, headerRegs_width, headerRegs_update_code] using
    (headerAssign (B := B) (M := M) (w := w) (e := 0) (q := 0) (x := 0) (f := 0)
      (d := rE0 n) (expr := .reg (rWd n)) (plain_lt (by omega))
      (regsOk_reg _ (plain_lt (by omega))) (by simp [Ex.dep])
      (by simpa only [Ex.ok, headerRegs_width] using hw))

private theorem evenFlag_run (w e f : ℕ) (hW : 2 ≤ W) (he : e ≤ W) :
    registerRun B W M (assign (registerEnv n) (rV n) (evenFlag (rE0 n)) : RMCmd (Rn n) n)
      (headerRegs n w e 0 0 f) (headerRegs n w e 0 0 (1 - e % 2)) := by
  have h := headerAssign (B := B) (W := W) (M := M) (w := w) (e := e) (q := 0) (x := 0)
    (f := f) (d := rV n) (expr := evenFlag (rE0 n)) (plain_lt (by omega))
    (by simpa [Env.RegsOk, evenFlag, Ex.regs] using
      (plain_lt (n := n) (i := 4) (by omega)))
    (by simp [evenFlag, Ex.dep]) (by
      simp only [evenFlag, Ex.ok, Ex.eval, headerRegs_code]
      omega)
  simpa only [evenFlag, Ex.eval, headerRegs_code, headerRegs_update_flag] using h

private theorem halveCode_run (w e f : ℕ) (hW : 2 ≤ W) (he : e ≤ W) :
    registerRun B W M (assign (registerEnv n) (rE0 n) (halve (rE0 n)) : RMCmd (Rn n) n)
      (headerRegs n w e 0 0 f) (headerRegs n w (e / 2) 0 0 f) := by
  have h := headerAssign (B := B) (W := W) (M := M) (w := w) (e := e) (q := 0) (x := 0)
    (f := f) (d := rE0 n) (expr := halve (rE0 n)) (plain_lt (by omega))
    (by simpa [Env.RegsOk, halve, Ex.regs] using
      (plain_lt (n := n) (i := 4) (by omega))) (by simp [halve, Ex.dep]) (by
      simp only [halve, Ex.ok, Ex.eval, headerRegs_code]
      omega)
  simpa only [halve, Ex.eval, headerRegs_code, headerRegs_update_code] using h

def oddLoop (n : ℕ) : RMCmd (Rn n) n :=
  .whileNZ (rV n) (.seq (assign (registerEnv n) (rE0 n) (halve (rE0 n)))
    (assign (registerEnv n) (rV n) (evenFlag (rE0 n))))

private theorem oddLoop_run (w v : ℕ) (hW : 2 ≤ W) (hv : 0 < v) (hcap : v ≤ W) :
    ∃ e j, Odd e ∧ v = e * 2 ^ j ∧
      registerRun B W M (oddLoop n) (headerRegs n w v 0 0 (1 - v % 2))
        (headerRegs n w e 0 0 0) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases ho : v % 2 = 1
    · refine ⟨v, 0, ⟨v / 2, by omega⟩, by simp, ?_⟩
      simpa only [ho, Nat.sub_self, oddLoop] using
        (registerRun.while_done (B := B) (W := W) (M := M) (S := n)
          (r := rV n) (c := .seq (assign (registerEnv n) (rE0 n) (halve (rE0 n)))
            (assign (registerEnv n) (rV n) (evenFlag (rE0 n))))
          (x := headerRegs n w v 0 0 0) (by simp))
    · obtain ⟨e, j, hodd, hj, hrun⟩ :=
        ih (v / 2) (by omega) (by omega) (by omega)
      refine ⟨e, j + 1, hodd, ?_, ?_⟩
      · rw [pow_succ, ← Nat.mul_assoc, ← hj]
        omega
      · exact registerRun.while_step (by simp; omega)
          (registerRun.seq (halveCode_run w v _ hW hcap)
            (evenFlag_run w (v / 2) _ hW (by omega))) hrun

private theorem initialBits_run (w e : ℕ) (hW : 2 ≤ W) (he : e ≤ W) :
    registerRun B W M (assign (registerEnv n) (rX n) (halve (rE0 n)) : RMCmd (Rn n) n)
      (headerRegs n w e 0 0 0) (headerRegs n w e 0 (e / 2) 0) := by
  have h := headerAssign (B := B) (W := W) (M := M) (w := w) (e := e) (q := 0) (x := 0)
    (f := 0) (d := rX n) (expr := halve (rE0 n)) (plain_ge (by omega) (by omega))
    (by simpa [Env.RegsOk, halve, Ex.regs] using
      (plain_lt (n := n) (i := 4) (by omega))) (by simp [halve, Ex.dep]) (by
      simp only [halve, Ex.ok, Ex.eval, headerRegs_code]
      omega)
  simpa only [halve, Ex.eval, headerRegs_code, headerRegs_update_bits] using h

private theorem halveBits_run (w e q x f : ℕ) (hW : 2 ≤ W) (hx : x ≤ W) :
    registerRun B W M (assign (registerEnv n) (rX n) (halve (rX n)) : RMCmd (Rn n) n)
      (headerRegs n w e q x f) (headerRegs n w e q (x / 2) f) := by
  have h := headerAssign (B := B) (W := W) (M := M) (w := w) (e := e) (q := q) (x := x)
    (f := f) (d := rX n) (expr := halve (rX n)) (plain_ge (by omega) (by omega))
    (by simpa [Env.RegsOk, halve, Ex.regs] using
      (plain_ge (n := n) (i := 25) (by omega) (by omega))) (by simp [halve, Ex.dep]) (by
      simp only [halve, Ex.ok, Ex.eval, headerRegs_bits]
      omega)
  simpa only [halve, Ex.eval, headerRegs_bits, headerRegs_update_bits] using h

private theorem oddFlag_run (w e q x f : ℕ) (hW : 2 ≤ W) (hx : x ≤ W) :
    registerRun B W M (assign (registerEnv n) (rV n) (oddFlag (rX n)) : RMCmd (Rn n) n)
      (headerRegs n w e q x f) (headerRegs n w e q x (x % 2)) := by
  have h := headerAssign (B := B) (W := W) (M := M) (w := w) (e := e) (q := q) (x := x)
    (f := f) (d := rV n) (expr := oddFlag (rX n)) (plain_lt (by omega))
    (by simpa [Env.RegsOk, oddFlag, Ex.regs] using
      (plain_ge (n := n) (i := 25) (by omega) (by omega))) (by simp [oddFlag, Ex.dep]) (by
      simp only [oddFlag, Ex.ok, Ex.eval, headerRegs_bits]
      omega)
  simpa only [oddFlag, Ex.eval, headerRegs_bits, headerRegs_update_flag] using h

def countBody (n : ℕ) : RMCmd (Rn n) n :=
  .seq (.inc (rQ n)) (.seq (assign (registerEnv n) (rX n) (halve (rX n)))
    (assign (registerEnv n) (rV n) (oddFlag (rX n))))

private theorem countLoop_run (w e x q : ℕ) (hW : 2 ≤ W) (hx : x ≤ W)
    (hq : q + ones x ≤ W) :
    ∃ y, registerRun B W M (.whileNZ (rV n) (countBody n))
      (headerRegs n w e q x (x % 2)) (headerRegs n w e (q + ones x) y 0) := by
  induction x using Nat.strong_induction_on generalizing q with
  | _ x ih =>
    by_cases ho : x % 2 = 1
    · have hs : ones x = ones (x / 2) + 1 := by rw [ones, dite_eq_left ho]
      have hlt : q < W := by omega
      have hinc : registerRun B W M (.inc (rQ n) : RMCmd (Rn n) n)
          (headerRegs n w e q x (x % 2)) (headerRegs n w e (q + 1) x (x % 2)) := by
        simpa only [headerRegs_count, headerRegs_update_count] using
          (registerRun.inc (B := B) (W := W) (M := M) (S := n) (r := rQ n)
            (x := headerRegs n w e q x (x % 2)) (by simpa only [headerRegs_count] using hlt))
      obtain ⟨y, hy⟩ := ih (x / 2) (by omega) (q + 1) (by omega) (by omega)
      have heq : q + 1 + ones (x / 2) = q + ones x := by omega
      rw [heq] at hy
      exact ⟨y, registerRun.while_step (by simp [ho]) (registerRun.seq hinc
        (registerRun.seq (halveBits_run w e (q + 1) x _ hW hx)
          (oddFlag_run w e (q + 1) (x / 2) _ hW (by omega)))) hy⟩
    · have hzero : x % 2 = 0 := by omega
      have hs : ones x = 0 := by rw [ones, dite_eq_right ho]
      rw [hs, Nat.add_zero, hzero]
      exact ⟨x, registerRun.while_done (by simp)⟩

/-- Parse the positive width as an odd code and decode the number of states. -/
def headerCmd (n : ℕ) : RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (rE0 n) (.reg (rWd n))) <|
    .seq (assign (registerEnv n) (rV n) (evenFlag (rE0 n))) <|
    .seq (oddLoop n) <|
    .seq (assign (registerEnv n) (rX n) (halve (rE0 n))) <|
    .seq (assign (registerEnv n) (rV n) (oddFlag (rX n))) <|
    .seq (.whileNZ (rV n) (countBody n)) (clearRegister (rX n))

/-- The header decoder is total for every positive width that fits the register cap. -/
theorem headerCmd_run (w : ℕ) (hW : 2 ≤ W) (hw : 0 < w) (hcap : w ≤ W) :
    ∃ e j, Odd e ∧ w = e * 2 ^ j ∧ e ≤ w ∧
      registerRun B W M (headerCmd n) (widthSeed n w).reg (headerRegs n w e (codeQ e) 0 0) := by
  obtain ⟨e, j, he, hj, hloop⟩ := oddLoop_run (n := n) (B := B) (M := M) w w hW hw hcap
  have hew : e ≤ w := hj ▸ Nat.le_mul_of_pos_right e (Nat.two_pow_pos j)
  have heW := hew.trans hcap
  obtain ⟨y, hy⟩ := countLoop_run (n := n) (B := B) (M := M) w e (e / 2) 0 hW
    (by omega) (by rw [Nat.zero_add]; exact (codeQ_le_code e).trans heW)
  have hy' : registerRun B W M (.whileNZ (rV n) (countBody n))
      (headerRegs n w e 0 (e / 2) (e / 2 % 2)) (headerRegs n w e (codeQ e) y 0) := by
    simpa only [Nat.zero_add, codeQ] using hy
  have hclear : registerRun B W M (clearRegister (rX n) : RMCmd (Rn n) n)
      (headerRegs n w e (codeQ e) y 0) (headerRegs n w e (codeQ e) 0 0) := by
    simpa only [headerRegs_update_bits] using
      (clrR_run (B := B) (W := W) (M := M) (S := n) (rX n) (headerRegs n w e (codeQ e) y 0))
  refine ⟨e, j, he, hj, hew, ?_⟩
  rw [← headerRegs_seed]
  exact registerRun.seq (copyWidth_run w hcap) (registerRun.seq (evenFlag_run w w 0 hW hcap)
    (registerRun.seq hloop (registerRun.seq (initialBits_run w e hW heW)
      (registerRun.seq (oddFlag_run w e 0 (e / 2) 0 hW (by omega)) (registerRun.seq hy' hclear)))))


end Agafonov.Holzer.Alg
