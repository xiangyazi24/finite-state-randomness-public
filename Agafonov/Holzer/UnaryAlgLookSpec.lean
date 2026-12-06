module
public import Agafonov.Holzer.UnaryAlgLook
@[expose] public section

/-!
# The lookup program computes `Diag.codeAct` (Theorem 17, register layer)

`lkF_spec`: the register file `lkF a` after the lookup program holds the defined flag, the
destination and the moves of `Diag.codeAct (n + 1) e s v`.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

local notation "upd" => Function.update

variable {n : ℕ}

theorem lk1_q (a : LkG n) : lk1 a (rQ n) = a.1 (rQ n) := by
  simp (disch := omega) [lk1, Function.update_apply, rg_eq_iff]

theorem lk1_s (a : LkG n) : lk1 a (rS n) = a.1 (rS n) := by
  simp (disch := omega) [lk1, Function.update_apply, rg_eq_iff]

theorem lk3_X (a : LkG n) : lk3 a (rX n) = a.1 (rE0 n) / 2 ^ Ex.eval a.1 (posE n) := by
  simp (disch := omega) [lk3, lk2, lk1, Function.update_apply, rg_eq_iff]

theorem lk3_Lt (a : LkG n) : lk3 a (rLt n) = Ex.eval (lk1 a) (ltE n) := by
  simp (disch := omega) [lk3, lk2, Function.update_apply, rg_eq_iff]

theorem lk4_def (a : LkG n) : lk4 a (rDef n) = lk3 a (rX n) % 2 * lk3 a (rLt n) := by
  simp [lk4, Ex.eval, defE]

theorem lk4_X (a : LkG n) : lk4 a (rX n) = lk3 a (rX n) := by
  simp (disch := omega) [lk4, Function.update_apply, rg_eq_iff]

theorem lk4_Q (a : LkG n) : lk4 a (rQ n) = a.1 (rQ n) := by
  simp (disch := omega) [lk4, lk3, lk2, lk1, Function.update_apply, rg_eq_iff]

theorem lk5_X (a : LkG n) : lk5 a (rX n) = lk3 a (rX n) / 2 := by
  simp [lk5, Ex.eval, halfE, lk4_X]

theorem lk5_Q (a : LkG n) : lk5 a (rQ n) = a.1 (rQ n) := by
  simp (disch := omega) [lk5, lk4_Q, Function.update_apply, rg_eq_iff]

theorem lk6_X (a : LkG n) : lk6 a (rX n) = lk5 a (rX n) := by
  simp (disch := omega) [lk6, Function.update_apply, rg_eq_iff]

theorem lk6_P2 (a : LkG n) : lk6 a (rP2 n) = 2 ^ a.1 (rQ n) := by
  simp (disch := omega) [lk6, lk5_Q, Function.update_apply, rg_eq_iff]

theorem lk6_Q (a : LkG n) : lk6 a (rQ n) = a.1 (rQ n) := by
  simp (disch := omega) [lk6, lk5_Q, Function.update_apply, rg_eq_iff]

theorem lk7_dst (a : LkG n) : lk7 a (rDst n) = lk5 a (rX n) % 2 ^ a.1 (rQ n) % a.1 (rQ n) := by
  simp [lk7, Ex.eval, dstE, lk6_X, lk6_P2, lk6_Q]

theorem lk7_X (a : LkG n) : lk7 a (rX n) = lk5 a (rX n) := by
  simp (disch := omega) [lk7, lk6_X, Function.update_apply, rg_eq_iff]

theorem lk7_P2 (a : LkG n) : lk7 a (rP2 n) = 2 ^ a.1 (rQ n) := by
  simp (disch := omega) [lk7, lk6_P2, Function.update_apply, rg_eq_iff]

theorem lk8_X (a : LkG n) : lk8 a (rX n) = lk5 a (rX n) / 2 ^ a.1 (rQ n) := by
  simp [lk8, Ex.eval, divP2E, lk7_X, lk7_P2]

theorem lk8_def (a : LkG n) : lk8 a (rDef n) = lk4 a (rDef n) := by
  simp (disch := omega) [lk8, lk7, lk6, lk5, Function.update_apply, rg_eq_iff]

theorem lk8_dst (a : LkG n) : lk8 a (rDst n) = lk7 a (rDst n) := by
  simp (disch := omega) [lk8, Function.update_apply, rg_eq_iff]

theorem lkG_other (a : LkG n) :
    ∀ m, m ≤ n + 1 → ∀ i, i < 80 → i ≠ 25 → lkG m a (rg n i) = lk8 a (rg n i) := by
  intro m
  induction m with
  | zero => intro _ i _ _; rw [lkG_zero]
  | succ m ih =>
    intro hm i hi h25
    rw [lkG_succ]
    simp only [mvStep]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)),
      Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    exact ih (by omega) i hi h25

theorem lkG_X (a : LkG n) :
    ∀ m, m ≤ n + 1 → lkG m a (rX n) = lk8 a (rX n) / 4 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [lkG_zero]
  | succ m ih =>
    intro hm
    rw [lkG_succ]
    simp only [mvStep, Function.update_self]
    rw [ih (by omega), Nat.div_div_eq_div_mul, pow_succ]

theorem lkG_mv (a : LkG n) :
    ∀ m, m ≤ n + 1 → ∀ h, h < m → lkG m a (rMv n h) = lk8 a (rX n) / 4 ^ h % 4 % 3 := by
  intro m
  induction m with
  | zero => intro _ h hh; omega
  | succ m ih =>
    intro hm h hh
    rw [lkG_succ]
    simp only [mvStep]
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
    by_cases hmh : h = m
    · subst hmh
      rw [Function.update_self, lkG_X a h (by omega)]
    · rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
      exact ih (by omega) h (by omega)

theorem pos_eval (a : LkG n) (e s : ℕ) (v : Fin (n + 1) → Fin 3)
    (hq : a.1 (rQ n) = codeQ e) (hs : a.1 (rS n) = s) (hv : a.1 (rV n) = viewIdx v) :
    Ex.eval a.1 (posE n) = rowPos (n + 1) (codeQ e) s (viewIdx v) := by
  simp only [Ex.eval, posE, rowPos, rowW, hq, hs, hv]
  rw [show codeQ e + (1 + 2 * (n + 1)) = 1 + codeQ e + 2 * (n + 1) by omega]

theorem lkF_spec (a : LkG n) (e s : ℕ) (v : Fin (n + 1) → Fin 3)
    (he : a.1 (rE0 n) = e) (hq : a.1 (rQ n) = codeQ e) (hs : a.1 (rS n) = s)
    (hv : a.1 (rV n) = viewIdx v) (_hqpos : 0 < codeQ e) :
    (codeAct (n + 1) e s v = none ∧ lkF a (rDef n) = 0) ∨
    (∃ s' mv, codeAct (n + 1) e s v = some (s', mv) ∧ lkF a (rDef n) = 1 ∧
      lkF a (rDst n) = s' ∧ ∀ h : Fin (n + 1), lkF a (rMv n h) = (mv h).val) := by
  have hP := pos_eval a e s v hq hs hv
  have hdef : lkF a (rDef n) = lk3 a (rX n) % 2 * lk3 a (rLt n) := by
    unfold lkF
    rw [lkG_other a (n + 1) le_rfl 8 (by omega) (by omega)]
    have := lk8_def a
    have h2 : lk8 a (rg n 8) = lk4 a (rg n 8) := this
    rw [h2]
    exact lk4_def a
  have hlt : lk3 a (rLt n) = if s < codeQ e then 1 else 0 := by
    rw [lk3_Lt]
    simp only [Ex.eval, ltE, lk1_q, lk1_s, hq, hs]
    split_ifs <;> omega
  have hX3 : lk3 a (rX n) = e / 2 ^ rowPos (n + 1) (codeQ e) s (viewIdx v) := by
    rw [lk3_X, he, hP]
  have hbit : lk3 a (rX n) % 2 = bitN e (rowPos (n + 1) (codeQ e) s (viewIdx v)) := by
    rw [hX3]; rfl
  unfold codeAct
  by_cases hc : s < codeQ e ∧ bitN e (rowPos (n + 1) (codeQ e) s (viewIdx v)) = 1
  · right
    rw [ite_eq_left hc]
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · rw [hdef, hlt, hbit, ite_eq_left hc.1, hc.2]
    · unfold lkF
      rw [lkG_other a (n + 1) le_rfl 9 (by omega) (by omega)]
      have h1 : lk8 a (rg n 9) = lk7 a (rg n 9) := lk8_dst a
      rw [h1]
      show lk7 a (rDst n) = _
      rw [lk7_dst, lk5_X, hX3, hq, Nat.div_div_eq_div_mul, ← pow_succ]
    · intro h
      unfold lkF
      have hh : h.val ≤ n := by have := h.isLt; omega
      rw [lkG_mv a (n + 1) le_rfl h.val (by omega)]
      rw [lk8_X, lk5_X, hX3, hq]
      show _ = e / 2 ^ (rowPos (n + 1) (codeQ e) s (viewIdx v) + 1 + codeQ e + 2 * h.val) % 4 % 3
      have key : ∀ P : ℕ, e / 2 ^ P / 2 / 2 ^ codeQ e / 4 ^ h.val =
          e / 2 ^ (P + 1 + codeQ e + 2 * h.val) := by
        intro P
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        congr 1
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        simp only [pow_add, pow_succ]
        ring
      rw [key]
  · left
    rw [ite_eq_right hc]
    refine ⟨rfl, ?_⟩
    rw [hdef, hlt]
    by_cases hs' : s < codeQ e
    · rw [ite_eq_left hs']
      have : bitN e (rowPos (n + 1) (codeQ e) s (viewIdx v)) ≠ 1 := fun h => hc ⟨hs', h⟩
      have h2 : lk3 a (rX n) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    · rw [ite_eq_right hs']; simp

end Agafonov.Holzer.Alg
