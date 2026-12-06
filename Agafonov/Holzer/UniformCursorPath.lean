module
public import Agafonov.Holzer.UniformCursorNum
@[expose] public section

/-!
# The heap-address decoder as an arithmetic iteration

Holzer (2002), Theorem 8. The cursor at a heap address is obtained by scanning
the address bits from the most significant one. The scan keeps the cursor
description and a power of two that marks the next bit, and its number of steps
may exceed the address length, because a finished scan is stationary.
-/

namespace Agafonov.Holzer

noncomputable section

/-- One doubling step towards the largest power of two below `p`. -/
def doubleStep (p P : ℕ) : ℕ := if 2 * P ≤ p then 2 * P else P

/-- The largest power of two not exceeding `p`, by repeated doubling. -/
def pow2floor (p : ℕ) : ℕ := (doubleStep p)^[p] 1

theorem doubleStep_iter {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    (doubleStep p)^[i] 1 = 2 ^ min i (Nat.log 2 p) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold doubleStep
      by_cases hi : i < Nat.log 2 p
      · have hm : min i (Nat.log 2 p) = i := Nat.min_eq_left hi.le
        have h1 : 2 * 2 ^ min i (Nat.log 2 p) ≤ p := by
          rw [hm, ← pow_succ']
          exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mp hi
        rw [ite_eq_left h1, show min (i + 1) (Nat.log 2 p) = min i (Nat.log 2 p) + 1 by omega,
          pow_succ']
      · have hm : min i (Nat.log 2 p) = Nat.log 2 p := Nat.min_eq_right (by omega)
        have h1 : ¬ 2 * 2 ^ min i (Nat.log 2 p) ≤ p := by
          rw [hm, ← pow_succ']
          intro h
          have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h
          omega
        rw [ite_eq_right h1, show min (i + 1) (Nat.log 2 p) = min i (Nat.log 2 p) by omega]

theorem pow2floor_eq {p : ℕ} (hp : 1 ≤ p) : pow2floor p = 2 ^ Nat.log 2 p := by
  unfold pow2floor
  rw [doubleStep_iter hp, Nat.min_eq_right (Nat.log_le_self 2 p)]

/-- One step of the address scan. -/
def pathStep (E : CurEnv) (p : ℕ) (st : CurN × ℕ) : CurN × ℕ :=
  if 2 ≤ st.2 then (childN E st.1 (p / (st.2 / 2) % 2), st.2 / 2) else st

/-- The state of the address scan after `i` steps. -/
def pathRun (E : CurEnv) (p i : ℕ) : CurN × ℕ :=
  (pathStep E p)^[i] (⟨6, 0, 0, 0, 0, 0, 0⟩, pow2floor p)

theorem curMatchO_bind (S : CWStreamSpec) (n : ℕ) (E : CurEnv) (hE : CurEnvOk S n E)
    (o : Option (CWFormulaCursor S.b n)) (x : CurN) (hx : CurMatchO o x) (bit : Bool) :
    CurMatchO (o.bind (fun v => cwCursorChild S n v bit)) (childN E x bit.toNat) := by
  cases o with
  | none =>
      have hk : x.kd = 10 := hx
      have e : childN E x bit.toNat = absentN := by simp [childN, hk]
      rw [e]
      exact (rfl : absentN.kd = 10)
  | some c => exact curMatch_child S n E hE c x hx bit

theorem pathRun_inv (S : CWStreamSpec) (n : ℕ) (E : CurEnv) (hE : CurEnvOk S n E)
    (p : ℕ) (hp : 1 ≤ p) (i : ℕ) (hi : i ≤ Nat.log 2 p) :
    (pathRun E p i).2 = 2 ^ (Nat.log 2 p - i) ∧
      CurMatchO (cwCursorAt S n (p / 2 ^ (Nat.log 2 p - i))) (pathRun E p i).1 := by
  induction i with
  | zero =>
      have h0 : pathRun E p 0 = (⟨6, 0, 0, 0, 0, 0, 0⟩, 2 ^ Nat.log 2 p) := by
        simp [pathRun, pow2floor_eq hp]
      have hq : p / 2 ^ (Nat.log 2 p - 0) = 1 := by
        rw [Nat.sub_zero]
        apply Nat.div_eq_of_lt_le
        · rw [Nat.one_mul]
          exact Nat.pow_log_le_self 2 (by omega)
        · rw [show (1 + 1) * 2 ^ Nat.log 2 p = 2 ^ (Nat.log 2 p + 1) by ring]
          exact Nat.lt_pow_succ_log_self (by norm_num) p
      refine ⟨by rw [h0]; simp, ?_⟩
      rw [hq, h0]
      have hr : cwCursorAt S n 1 = some (CWFormulaCursor.topChain (cwSlots S.b)) := by
        simp [cwCursorAt, cwHeapPath]
      rw [hr]
      exact ⟨rfl, List.drop_zero.symm⟩
  | succ i ih =>
      obtain ⟨hP, hM⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, Nat.log 2 p - i = m + 1 := ⟨Nat.log 2 p - (i + 1), by omega⟩
      have hm' : Nat.log 2 p - (i + 1) = m := by omega
      rw [hm] at hP hM
      have h2 : 2 ≤ (pathRun E p i).2 := by
        rw [hP, pow_succ]
        have := Nat.one_le_two_pow (n := m)
        omega
      have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      have hrun : pathRun E p (i + 1) = pathStep E p (pathRun E p i) := by
        unfold pathRun
        exact Function.iterate_succ_apply' _ _ _
      have hrun2 : pathRun E p (i + 1) =
          (childN E (pathRun E p i).1 (p / 2 ^ m % 2), 2 ^ m) := by
        rw [hrun]
        unfold pathStep
        rw [ite_eq_left h2, hP, hdiv]
      rw [hrun2, hm']
      refine ⟨rfl, ?_⟩
      have hge : 2 ≤ p / 2 ^ m := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have h1 : 2 ^ (m + 1) ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
        rw [pow_succ] at h1
        omega
      have hdivdiv : p / 2 ^ m / 2 = p / 2 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hbt : (decide (p / 2 ^ m % 2 = 1)).toNat = p / 2 ^ m % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ m) with h | h <;> simp [h]
      have key := curMatchO_bind S n E hE _ _ hM (decide (p / 2 ^ m % 2 = 1))
      rw [hbt] at key
      show CurMatchO (cwCursorAt S n (p / 2 ^ m)) _
      rw [cwCursorAt_step S n (p / 2 ^ m) hge, hdivdiv]
      exact key

theorem pathRun_stable (E : CurEnv) (p : ℕ) (hp : 1 ≤ p) (S : CWStreamSpec) (n : ℕ)
    (hE : CurEnvOk S n E) (j : ℕ) :
    pathRun E p (Nat.log 2 p + j) = pathRun E p (Nat.log 2 p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hrun : pathRun E p (Nat.log 2 p + (j + 1)) = pathStep E p (pathRun E p (Nat.log 2 p + j)) := by
        unfold pathRun
        exact Function.iterate_succ_apply' _ _ _
      rw [hrun, ih]
      have h1 := (pathRun_inv S n E hE p hp (Nat.log 2 p) le_rfl).1
      rw [Nat.sub_self, pow_zero] at h1
      unfold pathStep
      rw [ite_eq_right (by omega)]

theorem cursorAt_iter (S : CWStreamSpec) (n : ℕ) (E : CurEnv) (hE : CurEnvOk S n E)
    (p : ℕ) (hp : 1 ≤ p) :
    CurMatchO (cwCursorAt S n p) (pathRun E p p).1 := by
  have hle : Nat.log 2 p ≤ p := Nat.log_le_self 2 p
  have hst := pathRun_stable E p hp S n hE (p - Nat.log 2 p)
  rw [show Nat.log 2 p + (p - Nat.log 2 p) = p by omega] at hst
  rw [hst]
  have := (pathRun_inv S n E hE p hp (Nat.log 2 p) le_rfl).2
  rwa [Nat.sub_self, pow_zero, Nat.div_one] at this

/-- The label of the decoder, from the arithmetic address scan. -/
theorem formulaLabel_numeric (S : CWStreamSpec) (n : ℕ) (E : CurEnv) (hE : CurEnvOk S n E)
    (p : ℕ) :
    cwStreamFormulaLabel S n p = if p = 0 then 0 else labelN S.b (pathRun E p p).1 := by
  by_cases hz : p = 0
  · subst hz
    simp [cwStreamFormulaLabel, cwCursorAt]
  · rw [ite_eq_right hz]
    have h := cursorAt_iter S n E hE p (by omega)
    unfold cwStreamFormulaLabel
    cases hc : cwCursorAt S n p with
    | none =>
        rw [hc] at h
        have hk : (pathRun E p p).1.kd = 10 := h
        simp [labelN, hk]
    | some c =>
        rw [hc] at h
        exact (curMatch_label S n c _ h).symm

end

end Agafonov.Holzer
