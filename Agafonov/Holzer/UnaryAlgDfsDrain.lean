import Agafonov.Holzer.UnaryAlgDfsMoves
import Agafonov.Holzer.UnaryAlgTotalCode

/-!
# Register queries of the drained source table

This module implements the numbered reverse search used in Holzer’s Theorem 17.

A row query checks the original move's legality. When the source blocks at
an originally nonfinal state, the query directs the search into the drain.
-/

namespace Agafonov.Holzer.Alg.DfsRows

open Agafonov.Holzer Agafonov.Holzer.Alg Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

theorem branchLt_true {Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} (h : Ex.eval ρ a < Ex.eval ρ b) :
    RowCalc.eval Z (branchLt a b y z) ρ =
      RowCalc.eval Z y (upd ρ (test n) (Ex.eval ρ b - Ex.eval ρ a)) := by
  have h' : Ex.eval ρ b - Ex.eval ρ a ≠ 0 := by omega
  simp [branchLt, RowCalc.eval, Ex.eval, h']

theorem branchLt_false {Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} (h : Ex.eval ρ b ≤ Ex.eval ρ a) :
    RowCalc.eval Z (branchLt a b y z) ρ = RowCalc.eval Z z (upd ρ (test n) 0) := by
  simp [branchLt, RowCalc.eval, Ex.eval, Nat.sub_eq_zero_of_le h]

theorem branchLt_safe_true {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} (h : Ex.eval ρ a < Ex.eval ρ b)
    (ht : RowCalc.Safe W Z (.set (test n) (.sub b a)) ρ)
    (hy : RowCalc.Safe W Z y (upd ρ (test n) (Ex.eval ρ b - Ex.eval ρ a))) :
    RowCalc.Safe W Z (branchLt a b y z) ρ := by
  refine ⟨ht, ?_⟩
  have h' : Ex.eval ρ b - Ex.eval ρ a ≠ 0 := by omega
  simpa [RowCalc.Safe, RowCalc.eval, Ex.eval, h'] using hy

theorem branchLt_safe_false {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} (h : Ex.eval ρ b ≤ Ex.eval ρ a)
    (ht : RowCalc.Safe W Z (.set (test n) (.sub b a)) ρ)
    (hz : RowCalc.Safe W Z z (upd ρ (test n) 0)) :
    RowCalc.Safe W Z (branchLt a b y z) ρ := by
  refine ⟨ht, ?_⟩
  simpa [RowCalc.Safe, RowCalc.eval, Ex.eval, Nat.sub_eq_zero_of_le h] using hz

theorem branchEq_test {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    (ha : (envR n).RegsOk a) (hb : (envR n).RegsOk b)
    (hda : Ex.dep a ≤ 10) (hdb : Ex.dep b ≤ 10)
    (hka : Ex.ok W ρ a) (hkb : Ex.ok W ρ b) :
    RowCalc.Safe W Z (.set (test n) (Ex.neq a b)) ρ := by
  refine ⟨plain_ge (by omega) (by omega), ?_, ?_, ?_⟩
  · intro r hr
    simp only [Ex.neq, Ex.regs, List.mem_append] at hr
    rcases hr with (hr | hr) | (hr | hr)
    · exact ha r hr
    · exact hb r hr
    · exact hb r hr
    · exact ha r hr
  · simp only [Ex.neq, Ex.dep, envR, max_le_iff]
    omega
  · simp only [Ex.neq, Ex.ok, Ex.eval]
    have hA := Ex.eval_le hka
    have hB := Ex.eval_le hkb
    exact ⟨⟨hka, hkb⟩, ⟨hkb, hka⟩, by omega⟩

theorem branchEq_yes {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} (h : Ex.eval ρ a = Ex.eval ρ b)
    (ht : RowCalc.Safe W Z (.set (test n) (Ex.neq a b)) ρ)
    (hy : RowCalc.Safe W Z y (upd ρ (test n) 0)) :
    RowCalc.Safe W Z (branchEq a b y z) ρ ∧
      RowCalc.eval Z (branchEq a b y z) ρ = RowCalc.eval Z y (upd ρ (test n) 0) := by
  have h0 := (Ex.eval_neq ρ a b).2 h
  exact ⟨⟨ht, by simpa [RowCalc.Safe, RowCalc.eval, h0] using hy⟩,
    by simp [branchEq, RowCalc.eval, h0]⟩

theorem branchEq_no {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} (h : Ex.eval ρ a ≠ Ex.eval ρ b)
    (ht : RowCalc.Safe W Z (.set (test n) (Ex.neq a b)) ρ)
    (hz : RowCalc.Safe W Z z (upd ρ (test n) (Ex.eval ρ (Ex.neq a b)))) :
    RowCalc.Safe W Z (branchEq a b y z) ρ ∧
      RowCalc.eval Z (branchEq a b y z) ρ =
        RowCalc.eval Z z (upd ρ (test n) (Ex.eval ρ (Ex.neq a b))) := by
  have hn : Ex.eval ρ (Ex.neq a b) ≠ 0 := fun h0 => h ((Ex.eval_neq ρ a b).1 h0)
  exact ⟨⟨ht, by simpa [RowCalc.Safe, RowCalc.eval, hn] using hz⟩,
    by simp [branchEq, RowCalc.eval, hn]⟩

theorem tryDrain_spec {W Z e s : ℕ} (ρ : Fin (Rn n) → ℕ)
    (he : ρ (rE0 n) = e) (hq : ρ (rQ n) = codeQ e) (hs : ρ (rS n) = s)
    (hW : 2 ≤ W) (heW : e ≤ W) (hpos : codeQ e + 2 + s ≤ W) :
    RowCalc.Safe W Z tryDrain ρ ∧ RowResult n
      (if bitN e (codeQ e + 2 + s) = 0 then some (codeQ e, fun _ => 1) else none)
      (RowCalc.eval Z tryDrain ρ) := by
  let p := codeQ e + 2 + s
  let ρ₁ := upd ρ (rPos n) p
  let ρ₂ := RowCalc.shiftRegs ρ₁
  let b := bitN e p
  let ρ₃ := upd ρ₂ (test n) b
  have hq₁ : ρ₁ (rQ n) = codeQ e := by
    simpa (disch := omega) [ρ₁, Function.update_apply, rg_eq_iff] using hq
  have he₁ : ρ₁ (rE0 n) = e := by
    simpa (disch := omega) [ρ₁, Function.update_apply, rg_eq_iff] using he
  have hx₂ : ρ₂ (rX n) = e / 2 ^ p := by
    change upd (upd ρ₁ (rX n) (ρ₁ (rE0 n) / 2 ^ ρ₁ (rPos n))) (rC n) 0 (rX n) = _
    rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega) : rX n ≠ rC n),
      Function.update_self, he₁]
    rw [show ρ₁ (rPos n) = p from Function.update_self ..]
  have hq₃ : ρ₃ (rQ n) = codeQ e := by
    simpa (disch := omega) [ρ₃, ρ₂, RowCalc.shiftRegs, Function.update_apply, rg_eq_iff] using hq₁
  have hq₄ : upd ρ₃ (rDef n) 1 (rQ n) = codeQ e := by
    simpa (disch := omega) [Function.update_apply, rg_eq_iff] using hq₃
  have hposSafe : RowCalc.Safe W Z
      (.set (rPos n) (.add (.add (.reg (rQ n)) (.const 2)) (.reg (rS n)))) ρ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 4 ≤ 12; omega, ?_⟩
    · intro r hr
      change r ∈ [rQ n, rS n] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact plain_lt (by omega)
      · exact plain_lt (by omega)
    · simp only [Ex.ok, Ex.eval, hq, hs]
      omega
  have hbSafe : RowCalc.Safe W Z (.set (test n) (.mod (.reg (rX n)) (.const 2))) ρ₂ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 4 ≤ 12; omega, ?_⟩
    · intro r hr
      simp only [Ex.regs, List.append_nil, List.mem_singleton] at hr
      rw [hr]
      exact plain_ge (by omega) (by omega)
    · exact ⟨reg_eq_ok hx₂ ((Nat.div_le_self _ _).trans heW), hW, by change 0 < 2; omega⟩
  have hk : RowCalc.eval Z (.set (test n) (.mod (.reg (rX n)) (.const 2))) ρ₂ = ρ₃ := by
    simp only [RowCalc.eval, Ex.eval, hx₂, ρ₃, b, bitN]
  have htest : ρ₃ (test n) = b := Function.update_self ..
  have hfin : RowCalc.Safe W Z (.ifZ (test n) (emitRow (.reg (rQ n)) (constMoves 1)) absentRow) ρ₃ ∧
      RowResult n (if b = 0 then some (codeQ e, fun _ => 1) else none)
        (RowCalc.eval Z (.ifZ (test n) (emitRow (.reg (rQ n)) (constMoves 1)) absentRow) ρ₃) := by
    simp only [RowCalc.Safe, RowCalc.eval, htest]
    by_cases hb0 : b = 0
    · simp only [if_pos hb0]
      exact emitConst_spec ρ₃ (.reg (rQ n)) (codeQ e) 1 hW
        (regsOk_reg _ (plain_lt (by omega))) (by change 1 ≤ 12; omega)
        (reg_eq_ok hq₄ (by omega)) hq₄
    · simp only [if_neg hb0]
      exact absentRow_spec ρ₃
  have hpEval : RowCalc.eval Z
      (.set (rPos n) (.add (.add (.reg (rQ n)) (.const 2)) (.reg (rS n)))) ρ = ρ₁ := by
    simp only [RowCalc.eval, Ex.eval, hq, hs, ρ₁, p]
  refine ⟨⟨hposSafe, ?_⟩, ?_⟩
  · rw [hpEval]
    change 2 ≤ W ∧ RowCalc.Safe W Z
      (.seq (.set (test n) (.mod (.reg (rX n)) (.const 2)))
        (.ifZ (test n) (emitRow (.reg (rQ n)) (constMoves 1)) absentRow)) ρ₂
    exact ⟨hW, hbSafe, by rw [hk]; exact hfin.1⟩
  · unfold tryDrain
    rw [RowCalc.eval, hpEval]
    change RowResult n _ (RowCalc.eval Z
      (.seq (.set (test n) (.mod (.reg (rX n)) (.const 2)))
        (.ifZ (test n) (emitRow (.reg (rQ n)) (constMoves 1)) absentRow)) ρ₂)
    rw [RowCalc.eval, hk]
    exact hfin.2

theorem lookup_keeps_scalar {i : ℕ} (hi : i < 80)
    (hpos : i ≠ 24) (hlt : i ≠ 28) (hx : i ≠ 25) (hc : i ≠ 26)
    (hd : i ≠ 8) (hp2 : i ≠ 27) (hdst : i ≠ 9) :
    ¬ LookupWrites n (rg n i) := by
  intro h
  rcases h with h | h | h | h | h | h | h | ⟨j, hj, h⟩
  all_goals
    have he := rg_inj (by omega) (by omega) h
    omega

def DrainWrites (n : ℕ) (r : Fin (Rn n)) : Prop :=
  LookupWrites n r ∨ r = illegal n ∨ r = test n

theorem drain_keeps_scalar {i : ℕ} (hi : i < 80)
    (hpos : i ≠ 24) (hlt : i ≠ 28) (hx : i ≠ 25) (hc : i ≠ 26)
    (hd : i ≠ 8) (hp2 : i ≠ 27) (hdst : i ≠ 9) (hil : i ≠ 78) (ht : i ≠ 79) :
    ¬ DrainWrites n (rg n i) := by
  intro h
  rcases h with h | h | h
  · exact lookup_keeps_scalar hi hpos hlt hx hc hd hp2 hdst h
  · exact hil (rg_inj (by omega) (by omega) h)
  · exact ht (rg_inj (by omega) (by omega) h)

theorem checkMoves_frame (Z : ℕ) (ρ : Fin (Rn n) → ℕ) (v : Fin (Rn n))
    (m : ℕ → Ex (Rn n)) {r : Fin (Rn n)} (hr : r ≠ illegal n) :
    RowCalc.eval Z (checkMoves v m) ρ r = ρ r := by
  have hwith : RowCalc.Within (fun s => s = illegal n) (checkMoves v m) :=
    ⟨rfl, RowCalc.within_forRange _ _ (fun _ _ => rfl)⟩
  exact RowCalc.eval_preserves Z _ ρ (fun h => hr (hwith.writes h))

theorem drainMove_write {h : ℕ} (hh : h < n + 1) :
    DrainWrites n (rMv n h) := by
  apply Or.inl
  unfold LookupWrites
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hh, rfl⟩))))))

theorem drained_within (n : ℕ) : RowCalc.Within (DrainWrites n) (drainedRow (n := n)) := by
  have hb : DrainWrites n (test n) := Or.inr (Or.inr rfl)
  have hi : DrainWrites n (illegal n) := Or.inr (Or.inl rfl)
  have hd : DrainWrites n (rDef n) := Or.inl (by simp [LookupWrites])
  have hs : DrainWrites n (rDst n) := Or.inl (by simp [LookupWrites])
  have hp : DrainWrites n (rPos n) := Or.inl (by simp [LookupWrites])
  have hx : DrainWrites n (rX n) := Or.inl (by simp [LookupWrites])
  have hc : DrainWrites n (rC n) := Or.inl (by simp [LookupWrites])
  have hm (value : ℕ → Ex (Rn n)) : RowCalc.Within (DrainWrites n) (setMoves value) :=
    RowCalc.within_forRange _ _ (fun _ hh => drainMove_write hh)
  have htry : RowCalc.Within (DrainWrites n) tryDrain :=
    ⟨hp, ⟨hx, hc⟩, hb, ⟨hd, hs, hm _⟩, hd⟩
  exact ⟨hb, ⟨hd, hd, hs, hm _⟩, fun _ h => Or.inl h, htry,
    ⟨hi, RowCalc.within_forRange _ _ (fun _ _ => hi)⟩, trivial, htry⟩

theorem drained_frame (Z : ℕ) (ρ : Fin (Rn n) → ℕ) {r : Fin (Rn n)}
    (hr : ¬ DrainWrites n r) : RowCalc.eval Z drainedRow ρ r = ρ r :=
  RowCalc.eval_preserves Z _ ρ (fun h => hr ((drained_within n).writes h))

theorem flipEnterDrain {e s : ℕ} (hs : s < codeQ e) :
    enterDrain (flipFin (codeTab (n + 1) e)) s =
      if bitN e (codeQ e + 2 + s) = 0 then some (codeQ e, fun _ => 1) else none := by
  have hbit := Nat.mod_lt (e / 2 ^ (codeQ e + 2 + s)) (by decide : 0 < (2 : ℕ))
  change bitN e (codeQ e + 2 + s) < 2 at hbit
  by_cases h : bitN e (codeQ e + 2 + s) = 0
  · simp [enterDrain, flipFin, codeTab, hs, h]
  · have h' : bitN e (codeQ e + 2 + s) = 1 := by omega
    simp [enterDrain, flipFin, codeTab, hs, h']

theorem ordinaryMoves_ok {W : ℕ} {ρ : Fin (Rn n) → ℕ}
    (m : Fin (n + 1) → Fin 3) (hW : 2 ≤ W)
    (hm : ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val) :
    ∀ i : Fin (n + 1), (envR n).RegsOk (ordinaryMoves (n := n) i.val) ∧
      Ex.dep (ordinaryMoves (n := n) i.val) ≤ 4 ∧ Ex.ok W ρ (ordinaryMoves (n := n) i.val) ∧
      illegal n ∉ (ordinaryMoves (n := n) i.val).regs ∧ Ex.eval ρ (ordinaryMoves (n := n) i.val) = (m i).val := by
  intro i
  refine ⟨regsOk_reg _ (plain_ge (by have := i.isLt; omega) (by omega)),
    by change 1 ≤ 4; omega, ?_, ?_, hm i⟩
  · exact reg_eq_ok (hm i) ((Nat.le_of_lt_succ (m i).isLt).trans hW)
  · simp only [ordinaryMoves, Ex.regs, List.mem_singleton]
    exact (outputMove_ne i.isLt (by omega : 78 < 80)).symm

theorem sweepMoves_run {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (v : Fin (n + 1) → Fin 3)
    (hv : ρ (rV n) = viewIdx v) (hW : viewCount n ≤ W) :
    RowCalc.Safe W Z sweepMoves ρ ∧
      ∀ h : Fin (n + 1), RowCalc.eval Z sweepMoves ρ (rMv n h.val) =
        (if v h = 0 then (1 : Fin 3) else 0).val := by
  let value (h : ℕ) : Ex (Rn n) := .sub (.const 1) (trit h (.reg (rV n)))
  obtain ⟨hc, he⟩ := setMoves_spec (W := W) (Z := Z) value ρ
    (by
      intro j hj r hr i hi
      simp [value, trit, Ex.regs] at hr
      subst r
      exact (outputMove_ne (by omega) (by omega : 7 < 80)).symm)
    (by
      intro j hj
      have hp := (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hj.le).trans hW
      have hvW := (viewIdx_lt (n + 1) v).le.trans hW
      have hk : 3 ≤ W := (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
        (by omega : 1 ≤ n + 1)).trans hW
      refine ⟨?_, by change 5 ≤ 12; omega, ?_⟩
      · intro r hr
        simp [value, trit, Ex.regs] at hr
        subst r
        exact plain_lt (by omega)
      · simp only [value, trit, Ex.ok, Ex.eval, hv]
        exact ⟨by omega, ⟨⟨hvW, hp, Nat.pow_pos (by decide)⟩, hk, by decide⟩⟩)
  refine ⟨hc, fun h => (he h).trans ?_⟩
  simp only [value, trit, Ex.eval, hv, viewIdx_trit]
  split
  · rename_i hz
    rw [hz]
    rfl
  · rename_i hz
    have hp : 0 < (v h).val := Nat.pos_of_ne_zero (fun h0 => hz (Fin.ext h0))
    exact Nat.sub_eq_zero_of_le hp

/-- A drained-source query evaluates the action of the flipped input table. -/
theorem drainedRow_spec {W Z e s : ℕ} (ρ : Fin (Rn n) → ℕ) (v : Fin (n + 1) → Fin 3)
    (hLk : LkH n W (ρ, Z)) (he : ρ (rE0 n) = e) (hq : ρ (rQ n) = codeQ e)
    (hs : ρ (rS n) = s) (hv : ρ (rV n) = viewIdx v) (hstate : s ≤ codeQ e) :
    RowCalc.Safe W Z drainedRow ρ ∧ RowResult n
      ((tbar (flipFin (codeTab (n + 1) e))).act s v) (RowCalc.eval Z drainedRow ρ) := by
  have hZW : Z ≤ W := by simpa only [pow_one] using hLk.pow_le (p := 1) (by omega)
  have hz4 : 4 ≤ Z := hLk.hZ
  have hW2 : 2 ≤ W := by omega
  have heW : e ≤ W := by have := hLk.he; change ρ (rE0 n) ≤ Z at this; omega
  have hqZ : codeQ e ≤ Z := by have := hLk.hqz; change ρ (rQ n) ≤ Z at this; omega
  have hqW : codeQ e ≤ W := hqZ.trans hZW
  have hsW : s ≤ W := hstate.trans hqW
  have hkW : n + 1 ≤ W := by have := hLk.hk2; omega
  have haW : viewCount n ≤ W := hLk.hk1.trans hZW
  have hqpos : 0 < codeQ e := by have := hLk.hq; change 0 < ρ (rQ n) at this; omega
  have hpos : codeQ e + 2 + s ≤ W := by
    have hfour : 4 * Z ≤ W := by
      have hp : Z ^ 2 ≤ W := hLk.pow_le (by omega)
      rw [pow_two] at hp
      exact (Nat.mul_le_mul_right Z hz4).trans hp
    omega
  let ρb := upd ρ (test n) (codeQ e - s)
  have ht : RowCalc.Safe W Z (.set (test n) (.sub (.reg (rQ n)) (.reg (rS n)))) ρ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 4 ≤ 12; omega, ?_⟩
    · intro r hr
      simp only [Ex.regs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl
      · exact plain_lt (by omega)
      · exact plain_lt (by omega)
    · exact ⟨reg_eq_ok hq hqW, reg_eq_ok hs hsW⟩
  have hkeep {i : ℕ} (hi : i < 79) : ρb (rg n i) = ρ (rg n i) :=
    Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)) _ _
  have heB : ρb (rE0 n) = e := (hkeep (by omega)).trans he
  have hqB : ρb (rQ n) = codeQ e := (hkeep (by omega)).trans hq
  have hsB : ρb (rS n) = s := (hkeep (by omega)).trans hs
  have hvB : ρb (rV n) = viewIdx v := (hkeep (by omega)).trans hv
  let D := tbar (flipFin (codeTab (n + 1) e))
  by_cases hsmall : s < codeQ e
  · have hh : Ex.eval ρ (.reg (rS n)) < Ex.eval ρ (.reg (rQ n)) := by
      simpa only [Ex.eval, hq, hs] using hsmall
    have hLook : LkH n W (ρb, Z) := by
      refine ⟨clean_updP hLk.hc (plain_ge (by omega) (by omega)) _, hLk.hZ,
        ?_, ?_, ?_, ?_, ?_, hLk.hk1, hLk.hk2, ?_, hLk.hW, trivial⟩
      · rw [show (ρb, Z).1 (rQ n) = ρ (rQ n) from hkeep (by omega)]; exact hLk.hq
      · rw [show (ρb, Z).1 (rS n) = ρ (rS n) from hkeep (by omega)]; exact hLk.hs
      · rw [show (ρb, Z).1 (rV n) = ρ (rV n) from hkeep (by omega)]; exact hLk.hv
      · rw [show (ρb, Z).1 (rQ n) = ρ (rQ n) from hkeep (by omega)]; exact hLk.hqz
      · rw [show (ρb, Z).1 (rE0 n) = ρ (rE0 n) from hkeep (by omega)]; exact hLk.he
      · rw [show (ρb, Z).1 (rQ n) = ρ (rQ n) from hkeep (by omega)]; exact hLk.hp2
    let ρL := lkF (ρb, Z)
    have hl (i : ℕ) (hi : i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 7) : ρL (rg n i) = ρb (rg n i) :=
      lookup_preserves (lookup_keeps_scalar (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    have hlE : ρL (rE0 n) = e := (hl 4 (by omega)).trans heB
    have hlQ : ρL (rQ n) = codeQ e := (hl 5 (by omega)).trans hqB
    have hlS : ρL (rS n) = s := (hl 0 (by omega)).trans hsB
    have hlV : ρL (rV n) = viewIdx v := (hl 7 (by omega)).trans hvB
    let rest := RowCalc.ifZ (rDef n) tryDrain
      (.seq (checkMoves (rV n) ordinaryMoves) (.ifZ (illegal n) .skip tryDrain))
    have hact : D.act s v =
        (legalAct (codeTab (n + 1) e) s v).or (enterDrain (flipFin (codeTab (n + 1) e)) s) := by
      simp only [D, tbar, flipFin, codeTab, if_pos hsmall, legalAct]
    have hrest : RowCalc.Safe W Z rest ρL ∧
        RowResult n (D.act s v) (RowCalc.eval Z rest ρL) := by
      have hr := sourceLookup_row (a := (ρb, Z)) heB hqB hsB hvB hqpos
      rw [hact, flipEnterDrain hsmall]
      cases hraw : codeAct (n + 1) e s v with
      | none =>
          rw [hraw] at hr
          change ρL (rDef n) = 0 at hr
          have hnone : legalAct (codeTab (n + 1) e) s v = none := by
            simp only [legalAct, codeTab, hraw]
          simpa only [rest, RowCalc.Safe, RowCalc.eval, if_pos hr, hnone, Option.or] using
            (tryDrain_spec (Z := Z) ρL hlE hlQ hlS hW2 heW hpos)
      | some a =>
          rcases a with ⟨d, m⟩
          rw [hraw] at hr
          change ρL (rDef n) = 1 ∧ ρL (rDst n) = d ∧
            (∀ h : Fin (n + 1), ρL (rMv n h.val) = (m h).val) at hr
          have hlegal : legalAct (codeTab (n + 1) e) s v =
              if viewLegal v m then some (d, m) else none := by
            simp only [legalAct, codeTab, hraw]
          obtain ⟨hcheck, hchk⟩ := checkMoves_spec (Z := Z) ρL (rV n) ordinaryMoves v m
            (plain_lt (by omega)) (rg_ne (by omega) (by omega) (by omega)) hlV haW hkW hW2
            (ordinaryMoves_ok m hW2 hr.2.2)
          let ρc := RowCalc.eval Z (checkMoves (rV n) ordinaryMoves) ρL
          have hd : ρL (rDef n) ≠ 0 := by omega
          simp only [rest, RowCalc.Safe, RowCalc.eval, if_neg hd, hlegal]
          by_cases hleg : viewLegal v m
          · have h0 : ρc (illegal n) = 0 := hchk.2 hleg
            simp only [if_pos hleg, Option.or]
            refine ⟨⟨hcheck, ?_⟩, ?_⟩
            · change (if ρc (illegal n) = 0 then True else RowCalc.Safe W Z tryDrain ρc)
              simp only [if_pos h0]
            · change RowResult n (some (d, m))
                (if ρc (illegal n) = 0 then ρc else RowCalc.eval Z tryDrain ρc)
              rw [if_pos h0]
              refine ⟨?_, ?_, fun h => ?_⟩
              · exact (checkMoves_frame Z ρL _ _ (rg_ne (by omega) (by omega) (by omega))).trans hr.1
              · exact (checkMoves_frame Z ρL _ _ (rg_ne (by omega) (by omega) (by omega))).trans hr.2.1
              · exact (checkMoves_frame Z ρL _ _ (outputMove_ne h.isLt (by omega))).trans (hr.2.2 h)
          · have h0 : ρc (illegal n) ≠ 0 := fun h => hleg (hchk.1 h)
            simp only [if_neg hleg, Option.or]
            have hce : ρc (rE0 n) = e :=
              (checkMoves_frame Z ρL _ _ (rg_ne (by omega) (by omega) (by omega))).trans hlE
            have hcq : ρc (rQ n) = codeQ e :=
              (checkMoves_frame Z ρL _ _ (rg_ne (by omega) (by omega) (by omega))).trans hlQ
            have hcs : ρc (rS n) = s :=
              (checkMoves_frame Z ρL _ _ (rg_ne (by omega) (by omega) (by omega))).trans hlS
            obtain ⟨hsafe, hval⟩ := tryDrain_spec (Z := Z) ρc hce hcq hcs hW2 heW hpos
            refine ⟨⟨hcheck, ?_⟩, ?_⟩
            · change (if ρc (illegal n) = 0 then True else RowCalc.Safe W Z tryDrain ρc)
              rw [if_neg h0]
              exact hsafe
            · change RowResult n _ (if ρc (illegal n) = 0 then ρc else RowCalc.eval Z tryDrain ρc)
              rw [if_neg h0]
              exact hval
    refine ⟨branchLt_safe_true hh ht ?_, ?_⟩
    · change RowCalc.Safe W Z (.seq .lookup rest) (upd ρ (test n) (ρ (rQ n) - ρ (rS n)))
      rw [hq, hs]
      exact ⟨hLook, hrest.1⟩
    · unfold drainedRow
      rw [branchLt_true hh]
      change RowResult n (D.act s v) (RowCalc.eval Z (.seq .lookup rest)
        (upd ρ (test n) (ρ (rQ n) - ρ (rS n))))
      rw [hq, hs]
      exact hrest.2
  · have hroot : s = codeQ e := by omega
    have hh : Ex.eval ρ (.reg (rQ n)) ≤ Ex.eval ρ (.reg (rS n)) := by
      simp only [Ex.eval, hq, hs, hroot, Nat.le_refl]
    have hb0 : upd ρ (test n) 0 = ρb := by simp [ρb, hroot]
    have hact : D.act s v = sweepAct (codeQ e) v := by
      simp [D, tbar, flipFin, codeTab, hroot]
    have hrest : RowCalc.Safe W Z
        (.ifZ (rV n) absentRow (emitRow (.reg (rQ n)) sweepMoves)) ρb ∧
        RowResult n (D.act s v)
          (RowCalc.eval Z (.ifZ (rV n) absentRow (emitRow (.reg (rQ n)) sweepMoves)) ρb) := by
      rw [hact]
      by_cases hz : ρb (rV n) = 0
      · simp only [RowCalc.Safe, RowCalc.eval, if_pos hz, sweepAct, if_pos
          ((viewIdx_zero_iff v).1 (hvB.symm.trans hz))]
        exact absentRow_spec ρb
      · have hz' : ¬ ∀ i, v i = 0 := fun h => hz (hvB.trans ((viewIdx_zero_iff v).2 h))
        have hkq : upd ρb (rDef n) 1 (rQ n) = codeQ e := by
          simpa (disch := omega) [Function.update_apply, rg_eq_iff] using hqB
        have hkv : emittedRegs ρb (codeQ e) (rV n) = viewIdx v := by
          simpa (disch := omega) [emittedRegs, Function.update_apply, rg_eq_iff] using hvB
        obtain ⟨hm, hrs⟩ := sweepMoves_run (Z := Z) _ v hkv haW
        simp only [RowCalc.Safe, RowCalc.eval, if_neg hz, sweepAct, if_neg hz']
        exact emit_spec ρb (.reg (rQ n)) _ _ sweepMoves (by omega)
          (regsOk_reg _ (plain_lt (by omega))) (by change 1 ≤ 12; omega) (reg_eq_ok hkq hqW) hkq
          (setMoves_not_writes (by omega)) (setMoves_not_writes (by omega)) hm hrs
    refine ⟨branchLt_safe_false hh ht (hb0.symm ▸ hrest.1), ?_⟩
    unfold drainedRow
    rw [branchLt_false hh, hb0]
    exact hrest.2


#print axioms Agafonov.Holzer.Alg.DfsRows.branchLt_true
#print axioms Agafonov.Holzer.Alg.DfsRows.branchLt_false
#print axioms Agafonov.Holzer.Alg.DfsRows.branchLt_safe_true
#print axioms Agafonov.Holzer.Alg.DfsRows.branchLt_safe_false
#print axioms Agafonov.Holzer.Alg.DfsRows.branchEq_test
#print axioms Agafonov.Holzer.Alg.DfsRows.branchEq_yes
#print axioms Agafonov.Holzer.Alg.DfsRows.branchEq_no
#print axioms Agafonov.Holzer.Alg.DfsRows.tryDrain_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.lookup_keeps_scalar
#print axioms Agafonov.Holzer.Alg.DfsRows.drain_keeps_scalar
#print axioms Agafonov.Holzer.Alg.DfsRows.checkMoves_frame
#print axioms Agafonov.Holzer.Alg.DfsRows.drainMove_write
#print axioms Agafonov.Holzer.Alg.DfsRows.drained_within
#print axioms Agafonov.Holzer.Alg.DfsRows.drained_frame
#print axioms Agafonov.Holzer.Alg.DfsRows.flipEnterDrain
#print axioms Agafonov.Holzer.Alg.DfsRows.ordinaryMoves_ok
#print axioms Agafonov.Holzer.Alg.DfsRows.sweepMoves_run
#print axioms Agafonov.Holzer.Alg.DfsRows.drainedRow_spec

end Agafonov.Holzer.Alg.DfsRows
