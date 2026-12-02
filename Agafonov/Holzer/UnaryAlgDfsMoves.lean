import Agafonov.Holzer.UnaryAlgDfsRow
import Agafonov.Holzer.UnaryAlgMoveCheck

/-!
# Movement vectors in register row queries

This module implements the numbered reverse search used in Holzer’s Theorem 17.

Read the trits of a numbered view, test moves against markers, and emit
movement fields while preserving the other row registers.
-/

namespace Agafonov.Holzer.Alg.DfsRows

open Agafonov.Holzer Agafonov.Holzer.Alg Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

theorem rMv_distinct {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) (h : i ≠ j) :
    rMv n i ≠ rMv n j := rg_ne (by omega) (by omega) (by omega)

theorem setMoves_prefix_agree (Z : ℕ) (value : ℕ → Ex (Rn n)) (m : ℕ)
    (ρ : Fin (Rn n) → ℕ) {r : Fin (Rn n)} (hr : ∀ i < m, r ≠ rMv n i) :
    RowCalc.eval Z (RowCalc.forRange (fun i => .set (rMv n i) (value i)) m) ρ r = ρ r := by
  apply RowCalc.eval_preserves
  intro hw
  have hWithin := RowCalc.within_forRange (allowed := fun s => ∃ i < m, s = rMv n i)
    (fun i => .set (rMv n i) (value i)) m (fun i hi => ⟨i, hi, rfl⟩)
  obtain ⟨i, hi, he⟩ := hWithin.writes hw
  exact hr i hi he

theorem setMoves_spec {W Z : ℕ} (value : ℕ → Ex (Rn n)) (ρ : Fin (Rn n) → ℕ)
    (hfree : ∀ j < n + 1, ∀ r ∈ (value j).regs, ∀ i < j, r ≠ rMv n i)
    (hW : ∀ j < n + 1, (envR n).RegsOk (value j) ∧ Ex.dep (value j) ≤ (envR n).D ∧
      Ex.ok W ρ (value j)) :
    RowCalc.Safe W Z (setMoves value) ρ ∧
      ∀ h : Fin (n + 1), RowCalc.eval Z (setMoves value) ρ (rMv n h.val) = Ex.eval ρ (value h.val) := by
  let c (i : ℕ) := RowCalc.forRange (fun j => .set (rMv n j) (value j)) i
  have key : ∀ m ≤ n + 1, RowCalc.Safe W Z (c m) ρ ∧
      ∀ j < m, RowCalc.eval Z (c m) ρ (rMv n j) = Ex.eval ρ (value j) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨trivial, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ m ih =>
        intro hmn
        obtain ⟨hs, hv⟩ := ih (by omega)
        obtain ⟨hregs, hd, hk⟩ := hW m (by omega)
        have ha : ∀ r ∈ (value m).regs, RowCalc.eval Z (c m) ρ r = ρ r :=
          fun r hr => setMoves_prefix_agree Z value m ρ (hfree m (by omega) r hr)
        refine ⟨⟨hs, plain_ge (by omega) (by omega), hregs, hd,
          Ex.ok_congr (fun r hr => (ha r hr).symm) hk⟩, ?_⟩
        intro j hj
        change upd (RowCalc.eval Z (c m) ρ) (rMv n m)
          (Ex.eval (RowCalc.eval Z (c m) ρ) (value m)) (rMv n j) = _
        by_cases hm : j = m
        · subst j
          rw [Function.update_self]
          exact Ex.eval_congr ha
        · rw [Function.update_of_ne (rMv_distinct (by omega) (by omega) hm)]
          exact hv j (by omega)
  obtain ⟨hs, h⟩ := key (n + 1) le_rfl
  exact ⟨hs, fun j => h j.val j.isLt⟩

theorem viewIdx_cons {k : ℕ} (v : Fin (k + 1) → Fin 3) :
    viewIdx v = (v 0).val + 3 * viewIdx (fun i : Fin k => v i.succ) := by
  simp only [viewIdx, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- A numbered view can be read one trit at a time. -/
theorem viewIdx_trit {k : ℕ} (v : Fin k → Fin 3) (i : Fin k) :
    viewIdx v / 3 ^ i.val % 3 = (v i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [viewIdx_cons]
        simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (v 0).isLt
      · have hq : viewIdx v / 3 = viewIdx (fun a : Fin k => v a.succ) := by
          rw [viewIdx_cons, Nat.add_mul_div_left _ _ (by decide : 0 < (3 : ℕ)),
            Nat.div_eq_of_lt (v 0).isLt, Nat.zero_add]
        rw [show (3 : ℕ) ^ j.succ.val = 3 * 3 ^ j.val by rw [Fin.val_succ, pow_succ, Nat.mul_comm],
          ← Nat.div_div_eq_div_mul, hq]
        exact ih _ j

theorem viewIdx_zero_iff {k : ℕ} (v : Fin k → Fin 3) :
    viewIdx v = 0 ↔ ∀ j, v j = 0 := by
  constructor
  · intro h j
    apply Fin.ext
    rw [← viewIdx_trit v j, h]
    simp
  · intro h
    have hv : v = fun _ => 0 := funext h
    rw [hv]
    simp [viewIdx]

def moveViolations (v m : Fin (n + 1) → Fin 3) : ℕ → ℕ :=
  bsum (fun j => bv (mvN m j) (mvN v j))

theorem moveViolations_le (v m : Fin (n + 1) → Fin 3) (j : ℕ) :
    moveViolations v m j ≤ j :=
  bsum_le _ (fun i => bv_le _ _ (mvN_le m i) (mvN_le v i)) j

theorem moveViolations_zero (v m : Fin (n + 1) → Fin 3) :
    moveViolations v m (n + 1) = 0 ↔ viewLegal v m := by
  unfold moveViolations
  rw [bsum_eq_zero]
  constructor
  · intro h i
    have hz := h i.val i.isLt
    rw [bv_eq_zero _ _ (mvN_le _ _) (mvN_le _ _)] at hz
    simp only [mvN, dif_pos i.isLt] at hz
    exact ⟨fun hv hm => hz.1 ⟨congrArg Fin.val hm, congrArg Fin.val hv⟩,
      fun hv hm => hz.2 ⟨congrArg Fin.val hm, congrArg Fin.val hv⟩⟩
  · intro h i hi
    rw [bv_eq_zero _ _ (mvN_le _ _) (mvN_le _ _)]
    simp only [mvN, dif_pos hi]
    exact ⟨fun hm => (h ⟨i, hi⟩).1 (Fin.ext hm.2) (Fin.ext hm.1),
      fun hm => (h ⟨i, hi⟩).2 (Fin.ext hm.2) (Fin.ext hm.1)⟩

theorem checkMoves_spec {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (vReg : Fin (Rn n))
    (move : ℕ → Ex (Rn n)) (v m : Fin (n + 1) → Fin 3)
    (hvc : (envR n).Plain vReg) (hvn : vReg ≠ illegal n) (hv : ρ vReg = viewIdx v)
    (hConst : viewCount n ≤ W) (hk : n + 1 ≤ W) (hW2 : 2 ≤ W)
    (hMove : ∀ i : Fin (n + 1), (envR n).RegsOk (move i.val) ∧
      Ex.dep (move i.val) ≤ 4 ∧ Ex.ok W ρ (move i.val) ∧
      illegal n ∉ (move i.val).regs ∧ Ex.eval ρ (move i.val) = (m i).val) :
    RowCalc.Safe W Z (checkMoves vReg move) ρ ∧
      (RowCalc.eval Z (checkMoves vReg move) ρ (illegal n) = 0 ↔ viewLegal v m) := by
  let ρ₀ := upd ρ (illegal n) 0
  let body (i : ℕ) := RowCalc.set (illegal n)
    (.add (.reg (illegal n)) (atBoundary (trit i (.reg vReg)) (move i)))
  let run (j : ℕ) := RowCalc.eval Z (RowCalc.forRange body j) ρ₀
  have hplain : (envR n).Plain (illegal n) := plain_ge (by omega) (by omega)
  have hframe (j : ℕ) {r : Fin (Rn n)} (hr : r ≠ illegal n) : run j r = ρ r := by
    have hc : RowCalc.Within (fun r' => r' = illegal n) (RowCalc.forRange body j) :=
      RowCalc.within_forRange body j (fun _ _ => rfl)
    change RowCalc.eval Z (RowCalc.forRange body j) ρ₀ r = ρ r
    rw [RowCalc.eval_preserves Z _ ρ₀ (fun h => hr (hc.writes h))]
    exact Function.update_of_ne hr _ _
  have key : ∀ j ≤ n + 1, RowCalc.Safe W Z (RowCalc.forRange body j) ρ₀ ∧
      run j (illegal n) = moveViolations v m j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨trivial, Function.update_self ..⟩
    | succ j ih =>
        intro hj
        have hj' : j < n + 1 := by omega
        let h : Fin (n + 1) := ⟨j, hj'⟩
        obtain ⟨hregs, hdepth, hok, hfree, hval⟩ := hMove h
        change (move j).dep ≤ 4 at hdepth
        have hp : ∀ r ∈ (move j).regs, run j r = ρ r :=
          fun r hr => hframe j (fun he => hfree (he ▸ hr))
        have hm : Ex.eval (run j) (move j) = (m h).val := (Ex.eval_congr hp).trans hval
        have hmOk : Ex.ok W (run j) (move j) := Ex.ok_congr (fun r hr => (hp r hr).symm) hok
        have hv' : run j vReg = viewIdx v := (hframe j hvn).trans hv
        have htrit : Ex.eval (run j) (trit j (.reg vReg)) = (v h).val := by
          simp only [trit, Ex.eval, hv']
          exact viewIdx_trit v h
        have hpow : 3 ^ j ≤ W := (Nat.pow_le_pow_right (by decide) hj'.le).trans hConst
        have htritOk : Ex.ok W (run j) (trit j (.reg vReg)) := by
          simp only [trit, Ex.ok, Ex.eval]
          have hvCap := (viewIdx_lt (n + 1) v).le.trans hConst
          have hThree : 3 ≤ W := (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ))
            (by omega : 1 ≤ n + 1)).trans hConst
          exact ⟨⟨by rw [hv']; exact hvCap, hpow, Nat.pow_pos (by decide)⟩, hThree, by decide⟩
        have hboundary : Ex.eval (run j) (atBoundary (trit j (.reg vReg)) (move j)) =
            bv (mvN m j) (mvN v j) := by
          change (1 - Ex.eval (run j) (trit j (.reg vReg))) * (1 - Ex.eval (run j) (move j)) +
            (Ex.eval (run j) (trit j (.reg vReg)) - 1) * (Ex.eval (run j) (move j) - 1) = _
          rw [htrit, hm]
          simp only [bv, mvN, dif_pos hj', h]
          ac_rfl
        have hlimit (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ W :=
          (Nat.mul_le_mul ha hb).trans (by omega)
        have hboundaryOk : Ex.ok W (run j) (atBoundary (trit j (.reg vReg)) (move j)) := by
          change ((1 ≤ W ∧ Ex.ok W (run j) (trit j (.reg vReg))) ∧
            (1 ≤ W ∧ Ex.ok W (run j) (move j)) ∧ _) ∧
            ((Ex.ok W (run j) (trit j (.reg vReg)) ∧ 1 ≤ W) ∧
            (Ex.ok W (run j) (move j) ∧ 1 ≤ W) ∧ _) ∧ _
          refine ⟨⟨⟨by omega, htritOk⟩, ⟨by omega, hmOk⟩, ?_⟩,
            ⟨⟨htritOk, by omega⟩, ⟨hmOk, by omega⟩, ?_⟩, ?_⟩
          · exact hlimit _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)
          · apply hlimit
            · change Ex.eval (run j) (trit j (.reg vReg)) - 1 ≤ 1
              rw [htrit]
              have hh' := (v h).isLt
              omega
            · simp only [Ex.eval, hm]
              have hh' := (m h).isLt
              omega
          · change Ex.eval (run j) (atBoundary (trit j (.reg vReg)) (move j)) ≤ W
            rw [hboundary]
            exact (bv_le _ _ (mvN_le m j) (mvN_le v j)).trans (by omega)
        obtain ⟨hold, hnum⟩ := ih (by omega)
        have hsum : run j (illegal n) + Ex.eval (run j) (atBoundary (trit j (.reg vReg)) (move j))
            = moveViolations v m (j + 1) := by
          rw [hnum, hboundary]
          rfl
        have hRegs : (envR n).RegsOk (.add (.reg (illegal n))
            (atBoundary (trit j (.reg vReg)) (move j))) := by
          intro r hr
          simp only [Ex.regs, atBoundary, trit, List.nil_append, List.append_nil,
            List.mem_append, List.mem_singleton] at hr
          rcases hr with he | hr
          · exact he.symm ▸ hplain
          · rcases hr with (hv'' | hm') | (hv'' | hm')
            · exact hv''.symm ▸ hvc
            · exact hregs r hm'
            · exact hv''.symm ▸ hvc
            · exact hregs r hm'
        have hDepth : Ex.dep (.add (.reg (illegal n))
            (atBoundary (trit j (.reg vReg)) (move j))) ≤ (envR n).D := by
          simp only [atBoundary, trit, Ex.dep, envR, max_le_iff]
          omega
        have hsafe : RowCalc.Safe W Z (body j) (run j) := by
          refine ⟨hplain, hRegs, hDepth, ?_, hboundaryOk, ?_⟩
          · change run j (illegal n) ≤ W
            rw [hnum]
            exact (moveViolations_le v m j).trans (by omega)
          · change run j (illegal n) + Ex.eval (run j)
                (atBoundary (trit j (.reg vReg)) (move j)) ≤ W
            rw [hsum]
            exact (moveViolations_le v m (j + 1)).trans (by omega)
        refine ⟨⟨hold, hsafe⟩, ?_⟩
        change upd (run j) (illegal n)
          (run j (illegal n) + Ex.eval (run j) (atBoundary (trit j (.reg vReg)) (move j))) (illegal n) = _
        rw [Function.update_self, hsum]
  obtain ⟨hcmd, hnum⟩ := key (n + 1) le_rfl
  have hzeroRegs : (envR n).RegsOk (.const 0) := fun _ hr => (List.not_mem_nil hr).elim
  have hzero : RowCalc.Safe W Z (.set (illegal n) (.const 0)) ρ :=
    ⟨hplain, hzeroRegs, by change 1 ≤ 12; omega, Nat.zero_le _⟩
  refine ⟨⟨hzero, hcmd⟩, ?_⟩
  change run (n + 1) (illegal n) = 0 ↔ viewLegal v m
  rw [hnum, moveViolations_zero]

theorem outputMove_ne {h : ℕ} (hh : h < n + 1) {j : ℕ} (hj : j < 80) :
    rMv n h ≠ rg n j := rg_ne (by omega) (by omega) (by omega)

theorem absentRow_spec {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) :
    RowCalc.Safe W Z absentRow ρ ∧ RowResult n none (RowCalc.eval Z absentRow ρ) := by
  refine ⟨⟨plain_lt (by omega), ?_, by change 1 ≤ 12; omega, Nat.zero_le _⟩, Function.update_self ..⟩
  intro r h
  cases h

def emittedRegs (ρ : Fin (Rn n) → ℕ) (d : ℕ) : Fin (Rn n) → ℕ :=
  upd (upd ρ (rDef n) 1) (rDst n) d

theorem emit_spec {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (dst : Ex (Rn n))
    (d : ℕ) (m : Fin (n + 1) → Fin 3) (moves : RowCalc n)
    (hW : 1 ≤ W) (hregs : (envR n).RegsOk dst) (hdep : Ex.dep dst ≤ (envR n).D)
    (hbound : Ex.ok W (upd ρ (rDef n) 1) dst)
    (hd : Ex.eval (upd ρ (rDef n) 1) dst = d)
    (hkeepD : ¬ RowCalc.Writes (rDef n) moves) (hkeepS : ¬ RowCalc.Writes (rDst n) moves)
    (hm : RowCalc.Safe W Z moves (emittedRegs ρ d))
    (hmv : ∀ h : Fin (n + 1), RowCalc.eval Z moves (emittedRegs ρ d) (rMv n h.val) = (m h).val) :
    RowCalc.Safe W Z (emitRow dst moves) ρ ∧
      RowResult n (some (d, m)) (RowCalc.eval Z (emitRow dst moves) ρ) := by
  have hf : RowCalc.Safe W Z (.set (rDef n) (.const 1)) ρ := by
    refine ⟨plain_lt (by omega), ?_, by change 1 ≤ 12; omega, hW⟩
    intro r h
    cases h
  have hd' : RowCalc.Safe W Z (.set (rDst n) dst) (upd ρ (rDef n) 1) :=
    ⟨plain_lt (by omega), hregs, hdep, hbound⟩
  refine ⟨⟨hf, hd', ?_⟩, ?_⟩
  · change RowCalc.Safe W Z moves (upd (upd ρ (rDef n) 1) (rDst n) (Ex.eval (upd ρ (rDef n) 1) dst))
    rw [hd]
    exact hm
  · change RowResult n (some (d, m)) (RowCalc.eval Z moves
      (upd (upd ρ (rDef n) 1) (rDst n) (Ex.eval (upd ρ (rDef n) 1) dst)))
    rw [hd]
    refine ⟨?_, ?_, hmv⟩
    · rw [RowCalc.eval_preserves Z _ _ hkeepD]
      simp only [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega) :
        rDef n ≠ rDst n), Function.update_self]
    · rw [RowCalc.eval_preserves Z _ _ hkeepS]
      exact Function.update_self ..

theorem constMoves_spec {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (d : Fin 3) (hW : 2 ≤ W) :
    RowCalc.Safe W Z (constMoves (n := n) d.val) ρ ∧
      ∀ h : Fin (n + 1), RowCalc.eval Z (constMoves d.val) ρ (rMv n h.val) = d.val := by
  apply setMoves_spec (W := W) (Z := Z) (fun _ => .const d.val) ρ
  · intro _ _ _ h
    cases h
  · intro _ _
    have hregs : (envR n).RegsOk (.const d.val) := fun _ hr => (List.not_mem_nil hr).elim
    exact ⟨hregs, by change 1 ≤ 12; omega, (Nat.le_of_lt_succ d.isLt).trans hW⟩

theorem setMoves_not_writes {value : ℕ → Ex (Rn n)} {i : ℕ} (hi : i < 80) :
    ¬ RowCalc.Writes (rg n i) (setMoves value) := by
  have hWithin := RowCalc.within_forRange (allowed := fun r => ∃ h < n + 1, r = rMv n h)
    (fun j => .set (rMv n j) (value j)) (n + 1) (fun j hj => ⟨j, hj, rfl⟩)
  intro h
  obtain ⟨j, hj, he⟩ := hWithin.writes h
  exact outputMove_ne hj hi he.symm

theorem emitConst_spec {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (dst : Ex (Rn n))
    (d : ℕ) (m : Fin 3) (hW : 2 ≤ W) (hregs : (envR n).RegsOk dst)
    (hdep : Ex.dep dst ≤ (envR n).D) (hbound : Ex.ok W (upd ρ (rDef n) 1) dst)
    (hd : Ex.eval (upd ρ (rDef n) 1) dst = d) :
    RowCalc.Safe W Z (emitRow dst (constMoves m.val)) ρ ∧
      RowResult n (some (d, fun _ => m)) (RowCalc.eval Z (emitRow dst (constMoves m.val)) ρ) := by
  obtain ⟨hc, hm⟩ := constMoves_spec (Z := Z) (emittedRegs ρ d) m hW
  exact emit_spec ρ dst d _ _ (by omega) hregs hdep hbound hd (setMoves_not_writes (by omega))
    (setMoves_not_writes (by omega)) hc hm

theorem keepMoves_spec {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (dst : Ex (Rn n))
    (d : ℕ) (m : Fin (n + 1) → Fin 3) (hW : 1 ≤ W) (hregs : (envR n).RegsOk dst)
    (hdep : Ex.dep dst ≤ (envR n).D) (hbound : Ex.ok W (upd ρ (rDef n) 1) dst)
    (hd : Ex.eval (upd ρ (rDef n) 1) dst = d)
    (hm : ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val) :
    RowCalc.Safe W Z (emitRow dst .skip) ρ ∧
      RowResult n (some (d, m)) (RowCalc.eval Z (emitRow dst .skip) ρ) := by
  apply emit_spec ρ dst d m .skip hW hregs hdep hbound hd (by simp [RowCalc.Writes])
    (by simp [RowCalc.Writes]) trivial
  intro h
  change emittedRegs ρ d (rMv n h.val) = (m h).val
  simp only [emittedRegs, Function.update_of_ne (outputMove_ne h.isLt (by omega : 9 < 80)),
    Function.update_of_ne (outputMove_ne h.isLt (by omega : 8 < 80))]
  exact hm h


theorem reg_eq_ok {W x : ℕ} {ρ : Fin (Rn n) → ℕ} {r : Fin (Rn n)}
    (h : ρ r = x) (hx : x ≤ W) : Ex.ok W ρ (.reg r) := by
  change ρ r ≤ W
  rw [h]
  exact hx

#print axioms Agafonov.Holzer.Alg.DfsRows.reg_eq_ok
#print axioms Agafonov.Holzer.Alg.DfsRows.rMv_distinct
#print axioms Agafonov.Holzer.Alg.DfsRows.setMoves_prefix_agree
#print axioms Agafonov.Holzer.Alg.DfsRows.setMoves_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.viewIdx_cons
#print axioms Agafonov.Holzer.Alg.DfsRows.viewIdx_trit
#print axioms Agafonov.Holzer.Alg.DfsRows.viewIdx_zero_iff
#print axioms Agafonov.Holzer.Alg.DfsRows.moveViolations_le
#print axioms Agafonov.Holzer.Alg.DfsRows.moveViolations_zero
#print axioms Agafonov.Holzer.Alg.DfsRows.checkMoves_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.outputMove_ne
#print axioms Agafonov.Holzer.Alg.DfsRows.absentRow_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.emit_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.constMoves_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.setMoves_not_writes
#print axioms Agafonov.Holzer.Alg.DfsRows.emitConst_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.keepMoves_spec

end Agafonov.Holzer.Alg.DfsRows
