import Agafonov.Holzer.UnaryAlgDfsRowSpec

/-!
# The elementary phases of a numbered reverse-search query

This module implements the numbered reverse search used in Holzer’s Theorem 17.

The init, enter, test-left, and completed phases require only control-state
arithmetic and checks of the current view.
-/

namespace Agafonov.Holzer.Alg.DfsRows

open Agafonov.Holzer Agafonov.Holzer.Alg Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

abbrev SourceState (e : ℕ) := Fin (sourceCount e)
abbrev SourcePort (n e : ℕ) := Fin (portCount n e)
abbrev SearchState (n e : ℕ) := DState (sourceCount e) (portCount n e)

noncomputable abbrev searchSource (n e : ℕ) : Tab (n + 1) :=
  tbar (flipFin (codeTab (n + 1) e))

theorem searchSource_q (n e : ℕ) : (searchSource n e).q = sourceCount e := rfl

/-- A DFS action with its destination replaced by its arithmetic index. -/
noncomputable def searchAction (e : ℕ) (c : SearchState n e) (v : Fin (n + 1) → Fin 3) :
    Option (ℕ × (Fin (n + 1) → Fin 3)) :=
  (dfsAct (searchSource n e) (rootS (flipFin (codeTab (n + 1) e))) c v).map
    (fun a => ((dfsStateNumber a.1).val, a.2))

/-- The source code, current view and phase boundaries that a row branch shares. -/
structure PhaseRegs (n e : ℕ) (v : Fin (n + 1) → Fin 3)
    (ρ : Fin (Rn n) → ℕ) : Prop where
  code : ρ (rE0 n) = e
  count : ρ (rQ n) = codeQ e
  view : ρ (rDfsView n) = viewIdx v
  ports : ρ (DfsRows.ports n) = portCount n e
  scan : ρ (scanBase n) = dfsScanBase (sourceCount e)
  probe : ρ (probeBase n) = dfsProbeBase (sourceCount e) (portCount n e)

theorem PhaseRegs.congr {e : ℕ} {v : Fin (n + 1) → Fin 3} {ρ σ : Fin (Rn n) → ℕ}
    (h : PhaseRegs n e v ρ) (hframe : ∀ i ∈ ([4, 5, 71, 74, 75, 76] : List ℕ),
      σ (rg n i) = ρ (rg n i)) : PhaseRegs n e v σ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hframe 4 (by simp)).trans h.code
  · exact (hframe 5 (by simp)).trans h.count
  · exact (hframe 71 (by simp)).trans h.view
  · exact (hframe 74 (by simp)).trans h.ports
  · exact (hframe 75 (by simp)).trans h.scan
  · exact (hframe 76 (by simp)).trans h.probe

theorem PhaseRegs.update {e : ℕ} {v : Fin (n + 1) → Fin 3} {ρ : Fin (Rn n) → ℕ}
    (h : PhaseRegs n e v ρ) {d x : ℕ} (hd : d < 80)
    (hf : d ∉ ([4, 5, 71, 74, 75, 76] : List ℕ)) :
    PhaseRegs n e v (upd ρ (rg n d) x) := by
  apply h.congr
  intro i hi
  have hi' : i < 80 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have hne : i ≠ d := by
    intro he
    subst d
    exact hf hi
  exact Function.update_of_ne (rg_ne (by omega) (by omega) hne) _ _

theorem PhaseRegs.markerCheck {e Z : ℕ} {v : Fin (n + 1) → Fin 3} {ρ : Fin (Rn n) → ℕ}
    (h : PhaseRegs n e v ρ) (vr : Fin (Rn n)) (m : ℕ → Ex (Rn n)) :
    PhaseRegs n e v (RowCalc.eval Z (checkMoves vr m) ρ) := by
  apply h.congr
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  exact checkMoves_frame Z ρ vr m (rg_ne (by omega) (by omega) (by omega))

theorem RowBounds.number_le {W Z e : ℕ} (h : RowBounds n W Z e) (c : SearchState n e) :
    (dfsStateNumber c).val ≤ W :=
  (dfsStateNumber c).isLt.le.trans (h.count.trans h.zle)

/-- A computed row value and the proof that the executed arithmetic fits. -/
def RowCorrect (n W Z : ℕ) (p : RowCalc n) (ρ : Fin (Rn n) → ℕ)
    (result : Option (ℕ × (Fin (n + 1) → Fin 3))) : Prop :=
  RowCalc.Safe W Z p ρ ∧ RowResult n result (RowCalc.eval Z p ρ)

theorem RowCorrect.seq {W Z : ℕ} {p q : RowCalc n} {ρ : Fin (Rn n) → ℕ} {r}
    (hp : RowCalc.Safe W Z p ρ) (hq : RowCorrect n W Z q (RowCalc.eval Z p ρ) r) :
    RowCorrect n W Z (.seq p q) ρ r := ⟨⟨hp, hq.1⟩, hq.2⟩

theorem RowCorrect.ifZ_yes {W Z : ℕ} {p q : RowCalc n} {ρ : Fin (Rn n) → ℕ} {r d}
    (hz : ρ d = 0) (hp : RowCorrect n W Z p ρ r) :
    RowCorrect n W Z (.ifZ d p q) ρ r := by
  simpa only [RowCorrect, RowCalc.Safe, RowCalc.eval, if_pos hz] using hp

theorem RowCorrect.ifZ_no {W Z : ℕ} {p q : RowCalc n} {ρ : Fin (Rn n) → ℕ} {r d}
    (hz : ρ d ≠ 0) (hq : RowCorrect n W Z q ρ r) :
    RowCorrect n W Z (.ifZ d p q) ρ r := by
  simpa only [RowCorrect, RowCalc.Safe, RowCalc.eval, if_neg hz] using hq

theorem scanIndex_spec {W e : ℕ} {ρ : Fin (Rn n) → ℕ} {a j : Ex (Rn n)}
    {s : SourceState e} {port : Fin (portCount n e + 1)}
    (ha : Ex.eval ρ a = s.val) (hj : Ex.eval ρ j = port.val)
    (hscan : ρ (scanBase n) = dfsScanBase (sourceCount e)) (hb : ρ (ports n) = portCount n e)
    (haW : Ex.ok W ρ a) (hjW : Ex.ok W ρ j)
    (hbW : portCount n e + 1 ≤ W)
    (hcode : (dfsStateNumber (DState.scan s port)).val ≤ W) :
    Ex.ok W ρ (scanIndex a j) ∧
      Ex.eval ρ (scanIndex a j) = (dfsStateNumber (DState.scan s port)).val := by
  change dfsScanBase (sourceCount e) + (s.val * (portCount n e + 1) + port.val) ≤ W at hcode
  have hM : s.val * (portCount n e + 1) ≤ W := by omega
  have hJ : s.val * (portCount n e + 1) + port.val ≤ W := by omega
  simp only [scanIndex, Ex.eval, Ex.ok, hscan, hb, ha, hj]
  exact ⟨⟨by omega, ⟨⟨haW, ⟨by omega, by omega, hbW⟩, hM⟩, hjW, hJ⟩, hcode⟩, rfl⟩

theorem probeIndex_spec {W e : ℕ} {ρ : Fin (Rn n) → ℕ} {a j : Ex (Rn n)}
    {s : SourceState e} {port : SourcePort n e}
    (ha : Ex.eval ρ a = s.val) (hj : Ex.eval ρ j = port.val)
    (hprobe : ρ (probeBase n) = dfsProbeBase (sourceCount e) (portCount n e))
    (hb : ρ (ports n) = portCount n e) (haW : Ex.ok W ρ a) (hjW : Ex.ok W ρ j)
    (hbW : portCount n e ≤ W)
    (hcode : (dfsStateNumber (DState.probe s port)).val ≤ W) :
    Ex.ok W ρ (probeIndex a j) ∧
      Ex.eval ρ (probeIndex a j) = (dfsStateNumber (DState.probe s port)).val := by
  change dfsProbeBase (sourceCount e) (portCount n e) + (s.val * portCount n e + port.val) ≤ W at hcode
  have hM : s.val * portCount n e ≤ W := by omega
  have hJ : s.val * portCount n e + port.val ≤ W := by omega
  simp only [probeIndex, Ex.eval, Ex.ok, hprobe, hb, ha, hj]
  exact ⟨⟨by omega, ⟨⟨haW, hbW, hM⟩, hjW, hJ⟩, hcode⟩, rfl⟩

theorem emitScanZero {W Z e : ℕ} {ρ : Fin (Rn n) → ℕ}
    {v : Fin (n + 1) → Fin 3} (h : RowBounds n W Z e) (f : PhaseRegs n e v ρ)
    (s : SourceState e) (hs : ρ (vertex n) = s.val) (m : Fin 3) :
    RowCorrect n W Z (emitRow (scanIndex (.reg (vertex n)) (.const 0)) (constMoves m.val)) ρ
      (some ((dfsStateNumber (DState.scan s 0 : SearchState n e)).val, fun _ => m)) := by
  let ρ' := upd ρ (rDef n) 1
  have f' : PhaseRegs n e v ρ' := f.update (by omega) (by simp)
  have hsa : ρ' (vertex n) = s.val := by
    simpa (disch := omega) [ρ', Function.update_apply, rg_eq_iff] using hs
  have hsW : s.val ≤ W := s.isLt.le.trans ((Q_le_P n e).trans (h.count.trans h.zle))
  have hportW : portCount n e + 1 ≤ W := (bSucc_le_P n e).trans (h.count.trans h.zle)
  let j : Fin (portCount n e + 1) := 0
  have hj : j.val = 0 := by
    change 0 % (portCount n e + 1) = 0
    exact Nat.zero_mod _
  obtain ⟨hok, heval⟩ := scanIndex_spec (W := W) (ρ := ρ') (s := s) (port := j)
    (a := .reg (vertex n)) (j := .const 0) hsa hj.symm f'.scan f'.ports
    (reg_eq_ok hsa hsW) (Nat.zero_le _) hportW (h.number_le (.scan s j))
  apply emitConst_spec ρ _ _ m h.two_le ?_ (by change 6 ≤ 12; omega) hok heval
  simp (disch := omega) [scanIndex, Env.RegsOk, Ex.regs, plain_ge]

theorem leftMoves_legal (v : Fin (n + 1) → Fin 3) :
    viewLegal v (fun _ => 0) ↔ ∀ h, v h ≠ 0 := by
  constructor
  · exact fun h i hv => (h i).1 hv rfl
  · intro h i
    exact ⟨fun hv => (h i hv).elim, fun _ => by change (0 : Fin 3) ≠ 2; decide⟩

theorem enterRow_spec {W Z e : ℕ} (h : RowBounds n W Z e) (ρ : Fin (Rn n) → ℕ)
    (v : Fin (n + 1) → Fin 3) (f : PhaseRegs n e v ρ) (s : SourceState e)
    (hs : ρ (rDfsState n) = 3 + s.val) :
    RowCorrect n W Z enterRow ρ (searchAction e (.enter s) v) := by
  let ρa := upd ρ (vertex n) s.val
  have fa : PhaseRegs n e v ρa := f.update (by omega) (by simp)
  have ha : ρa (vertex n) = s.val := Function.update_self ..
  have hA := h.views.trans h.zle
  have hKW : n + 1 ≤ W := by have := h.moveWidth; have := h.zle; omega
  have hstateW : 3 + s.val ≤ W := h.number_le (.enter s)
  have hset : RowCalc.Safe W Z (.set (vertex n) (.sub (.reg (rDfsState n)) (.const 3))) ρ :=
    ⟨plain_ge (by omega) (by omega), by simp (disch := omega) [Env.RegsOk, Ex.regs, plain_ge],
      by change 4 ≤ 12; omega, ⟨reg_eq_ok hs hstateW, by change 3 ≤ W; omega⟩⟩
  have hcalc : RowCalc.eval Z (.set (vertex n) (.sub (.reg (rDfsState n)) (.const 3))) ρ = ρa := by
    simp [RowCalc.eval, Ex.eval, hs, ρa]
  unfold enterRow
  apply RowCorrect.seq hset
  rw [hcalc]
  by_cases hz : s.val = 0
  · apply RowCorrect.ifZ_yes (ha.trans hz)
    have hm (i : Fin (n + 1)) : (envR n).RegsOk (.const 0) ∧
        Ex.dep (.const 0 : Ex (Rn n)) ≤ 4 ∧ Ex.ok W ρa (.const 0) ∧
        illegal n ∉ (.const 0 : Ex (Rn n)).regs ∧ Ex.eval ρa (.const 0) = ((fun _ => (0 : Fin 3)) i).val := by
      simp [Env.RegsOk, Ex.regs, Ex.dep, Ex.eval, Ex.ok]
    obtain ⟨hcheck, hleg⟩ := checkMoves_spec (Z := Z) ρa (rDfsView n) (fun _ => .const 0) v (fun _ => 0)
      (plain_ge (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega)) fa.view
      hA hKW h.two_le hm
    apply RowCorrect.seq hcheck
    let ρb := RowCalc.eval Z (checkMoves (rDfsView n) (fun _ => .const 0)) ρa
    have fb : PhaseRegs n e v ρb := fa.markerCheck _ _
    have hsb : ρb (vertex n) = s.val :=
      (checkMoves_frame Z ρa _ _ (rg_ne (by omega) (by omega) (by omega))).trans ha
    by_cases hV : ∀ i, v i ≠ 0
    · apply RowCorrect.ifZ_yes (hleg.2 ((leftMoves_legal v).2 hV))
      simp only [searchAction, dfsAct, hz, true_and, if_pos hV, Option.map_some]
      let t := DState.testL s (b := portCount n e)
      have ht := h.number_le t
      have ht' : 3 + (codeQ e + 1) + s.val ≤ W := ht
      apply emitConst_spec ρb _ _ 0 h.two_le ?_ (by change 5 ≤ 12; omega) ?_ ?_
      · simp (disch := omega) [Env.RegsOk, Ex.regs, plain_ge, plain_lt]
      · have fe := fb.update (d := 8) (x := 1) (by omega) (by simp)
        have hse : upd ρb (rDef n) 1 (vertex n) = s.val := by
          simpa (disch := omega) [Function.update_apply, rg_eq_iff] using hsb
        simp only [Ex.ok, Ex.eval, fe.count, hse]
        omega
      · have fe := fb.update (d := 8) (x := 1) (by omega) (by simp)
        have hse : upd ρb (rDef n) 1 (vertex n) = s.val := by
          simpa (disch := omega) [Function.update_apply, rg_eq_iff] using hsb
        simp only [Ex.eval, fe.count, hse, dfsStateNumber, searchSource_q]
    · apply RowCorrect.ifZ_no (fun h0 => hV ((leftMoves_legal v).1 (hleg.1 h0)))
      simp only [searchAction, dfsAct, hz, true_and, if_neg hV, Option.map_some]
      exact emitScanZero h fb s hsb (1 : Fin 3)
  · apply RowCorrect.ifZ_no (fun h0 => hz (ha.symm.trans h0))
    simp only [searchAction, dfsAct, hz, false_and, if_false, Option.map_some]
    exact emitScanZero h fa s ha (1 : Fin 3)

theorem emitNumeral {W Z : ℕ} (ρ : Fin (Rn n) → ℕ) (d : ℕ) (m : Fin 3)
    (hW : 2 ≤ W) (hd : d ≤ W) :
    RowCorrect n W Z (emitRow (.const d) (constMoves m.val)) ρ (some (d, fun _ => m)) := by
  exact emitConst_spec ρ _ d m hW (fun _ h => (List.not_mem_nil h).elim) (by change 1 ≤ 12; omega) hd rfl

theorem initRow_spec {W Z e : ℕ} (h : RowBounds n W Z e) (ρ : Fin (Rn n) → ℕ)
    (v : Fin (n + 1) → Fin 3) (hq : ρ (rQ n) = codeQ e) :
    RowCorrect n W Z (emitRow (.add (.const 3) (.reg (rQ n))) (constMoves 0)) ρ
      (searchAction e .init v) := by
  have hQ : upd ρ (rDef n) 1 (rQ n) = codeQ e := by
    simpa (disch := omega) [Function.update_apply, rg_eq_iff] using hq
  have hs : 3 + codeQ e ≤ W :=
    h.number_le (.enter (rootS (flipFin (codeTab (n + 1) e))))
  simp only [searchAction, dfsAct, Option.map_some]
  apply emitConst_spec ρ _ _ 0 h.two_le ?_ (by change 4 ≤ 12; omega) ?_ ?_
  · simp (disch := omega) [Env.RegsOk, Ex.regs, plain_lt]
  · simp only [Ex.ok, Ex.eval, hQ]
    omega
  · simp only [Ex.eval, hQ, dfsStateNumber, rootS, flipFin, codeTab]

theorem testLeftRow_spec {W Z e : ℕ} (h : RowBounds n W Z e) (ρ : Fin (Rn n) → ℕ)
    (v : Fin (n + 1) → Fin 3) (f : PhaseRegs n e v ρ) (s : SourceState e)
    (hs : ρ (rDfsState n) = 3 + sourceCount e + s.val) :
    RowCorrect n W Z testLeftRow ρ (searchAction e (.testL s) v) := by
  let ρa := upd ρ (vertex n) s.val
  let expr : Ex (Rn n) := .sub (.reg (rDfsState n)) (.add (.const 3) (.add (.reg (rQ n)) (.const 1)))
  have fa : PhaseRegs n e v ρa := f.update (by omega) (by simp)
  have hsa : ρa (vertex n) = s.val := Function.update_self ..
  have hstateW : 3 + sourceCount e + s.val ≤ W := h.number_le (.testL s)
  have hset : RowCalc.Safe W Z (.set (vertex n) expr) ρ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 6 ≤ 12; omega, ?_⟩
    · simp (disch := omega) [Env.RegsOk, Ex.regs, expr, plain_lt, plain_ge]
    · have hH : 3 + (codeQ e + 1) + s.val ≤ W := hstateW
      simp only [expr, Ex.ok, Ex.eval, f.count, hs]
      omega
  have hcalc : RowCalc.eval Z (.set (vertex n) expr) ρ = ρa := by
    simp [RowCalc.eval, expr, Ex.eval, hs, f.count, sourceCount, ρa]
  unfold testLeftRow
  apply RowCorrect.seq hset
  rw [hcalc]
  by_cases hV : ∀ i, v i = 0
  · have h0 : ρa (rDfsView n) = 0 := fa.view.trans ((viewIdx_zero_iff v).2 hV)
    apply RowCorrect.ifZ_yes h0
    simp only [searchAction, dfsAct, if_pos hV, Option.map_some, dfsStateNumber]
    exact emitNumeral (Z := Z) ρa 1 1 h.two_le (by have := h.two_le; omega)
  · have h0 : ρa (rDfsView n) ≠ 0 := fun h0 => hV ((viewIdx_zero_iff v).1 (fa.view.symm.trans h0))
    apply RowCorrect.ifZ_no h0
    simp only [searchAction, dfsAct, if_neg hV, Option.map_some]
    exact emitScanZero h fa s hsa (2 : Fin 3)

theorem RowBounds.lookupFields {W Z e : ℕ} (h : RowBounds n W Z e) (ρ : Fin (Rn n) → ℕ)
    (hc : Ex.Clean (envR n) 0 ρ) (s : SourceState e) (v : Fin (n + 1) → Fin 3)
    (he : ρ (rE0 n) = e) (hq : ρ (rQ n) = codeQ e) (hs : ρ (rS n) = s.val)
    (hv : ρ (rV n) = viewIdx v) :
    LkH n W (ρ, Z) := by
  have hQ : sourceCount e ≤ Z := (Q_le_P n e).trans h.count
  have hs' : s.val ≤ Z := s.isLt.le.trans hQ
  have hv' : viewIdx v ≤ Z := (viewIdx_lt (n + 1) v).le.trans h.views
  have hq' : codeQ e ≤ Z := (Nat.le_succ _).trans hQ
  have hqp : 0 < ρ (rQ n) := by rw [hq]; exact h.positive
  have hsZ : ρ (rS n) ≤ Z := by rw [hs]; exact hs'
  have hvZ : ρ (rV n) ≤ Z := by rw [hv]; exact hv'
  have hqZ : ρ (rQ n) ≤ Z := by rw [hq]; exact hq'
  have heZ : ρ (rE0 n) ≤ Z := by rw [he]; exact h.source
  have hpow : 2 ^ ρ (rQ n) ≤ Z := by rw [hq]; exact h.sourcePower
  exact ⟨hc, h.small, hqp, hsZ, hvZ, hqZ, heZ, h.views, h.moveWidth, hpow, h.width, trivial⟩

/-- A port's source state and source view are placed in the lookup registers. -/
def portRegs (n : ℕ) (j : ℕ) (ρ : Fin (Rn n) → ℕ) : Fin (Rn n) → ℕ :=
  upd (upd ρ (rS n) (j / viewCount n)) (rV n) (j % viewCount n)

theorem readPort_spec {W Z e : ℕ} (h : RowBounds n W Z e) (ρ : Fin (Rn n) → ℕ)
    (j : SourcePort n e) (hj : ρ (port n) = j.val) :
    RowCalc.Safe W Z readPort ρ ∧ RowCalc.eval Z readPort ρ = portRegs n j.val ρ := by
  have hjW : j.val ≤ W := j.isLt.le.trans
    ((Nat.le_succ _).trans ((bSucc_le_P n e).trans (h.count.trans h.zle)))
  have hAW := h.views.trans h.zle
  let ρa := upd ρ (rS n) (j.val / viewCount n)
  have hja : ρa (port n) = j.val := by
    simpa (disch := omega) [ρa, Function.update_apply, rg_eq_iff] using hj
  constructor
  · have h₁ : RowCalc.Safe W Z (.set (rS n) (.div (.reg (port n)) (.const (viewCount n)))) ρ := by
      exact ⟨plain_lt (by omega), by simp (disch := omega) [Env.RegsOk, Ex.regs, plain_ge],
        by change 4 ≤ 12; omega, reg_eq_ok hj hjW, hAW, A_pos n⟩
    unfold readPort
    refine ⟨h₁, ?_⟩
    change RowCalc.Safe W Z (.set (rV n) (.mod (.reg (port n)) (.const (viewCount n))))
      (upd ρ (rS n) (ρ (port n) / viewCount n))
    rw [hj]
    exact ⟨plain_lt (by omega), by simp (disch := omega) [Env.RegsOk, Ex.regs, plain_ge],
      by change 4 ≤ 12; omega, reg_eq_ok hja hjW, hAW, A_pos n⟩
  · simp only [readPort, RowCalc.eval, Ex.eval, hj]
    change upd ρa (rV n) (ρa (port n) % viewCount n) = _
    rw [hja]
    rfl


#print axioms Agafonov.Holzer.Alg.DfsRows.searchSource_q
#print axioms Agafonov.Holzer.Alg.DfsRows.PhaseRegs.congr
#print axioms Agafonov.Holzer.Alg.DfsRows.PhaseRegs.update
#print axioms Agafonov.Holzer.Alg.DfsRows.PhaseRegs.markerCheck
#print axioms Agafonov.Holzer.Alg.DfsRows.RowBounds.number_le
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.seq
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.ifZ_yes
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.ifZ_no
#print axioms Agafonov.Holzer.Alg.DfsRows.scanIndex_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.probeIndex_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.emitScanZero
#print axioms Agafonov.Holzer.Alg.DfsRows.leftMoves_legal
#print axioms Agafonov.Holzer.Alg.DfsRows.enterRow_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.emitNumeral
#print axioms Agafonov.Holzer.Alg.DfsRows.initRow_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.testLeftRow_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.RowBounds.lookupFields
#print axioms Agafonov.Holzer.Alg.DfsRows.readPort_spec

end Agafonov.Holzer.Alg.DfsRows
