import Agafonov.Holzer.UnaryAlgDfsPort

/-!
# A bounded register query for a numbered reverse-search action

This module implements the numbered reverse search used in Holzer’s Theorem 17.

The command dispatches on the arithmetic control intervals and returns
one row of the numbered transformed table.
-/

namespace Agafonov.Holzer.Alg.DfsRows

open Agafonov.Holzer Agafonov.Holzer.Alg Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

/-- The operands of one arithmetic test, including intermediate bounds. -/
structure ScalarTerm (n W : ℕ) (ρ : Fin (Rn n) → ℕ) (expr : Ex (Rn n)) : Prop where
  regs : (envR n).RegsOk expr
  depth : Ex.dep expr ≤ 10
  cap : Ex.ok W ρ expr

theorem ScalarTerm.reg {W : ℕ} {ρ : Fin (Rn n) → ℕ} {d : Fin (Rn n)}
    (hd : (envR n).Plain d) (hW : ρ d ≤ W) : ScalarTerm n W ρ (.reg d) :=
  ⟨regsOk_reg _ hd, by change 1 ≤ 10; omega, hW⟩

theorem ScalarTerm.const {W : ℕ} {ρ : Fin (Rn n) → ℕ} {d : ℕ}
    (hW : d ≤ W) : ScalarTerm n W ρ (.const d) :=
  ⟨fun _ h => (List.not_mem_nil h).elim, by change 1 ≤ 10; omega, hW⟩

theorem ltGuard_safe {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    (ha : ScalarTerm n W ρ a) (hb : ScalarTerm n W ρ b) :
    RowCalc.Safe W Z (.set (test n) (.sub b a)) ρ := by
  refine ⟨plain_ge (by omega) (by omega), ?_, ?_, hb.cap, ha.cap⟩
  · intro r hr
    simp only [Ex.regs, List.mem_append] at hr
    exact hr.elim (hb.regs r) (ha.regs r)
  · have hda := ha.depth
    have hdb := hb.depth
    simp only [Ex.dep, envR, max_le_iff]
    omega

theorem RowCorrect.ltYes {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {yes no : RowCalc n} {out}
    (ha : ScalarTerm n W ρ a) (hb : ScalarTerm n W ρ b)
    (h : Ex.eval ρ a < Ex.eval ρ b)
    (hy : RowCorrect n W Z yes (upd ρ (test n) (Ex.eval ρ b - Ex.eval ρ a)) out) :
    RowCorrect n W Z (branchLt a b yes no) ρ out := by
  refine ⟨branchLt_safe_true h (ltGuard_safe ha hb) hy.1, ?_⟩
  rw [branchLt_true h]
  exact hy.2

theorem RowCorrect.ltNo {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {yes no : RowCalc n} {out}
    (ha : ScalarTerm n W ρ a) (hb : ScalarTerm n W ρ b)
    (h : Ex.eval ρ b ≤ Ex.eval ρ a)
    (hn : RowCorrect n W Z no (upd ρ (test n) 0) out) :
    RowCorrect n W Z (branchLt a b yes no) ρ out := by
  refine ⟨branchLt_safe_false h (ltGuard_safe ha hb) hn.1, ?_⟩
  rw [branchLt_false h]
  exact hn.2

/-- The three arithmetic assignments made when splitting a state number. -/
def splitRegs (n : ℕ) (delta width : ℕ) (ρ : Fin (Rn n) → ℕ) : Fin (Rn n) → ℕ :=
  upd (upd (upd ρ (offset n) delta) (vertex n) (delta / width)) (port n) (delta % width)

theorem splitRow_spec {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {base : Fin (Rn n)}
    {divisor : Ex (Rn n)}
    (hb : (envR n).Plain base) (hbase : ρ base ≤ W) (hstate : ρ (rDfsState n) ≤ W)
    (hd : ScalarTerm n W ρ divisor) (hdpos : 0 < Ex.eval ρ divisor)
    (hdeps : ∀ r ∈ divisor.regs, r ≠ offset n ∧ r ≠ vertex n) :
    RowCalc.Safe W Z (splitRow base divisor) ρ ∧
      RowCalc.eval Z (splitRow base divisor) ρ =
        splitRegs n (ρ (rDfsState n) - ρ base) (Ex.eval ρ divisor) ρ := by
  let delta := ρ (rDfsState n) - ρ base
  let d := Ex.eval ρ divisor
  let ρa := upd ρ (offset n) delta
  let ρb := upd ρa (vertex n) (delta / d)
  have haOff : ρa (offset n) = delta := Function.update_self ..
  have hbOff : ρb (offset n) = delta := by
    simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using haOff
  have hdelta := (Nat.sub_le (ρ (rDfsState n)) (ρ base)).trans hstate
  have hfa : ∀ r ∈ divisor.regs, ρa r = ρ r := fun r hr =>
    Function.update_of_ne (hdeps r hr).1 _ _
  have hfb : ∀ r ∈ divisor.regs, ρb r = ρ r := fun r hr =>
    (Function.update_of_ne (hdeps r hr).2 _ _).trans (hfa r hr)
  have hdA : Ex.eval ρa divisor = d := Ex.eval_congr hfa
  have hdB : Ex.eval ρb divisor = d := Ex.eval_congr hfb
  have h1 : RowCalc.Safe W Z (.set (offset n) (.sub (.reg (rDfsState n)) (.reg base))) ρ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 4 ≤ 12; omega, hstate, hbase⟩
    intro r hr
    simp only [Ex.regs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · exact plain_ge (by omega) (by omega)
    · exact hb
  have dep : Ex.dep divisor ≤ 10 := hd.depth
  have h2 : RowCalc.Safe W Z (.set (vertex n) (.div (.reg (offset n)) divisor)) ρa := by
    refine ⟨plain_ge (by omega) (by omega), ?_, ?_,
      reg_eq_ok haOff hdelta, Ex.ok_congr (fun r hr => (hfa r hr).symm) hd.cap, hdA.symm ▸ hdpos⟩
    · intro r hr
      simp only [Ex.regs, List.cons_append, List.nil_append, List.mem_cons] at hr
      rcases hr with rfl | h
      · exact plain_ge (by omega) (by omega)
      · exact hd.regs r h
    · simp only [Ex.dep, envR, max_le_iff]
      omega
  have h3 : RowCalc.Safe W Z (.set (port n) (.mod (.reg (offset n)) divisor)) ρb := by
    refine ⟨plain_ge (by omega) (by omega), ?_, ?_,
      reg_eq_ok hbOff hdelta, Ex.ok_congr (fun r hr => (hfb r hr).symm) hd.cap, hdB.symm ▸ hdpos⟩
    · intro r hr
      simp only [Ex.regs, List.cons_append, List.nil_append, List.mem_cons] at hr
      rcases hr with rfl | h
      · exact plain_ge (by omega) (by omega)
      · exact hd.regs r h
    · simp only [Ex.dep, envR, max_le_iff]
      omega
  constructor
  · unfold splitRow
    refine ⟨h1, h2, ?_⟩
    change RowCalc.Safe W Z _ (upd ρa (vertex n) (ρa (offset n) / Ex.eval ρa divisor))
    rw [haOff, hdA]
    exact h3
  · simp only [splitRow, RowCalc.eval, Ex.eval]
    let f := fun x : Fin (Rn n) → ℕ => upd x (port n) (x (offset n) % Ex.eval x divisor)
    change f (upd ρa (vertex n) (ρa (offset n) / Ex.eval ρa divisor)) = _
    rw [haOff, hdA]
    change upd ρb (port n) (ρb (offset n) % Ex.eval ρb divisor) = _
    rw [hbOff, hdB]
    rfl

theorem PhaseRegs.split {e δ w : ℕ} {v : Fin (n + 1) → Fin 3} {ρ : Fin (Rn n) → ℕ}
    (h : PhaseRegs n e v ρ) : PhaseRegs n e v (splitRegs n δ w ρ) :=
  ((h.update (d := 77) (by omega) (by simp)).update (d := 72) (by omega) (by simp)).update
    (d := 73) (by omega) (by simp)

theorem split_vertex (δ w : ℕ) (ρ : Fin (Rn n) → ℕ) :
    splitRegs n δ w ρ (vertex n) = δ / w := by
  simp (disch := omega) [splitRegs, Function.update_apply, rg_eq_iff]

theorem split_port (δ w : ℕ) (ρ : Fin (Rn n) → ℕ) :
    splitRegs n δ w ρ (port n) = δ % w := Function.update_self ..

/-- Registers preserved by interval tests. -/
structure QueryRegs (n e : ℕ) (i : Fin (rowCount n e)) (v : Fin (n + 1) → Fin 3)
    (ρ : Fin (Rn n) → ℕ) : Prop where
  phase : PhaseRegs n e v ρ
  state : ρ (rDfsState n) = i.val
  clean : Ex.Clean (envR n) 0 ρ

theorem QueryRegs.test {e x : ℕ} {i : Fin (rowCount n e)} {v : Fin (n + 1) → Fin 3}
    {ρ : Fin (Rn n) → ℕ} (h : QueryRegs n e i v ρ) : QueryRegs n e i v (upd ρ (test n) x) := by
  refine ⟨h.phase.update (by omega) (by simp), ?_, clean_updP h.clean (plain_ge (by omega) (by omega)) _⟩
  simpa (disch := omega) [Function.update_apply, rg_eq_iff] using h.state

theorem QueryRegs.stateTerm {W Z e : ℕ} {i : Fin (rowCount n e)} {v : Fin (n + 1) → Fin 3}
    {ρ : Fin (Rn n) → ℕ} (h : QueryRegs n e i v ρ) (hb : RowBounds n W Z e) :
    ScalarTerm n W ρ (.reg (rDfsState n)) :=
  ScalarTerm.reg (plain_ge (by omega) (by omega)) (h.state.symm ▸ i.isLt.le.trans (hb.count.trans hb.zle))

theorem QueryRegs.enterLimit {W Z e : ℕ} {i : Fin (rowCount n e)} {v : Fin (n + 1) → Fin 3}
    {ρ : Fin (Rn n) → ℕ} (h : QueryRegs n e i v ρ) (hb : RowBounds n W Z e) :
    ScalarTerm n W ρ (.add (.const 3) (.add (.reg (rQ n)) (.const 1))) := by
  have hscan : 3 + sourceCount e + sourceCount e ≤ W :=
    (scan_le_P n e).trans (hb.count.trans hb.zle)
  refine ⟨by simp (disch := omega) [Env.RegsOk, Ex.regs, plain_lt], by change 5 ≤ 10; omega, ?_⟩
  simp only [Ex.ok, Ex.eval, h.phase.count]
  change 3 + (codeQ e + 1) + (codeQ e + 1) ≤ W at hscan
  omega

theorem search_state_flatten (base i d : ℕ) (h : base ≤ i) :
    base + ((i - base) / d * d + (i - base) % d) = i := by
  have hsplit : (i - base) / d * d + (i - base) % d = i - base := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  rw [hsplit]
  omega

theorem transform_act_at {e : ℕ} {i : ℕ} (c : SearchState n e) (v : Fin (n + 1) → Fin 3)
    (h : (dfsStateNumber c).val = i) :
    (transformTable (n + 1) e).act i v = searchAction e c v := by
  rw [← h]
  exact transformTable_act e c v

theorem dispatchScan_spec {W Z e : ℕ} {i : Fin (rowCount n e)} {v : Fin (n + 1) → Fin 3}
    {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e) (p : QueryRegs n e i v ρ)
    (hlo : dfsScanBase (sourceCount e) ≤ i.val)
    (hhi : i.val < dfsProbeBase (sourceCount e) (portCount n e)) :
    RowCorrect n W Z (.seq (splitRow (scanBase n) (.add (.reg (ports n)) (.const 1)))
      (branchLt (.reg (port n)) (.reg (ports n)) scanPort scanEnd)) ρ
      ((transformTable (n + 1) e).act i.val v) := by
  let delta := i.val - dfsScanBase (sourceCount e)
  let d := portCount n e + 1
  have hdelta : delta < sourceCount e * d := by
    unfold dfsProbeBase at hhi
    change i.val - dfsScanBase (sourceCount e) < sourceCount e * (portCount n e + 1)
    omega
  let a : SourceState e := ⟨delta / d, Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hdelta)⟩
  let j : Fin (portCount n e + 1) := ⟨delta % d, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hid : (dfsStateNumber (DState.scan a j)).val = i.val :=
    search_state_flatten (dfsScanBase (sourceCount e)) i.val d hlo
  rw [transform_act_at (.scan a j) v hid]
  have hbW : portCount n e + 1 ≤ W := (bSucc_le_P n e).trans (h.count.trans h.zle)
  have hbase : ρ (scanBase n) ≤ W := p.phase.scan.symm ▸ (scan_le_P n e).trans (h.count.trans h.zle)
  let expr : Ex (Rn n) := .add (.reg (ports n)) (.const 1)
  have hExpr : ScalarTerm n W ρ expr := by
    refine ⟨by simp (disch := omega) [expr, Env.RegsOk, Ex.regs, plain_ge], by change 4 ≤ 10; omega, ?_⟩
    simp only [expr, Ex.ok, Ex.eval, p.phase.ports]
    omega
  have hd : Ex.eval ρ expr = d := by simp only [expr, Ex.eval, p.phase.ports, d]
  obtain ⟨hSafe, hEq⟩ := splitRow_spec (Z := Z) (base := scanBase n) (divisor := expr)
    (plain_ge (by omega) (by omega)) hbase (p.stateTerm h).cap hExpr (hd.symm ▸ Nat.succ_pos _)
    (by
      intro r hr
      simp [expr, Ex.regs] at hr
      subst r
      exact ⟨rg_ne (by omega) (by omega) (by omega), rg_ne (by omega) (by omega) (by omega)⟩)
  let ρa := splitRegs n delta d ρ
  have hSplit : RowCalc.eval Z (splitRow (scanBase n) expr) ρ = ρa := by
    rw [hEq, p.state, p.phase.scan, hd]
  have qa : PhaseRegs n e v ρa := p.phase.split
  have ha : ρa (vertex n) = a.val := split_vertex ..
  have hj : ρa (port n) = j.val := split_port ..
  have hca : Ex.Clean (envR n) 0 ρa := by
    rw [← hSplit]
    exact RowCalc.eval_clean _ ρ p.clean hSafe
  apply RowCorrect.seq hSafe
  rw [hSplit]
  have hjTerm : ScalarTerm n W ρa (.reg (port n)) :=
    ScalarTerm.reg (plain_ge (by omega) (by omega)) (hj.symm ▸ j.isLt.le.trans hbW)
  have hbTerm : ScalarTerm n W ρa (.reg (ports n)) :=
    ScalarTerm.reg (plain_ge (by omega) (by omega)) (qa.ports.symm ▸ (Nat.le_succ _).trans hbW)
  by_cases hscan : j.val < portCount n e
  · have ht : Ex.eval ρa (.reg (port n)) < Ex.eval ρa (.reg (ports n)) := by
      simpa only [Ex.eval, hj, qa.ports] using hscan
    apply RowCorrect.ltYes hjTerm hbTerm ht
    let ρb := upd ρa (test n) (Ex.eval ρa (.reg (ports n)) - Ex.eval ρa (.reg (port n)))
    let j' : SourcePort n e := ⟨j.val, hscan⟩
    have hqb : PortRegs n e v a j' ρb := by
      refine ⟨qa.update (by omega) (by simp), ?_, ?_⟩
      · simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using ha
      · simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using hj
    have hcb : Ex.Clean (envR n) 0 ρb := clean_updP hca (plain_ge (by omega) (by omega)) _
    have hsame : scanPortIndex j' = j := Fin.ext rfl
    simpa only [hsame] using scanPort_spec h hqb hcb
  · have ht : Ex.eval ρa (.reg (ports n)) ≤ Ex.eval ρa (.reg (port n)) := by
      simp only [Ex.eval, hj, qa.ports]
      omega
    apply RowCorrect.ltNo hjTerm hbTerm ht
    let ρb := upd ρa (test n) 0
    have hb : PhaseRegs n e v ρb := qa.update (by omega) (by simp)
    have hv : ρb (vertex n) = a.val := by
      simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using ha
    have hcb : Ex.Clean (envR n) 0 ρb := clean_updP hca (plain_ge (by omega) (by omega)) _
    have hsame : scanEndIndex n e = j := by
      apply Fin.ext
      have jlt := j.isLt
      change portCount n e = j.val
      omega
    simpa only [hsame] using scanEnd_spec h hb hv hcb

theorem dispatchProbe_spec {W Z e : ℕ} {i : Fin (rowCount n e)} {v : Fin (n + 1) → Fin 3}
    {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e) (p : QueryRegs n e i v ρ)
    (hlo : dfsProbeBase (sourceCount e) (portCount n e) ≤ i.val) :
    RowCorrect n W Z (.seq (splitRow (probeBase n) (.reg (ports n))) probePort) ρ
      ((transformTable (n + 1) e).act i.val v) := by
  let base := dfsProbeBase (sourceCount e) (portCount n e)
  let delta := i.val - base
  let d := portCount n e
  have hi := i.isLt
  have hdelta : delta < sourceCount e * d := by
    change i.val < dfsProbeBase (sourceCount e) (portCount n e) + sourceCount e * portCount n e at hi
    change i.val - dfsProbeBase (sourceCount e) (portCount n e) < sourceCount e * portCount n e
    omega
  let a : SourceState e := ⟨delta / d, Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hdelta)⟩
  let j : SourcePort n e := ⟨delta % d, Nat.mod_lt _ (b_pos n e)⟩
  have hid : (dfsStateNumber (DState.probe a j)).val = i.val :=
    search_state_flatten base i.val d hlo
  rw [transform_act_at (.probe a j) v hid]
  have hbW := (Nat.le_succ (portCount n e)).trans ((bSucc_le_P n e).trans (h.count.trans h.zle))
  have hbase : ρ (probeBase n) ≤ W := p.phase.probe.symm ▸ (probe_le_P n e).trans (h.count.trans h.zle)
  have hp : ScalarTerm n W ρ (.reg (ports n)) :=
    ScalarTerm.reg (plain_ge (by omega) (by omega)) (p.phase.ports.symm ▸ hbW)
  have hdp : 0 < Ex.eval ρ (.reg (ports n)) := by
    change 0 < ρ (ports n)
    rw [p.phase.ports]
    exact b_pos n e
  obtain ⟨hSafe, hEq⟩ := splitRow_spec (Z := Z) (base := probeBase n) (divisor := .reg (ports n))
    (plain_ge (by omega) (by omega)) hbase (p.stateTerm h).cap hp hdp (by
      intro r hr
      simp [Ex.regs] at hr
      subst r
      exact ⟨rg_ne (by omega) (by omega) (by omega), rg_ne (by omega) (by omega) (by omega)⟩)
  let ρa := splitRegs n delta d ρ
  have hSplit : RowCalc.eval Z (splitRow (probeBase n) (.reg (ports n))) ρ = ρa := by
    rw [hEq]
    simp only [Ex.eval, p.state, p.phase.probe, p.phase.ports, ρa, delta, base, d]
  have qa : PhaseRegs n e v ρa := p.phase.split
  have ha : ρa (vertex n) = a.val := split_vertex ..
  have hj : ρa (port n) = j.val := split_port ..
  have hca : Ex.Clean (envR n) 0 ρa := by
    rw [← hSplit]
    exact RowCalc.eval_clean _ ρ p.clean hSafe
  apply RowCorrect.seq hSafe
  rw [hSplit]
  exact probePort_spec h ⟨qa, ha, hj⟩ hca


theorem smallStates_spec {W Z e : ℕ} {i : Fin (rowCount n e)} {v : Fin (n + 1) → Fin 3}
    {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e) (p : QueryRegs n e i v ρ)
    (hi : i.val < 3) :
    RowCorrect n W Z
      (.ifZ (rDfsState n) (emitRow (.add (.const 3) (.reg (rQ n))) (constMoves 0)) absentRow)
      ρ ((transformTable (n + 1) e).act i.val v) := by
  by_cases h0 : i.val = 0
  · apply RowCorrect.ifZ_yes (p.state.trans h0)
    rw [transform_act_at (.init : SearchState n e) v h0.symm]
    exact initRow_spec h ρ v p.phase.count
  · apply RowCorrect.ifZ_no (fun h₀ => h0 (p.state.symm.trans h₀))
    have he : i.val = 1 ∨ i.val = 2 := by omega
    rcases he with h1 | h2
    · rw [transform_act_at (.yes : SearchState n e) v h1.symm]
      exact absentRow_spec ρ
    · rw [transform_act_at (.no : SearchState n e) v h2.symm]
      exact absentRow_spec ρ

/-- The row calculation computes one action of the transformed table. -/
theorem dfsRow_spec {W Z e : ℕ} (h : RowBounds n W Z e)
    (i : Fin (rowCount n e)) (v : Fin (n + 1) → Fin 3) (ρ : Fin (Rn n) → ℕ)
    (hc : Ex.Clean (envR n) 0 ρ) (he : ρ (rE0 n) = e) (hq : ρ (rQ n) = codeQ e)
    (hs : ρ (rDfsState n) = i.val) (hv : ρ (rDfsView n) = viewIdx v) :
    RowCorrect n W Z dfsRow ρ ((transformTable (n + 1) e).act i.val v) := by
  obtain ⟨hBounds, hEq⟩ := phaseBounds_spec h ρ hq
  unfold dfsRow
  apply RowCorrect.seq hBounds
  rw [hEq]
  let ρa := phaseRegs n e ρ
  have ha : QueryRegs n e i v ρa := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa (disch := omega) [ρa, phaseRegs, Function.update_apply, rg_eq_iff] using he
    · simpa (disch := omega) [ρa, phaseRegs, Function.update_apply, rg_eq_iff] using hq
    · simpa (disch := omega) [ρa, phaseRegs, Function.update_apply, rg_eq_iff] using hv
    · simp (disch := omega) [ρa, phaseRegs, Function.update_apply, rg_eq_iff]
    · simp (disch := omega) [ρa, phaseRegs, Function.update_apply, rg_eq_iff]
    · exact Function.update_self ..
    · simpa (disch := omega) [ρa, phaseRegs, Function.update_apply, rg_eq_iff] using hs
    · change Ex.Clean (envR n) 0 (phaseRegs n e ρ)
      rw [← hEq]
      exact RowCalc.eval_clean _ ρ hc hBounds
  have h3 : 3 ≤ W := by have := h.small; have := h.zle; omega
  have hterm : ScalarTerm n W ρa (.const 3) := ScalarTerm.const h3
  by_cases hSmall : i.val < 3
  · have hlt : Ex.eval ρa (.reg (rDfsState n)) < Ex.eval ρa (.const 3) := by
      simpa only [Ex.eval, ha.state] using hSmall
    exact RowCorrect.ltYes (ha.stateTerm h) hterm hlt (smallStates_spec h ha.test hSmall)
  · have hge : Ex.eval ρa (.const 3) ≤ Ex.eval ρa (.reg (rDfsState n)) := by
      simp only [Ex.eval, ha.state]
      omega
    apply RowCorrect.ltNo (ha.stateTerm h) hterm hge
    let ρb := upd ρa (test n) 0
    have hb : QueryRegs n e i v ρb := ha.test
    let limit : Ex (Rn n) := .add (.const 3) (.add (.reg (rQ n)) (.const 1))
    have hLimit : Ex.eval ρb limit = 3 + sourceCount e := by
      simp only [limit, Ex.eval, hb.phase.count]
    by_cases hEnter : i.val < 3 + sourceCount e
    · have hlt : Ex.eval ρb (.reg (rDfsState n)) < Ex.eval ρb limit := by
        simpa only [Ex.eval, hb.state, hLimit] using hEnter
      apply RowCorrect.ltYes (hb.stateTerm h) (hb.enterLimit h) hlt
      let ρc := upd ρb (test n) (Ex.eval ρb limit - Ex.eval ρb (.reg (rDfsState n)))
      have hC : QueryRegs n e i v ρc := hb.test
      let s : SourceState e := ⟨i.val - 3, by omega⟩
      have hn : (dfsStateNumber (DState.enter s : SearchState n e)).val = i.val := by
        change 3 + (i.val - 3) = i.val
        omega
      rw [transform_act_at (.enter s) v hn]
      exact enterRow_spec h ρc v hC.phase s (hC.state.trans hn.symm)
    · have hge' : Ex.eval ρb limit ≤ Ex.eval ρb (.reg (rDfsState n)) := by
        simp only [Ex.eval, hLimit, hb.state]
        omega
      apply RowCorrect.ltNo (hb.stateTerm h) (hb.enterLimit h) hge'
      let ρc := upd ρb (test n) 0
      have hC : QueryRegs n e i v ρc := hb.test
      have hScanTerm : ScalarTerm n W ρc (.reg (scanBase n)) :=
        ScalarTerm.reg (plain_ge (by omega) (by omega))
          (hC.phase.scan.symm ▸ (scan_le_P n e).trans (h.count.trans h.zle))
      by_cases hTest : i.val < dfsScanBase (sourceCount e)
      · have ht : Ex.eval ρc (.reg (rDfsState n)) < Ex.eval ρc (.reg (scanBase n)) := by
          simpa only [Ex.eval, hC.state, hC.phase.scan] using hTest
        apply RowCorrect.ltYes (hC.stateTerm h) hScanTerm ht
        let ρd := upd ρc (test n) (Ex.eval ρc (.reg (scanBase n)) - Ex.eval ρc (.reg (rDfsState n)))
        have hD : QueryRegs n e i v ρd := hC.test
        let s : SourceState e := ⟨i.val - (3 + sourceCount e), by unfold dfsScanBase at hTest; omega⟩
        have hn : (dfsStateNumber (DState.testL s : SearchState n e)).val = i.val := by
          change 3 + sourceCount e + (i.val - (3 + sourceCount e)) = i.val
          omega
        rw [transform_act_at (.testL s) v hn]
        exact testLeftRow_spec h ρd v hD.phase s (hD.state.trans hn.symm)
      · have ht : Ex.eval ρc (.reg (scanBase n)) ≤ Ex.eval ρc (.reg (rDfsState n)) := by
          simp only [Ex.eval, hC.state, hC.phase.scan]
          omega
        apply RowCorrect.ltNo (hC.stateTerm h) hScanTerm ht
        let ρd := upd ρc (test n) 0
        have hD : QueryRegs n e i v ρd := hC.test
        have hProbeTerm : ScalarTerm n W ρd (.reg (probeBase n)) :=
          ScalarTerm.reg (plain_ge (by omega) (by omega))
            (hD.phase.probe.symm ▸ (probe_le_P n e).trans (h.count.trans h.zle))
        by_cases hScan : i.val < dfsProbeBase (sourceCount e) (portCount n e)
        · have hp : Ex.eval ρd (.reg (rDfsState n)) < Ex.eval ρd (.reg (probeBase n)) := by
            simpa only [Ex.eval, hD.state, hD.phase.probe] using hScan
          exact RowCorrect.ltYes (hD.stateTerm h) hProbeTerm hp
            (dispatchScan_spec h hD.test (by omega) hScan)
        · have hp : Ex.eval ρd (.reg (probeBase n)) ≤ Ex.eval ρd (.reg (rDfsState n)) := by
            simp only [Ex.eval, hD.state, hD.phase.probe]
            omega
          exact RowCorrect.ltNo (hD.stateTerm h) hProbeTerm hp
            (dispatchProbe_spec h hD.test (by omega))

theorem rowCount_eq_totalStateCount (n e : ℕ) :
    rowCount n e = totalStateCount (n + 1) (codeQ e) :=
  dfsNumberSize_eq _ _

/-- One capped register command answers every well-formed row query and
leaves the position slots and the encoder's counters intact. -/
theorem dfsRow_uniform (n B : ℕ) : ∃ cmd : RMCmd (Rn n) n,
    ∀ W M Z e (i : Fin (rowCount n e)) (v : Fin (n + 1) → Fin 3) (s : RMState (Rn n) n),
    RMInv B W M s → RowBounds n W Z e → Ex.Clean (envR n) 0 s.reg →
    s.reg (rE0 n) = e → s.reg (rQ n) = codeQ e →
    s.reg (rDfsState n) = i.val → s.reg (rDfsView n) = viewIdx v →
    ∃ t, RMExec B W M cmd s t ∧ RowResult n ((transformTable (n + 1) e).act i.val v) t.reg ∧
      Ex.Clean (envR n) 0 t.reg ∧ t.slot = s.slot ∧ ∀ r, ¬ DfsRowWrites n r → t.reg r = s.reg r := by
  obtain ⟨cmd, hexec⟩ := dfsRow_exec n B
  refine ⟨cmd, fun W M Z e i v s hi hb hc he hq hs hv => ?_⟩
  obtain ⟨harith, hresult⟩ := dfsRow_spec hb i v s.reg hc he hq hs hv
  let t : RMState (Rn n) n := ⟨RowCalc.eval Z dfsRow s.reg, s.slot⟩
  refine ⟨t, hexec W M Z s.reg s.slot hi hc harith, hresult, ?_, rfl, ?_⟩
  · exact RowCalc.eval_clean _ s.reg hc harith
  · intro r hr
    exact dfsRow_preserves Z s.reg hr

#print axioms Agafonov.Holzer.Alg.DfsRows.ScalarTerm.reg
#print axioms Agafonov.Holzer.Alg.DfsRows.ScalarTerm.const
#print axioms Agafonov.Holzer.Alg.DfsRows.ltGuard_safe
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.ltYes
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.ltNo
#print axioms Agafonov.Holzer.Alg.DfsRows.splitRow_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.PhaseRegs.split
#print axioms Agafonov.Holzer.Alg.DfsRows.split_vertex
#print axioms Agafonov.Holzer.Alg.DfsRows.split_port
#print axioms Agafonov.Holzer.Alg.DfsRows.QueryRegs.test
#print axioms Agafonov.Holzer.Alg.DfsRows.QueryRegs.stateTerm
#print axioms Agafonov.Holzer.Alg.DfsRows.QueryRegs.enterLimit
#print axioms Agafonov.Holzer.Alg.DfsRows.search_state_flatten
#print axioms Agafonov.Holzer.Alg.DfsRows.transform_act_at
#print axioms Agafonov.Holzer.Alg.DfsRows.dispatchScan_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.dispatchProbe_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.smallStates_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.dfsRow_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.rowCount_eq_totalStateCount
#print axioms Agafonov.Holzer.Alg.DfsRows.dfsRow_uniform

end Agafonov.Holzer.Alg.DfsRows
