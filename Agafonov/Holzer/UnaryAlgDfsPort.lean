import Agafonov.Holzer.UnaryAlgDfsPhase

/-!
# Register actions for reverse-search ports

This module implements the numbered reverse search used in Holzer’s Theorem 17.

The port decoder reads the predecessor's source state and view. On a
defined predecessor row the query either advances to the next port or
probes the predecessor by reversing the move vector.
-/

namespace Agafonov.Holzer.Alg.DfsRows

open Agafonov.Holzer Agafonov.Holzer.Alg Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

theorem PhaseRegs.drained {e Z : ℕ} {v : Fin (n + 1) → Fin 3} {ρ : Fin (Rn n) → ℕ}
    (h : PhaseRegs n e v ρ) : PhaseRegs n e v (RowCalc.eval Z drainedRow ρ) := by
  apply h.congr
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  exact drained_frame Z ρ (drain_keeps_scalar (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem PhaseRegs.readPort {e j : ℕ} {v : Fin (n + 1) → Fin 3} {ρ : Fin (Rn n) → ℕ}
    (h : PhaseRegs n e v ρ) : PhaseRegs n e v (portRegs n j ρ) :=
  (h.update (d := 0) (by omega) (by simp)).update (d := 7) (by omega) (by simp)

theorem portRegs_vertex (j : ℕ) (ρ : Fin (Rn n) → ℕ) :
    portRegs n j ρ (vertex n) = ρ (vertex n) := by
  simp (disch := omega) [portRegs, Function.update_apply, rg_eq_iff]

theorem portRegs_port (j : ℕ) (ρ : Fin (Rn n) → ℕ) :
    portRegs n j ρ (port n) = ρ (port n) := by
  simp (disch := omega) [portRegs, Function.update_apply, rg_eq_iff]

theorem portRegs_sourceState (j : ℕ) (ρ : Fin (Rn n) → ℕ) :
    portRegs n j ρ (rS n) = j / viewCount n := by
  simp (disch := omega) [portRegs, Function.update_apply, rg_eq_iff]

theorem portRegs_sourceView (j : ℕ) (ρ : Fin (Rn n) → ℕ) :
    portRegs n j ρ (rV n) = j % viewCount n := Function.update_self ..

theorem drained_vertex (Z : ℕ) (ρ : Fin (Rn n) → ℕ) :
    RowCalc.eval Z drainedRow ρ (vertex n) = ρ (vertex n) :=
  drained_frame Z ρ (drain_keeps_scalar (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem drained_port (Z : ℕ) (ρ : Fin (Rn n) → ℕ) :
    RowCalc.eval Z drainedRow ρ (port n) = ρ (port n) :=
  drained_frame Z ρ (drain_keeps_scalar (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem reverseMove_ok {W : ℕ} {ρ : Fin (Rn n) → ℕ}
    (m : Fin (n + 1) → Fin 3) (hW : 2 ≤ W)
    (hm : ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val) :
    ∀ i : Fin (n + 1), (envR n).RegsOk (reverseMove (n := n) i.val) ∧
      Ex.dep (reverseMove (n := n) i.val) ≤ 4 ∧ Ex.ok W ρ (reverseMove (n := n) i.val) ∧
      illegal n ∉ (reverseMove (n := n) i.val).regs ∧ Ex.eval ρ (reverseMove (n := n) i.val) = (negM m i).val := by
  intro i
  obtain ⟨hregs, _, hok, hfree, hv⟩ := ordinaryMoves_ok m hW hm i
  refine ⟨?_, by change 4 ≤ 4; omega, ⟨hW, hok⟩, ?_, ?_⟩
  · simpa only [reverseMove, Env.RegsOk, Ex.regs, List.nil_append] using hregs
  · simpa only [reverseMove, Ex.regs, List.nil_append] using hfree
  · change 2 - Ex.eval ρ (ordinaryMoves i.val) = _
    rw [hv]
    exact (sub_two_val (m i)).symm

theorem reversedMoves_run {W Z : ℕ} (ρ : Fin (Rn n) → ℕ)
    (m : Fin (n + 1) → Fin 3) (hW : 2 ≤ W)
    (hm : ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val) :
    RowCalc.Safe W Z reversedMoves ρ ∧
      ∀ h : Fin (n + 1), RowCalc.eval Z reversedMoves ρ (rMv n h.val) = (negM m h).val := by
  obtain ⟨hs, he⟩ := setMoves_spec (W := W) (Z := Z) reverseMove ρ
    (by
      intro j hj r hr i hi
      simp [reverseMove, ordinaryMoves, Ex.regs] at hr
      subst r
      exact rMv_distinct hj (by omega) (by omega))
    (by
      intro j hj
      obtain ⟨hr, hd, hk, _, _⟩ := reverseMove_ok m hW hm ⟨j, hj⟩
      exact ⟨hr, hd.trans (by change 4 ≤ 12; omega), hk⟩)
  exact ⟨hs, fun h => (he h).trans (reverseMove_ok m hW hm h).2.2.2.2⟩

/-- Common register fields at a scan or probe of an ordinary port. -/
structure PortRegs (n e : ℕ) (v : Fin (n + 1) → Fin 3)
    (s : SourceState e) (j : SourcePort n e) (ρ : Fin (Rn n) → ℕ) : Prop where
  phase : PhaseRegs n e v ρ
  vertex : ρ (DfsRows.vertex n) = s.val
  port : ρ (DfsRows.port n) = j.val

theorem PortRegs.read {e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : PortRegs n e v s j ρ) :
    PortRegs n e v s j (portRegs n j.val ρ) :=
  ⟨h.phase.readPort, (portRegs_vertex _ _).trans h.vertex, (portRegs_port _ _).trans h.port⟩

theorem PortRegs.drain {e Z : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : PortRegs n e v s j ρ) :
    PortRegs n e v s j (RowCalc.eval Z drainedRow ρ) :=
  ⟨h.phase.drained, (drained_vertex _ _).trans h.vertex, (drained_port _ _).trans h.port⟩

theorem PortRegs.updateTest {e b : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : PortRegs n e v s j ρ) :
    PortRegs n e v s j (upd ρ (test n) b) := by
  refine ⟨h.phase.update (by omega) (by simp), ?_, ?_⟩
  · simpa (disch := omega) [Function.update_apply, rg_eq_iff] using h.vertex
  · simpa (disch := omega) [Function.update_apply, rg_eq_iff] using h.port

theorem PortRegs.markerCheck {e Z : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : PortRegs n e v s j ρ)
    (vr : Fin (Rn n)) (m : ℕ → Ex (Rn n)) :
    PortRegs n e v s j (RowCalc.eval Z (checkMoves vr m) ρ) :=
  ⟨h.phase.markerCheck _ _,
    (checkMoves_frame Z ρ _ _ (rg_ne (by omega) (by omega) (by omega))).trans h.vertex,
    (checkMoves_frame Z ρ _ _ (rg_ne (by omega) (by omega) (by omega))).trans h.port⟩

/-- The scan successor after finishing an ordinary port. -/
def nextPort {e : ℕ} (j : SourcePort n e) : Fin (portCount n e + 1) :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem scanNext_terms {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e)
    (p : PortRegs n e v s j ρ) :
    let dst := scanIndex (.reg (vertex n)) (.add (.reg (port n)) (.const 1))
    (envR n).RegsOk dst ∧ Ex.dep dst ≤ (envR n).D ∧
      Ex.ok W (upd ρ (rDef n) 1) dst ∧ Ex.eval (upd ρ (rDef n) 1) dst =
        (dfsStateNumber (DState.scan s (nextPort j))).val := by
  let σ := upd ρ (rDef n) 1
  have f' : PhaseRegs n e v σ := p.phase.update (by omega) (by simp)
  have hs : σ (vertex n) = s.val := by
    simpa (disch := omega) [σ, Function.update_apply, rg_eq_iff] using p.vertex
  have hj : σ (port n) = j.val := by
    simpa (disch := omega) [σ, Function.update_apply, rg_eq_iff] using p.port
  have hsW := s.isLt.le.trans ((Q_le_P n e).trans (h.count.trans h.zle))
  have hpW := (bSucc_le_P n e).trans (h.count.trans h.zle)
  have hjW : j.val + 1 ≤ W := (Nat.succ_le_succ j.isLt.le).trans hpW
  obtain ⟨hok, hv⟩ := scanIndex_spec (W := W) (ρ := σ) (s := s) (port := nextPort j)
    (a := .reg (vertex n)) (j := .add (.reg (port n)) (.const 1)) hs
    (by simp only [Ex.eval, hj, nextPort]) f'.scan f'.ports (reg_eq_ok hs hsW)
    (by simp only [Ex.ok, Ex.eval, hj]; omega) hpW (h.number_le (.scan s (nextPort j)))
  exact ⟨by simp (disch := omega) [scanIndex, Env.RegsOk, Ex.regs, plain_ge], by change 6 ≤ 12; omega, hok, hv⟩

theorem scanNext_const {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e)
    (p : PortRegs n e v s j ρ) :
    RowCorrect n W Z (scanNext (constMoves 1)) ρ
      (some ((dfsStateNumber (.scan s (nextPort j))).val, fun _ => 1)) := by
  obtain ⟨ha, hd, hk, hv⟩ := scanNext_terms h p
  exact emitConst_spec ρ _ _ 1 h.two_le ha hd hk hv

theorem scanNext_keep {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e)
    (p : PortRegs n e v s j ρ) (m : Fin (n + 1) → Fin 3)
    (hm : ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val) :
    RowCorrect n W Z (scanNext .skip) ρ
      (some ((dfsStateNumber (.scan s (nextPort j))).val, m)) := by
  obtain ⟨ha, hd, hk, hv⟩ := scanNext_terms h p
  exact keepMoves_spec ρ _ _ m (by have := h.two_le; omega) ha hd hk hv hm

theorem emitProbe_reverse {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e)
    (p : PortRegs n e v s j ρ) (m : Fin (n + 1) → Fin 3)
    (hm : ∀ h : Fin (n + 1), ρ (rMv n h.val) = (m h).val) :
    RowCorrect n W Z (emitRow (probeIndex (.reg (vertex n)) (.reg (port n))) reversedMoves) ρ
      (some ((dfsStateNumber (.probe s j)).val, negM m)) := by
  let σ := upd ρ (rDef n) 1
  have f' : PhaseRegs n e v σ := p.phase.update (by omega) (by simp)
  have hs : σ (vertex n) = s.val := by
    simpa (disch := omega) [σ, Function.update_apply, rg_eq_iff] using p.vertex
  have hj : σ (port n) = j.val := by
    simpa (disch := omega) [σ, Function.update_apply, rg_eq_iff] using p.port
  have hsW := s.isLt.le.trans ((Q_le_P n e).trans (h.count.trans h.zle))
  have hpW := (Nat.le_succ _).trans ((bSucc_le_P n e).trans (h.count.trans h.zle))
  obtain ⟨hok, hv⟩ := probeIndex_spec (W := W) (ρ := σ) (s := s) (port := j)
    (a := .reg (vertex n)) (j := .reg (port n)) hs hj f'.probe f'.ports (reg_eq_ok hs hsW)
    (reg_eq_ok hj (j.isLt.le.trans hpW)) hpW (h.number_le (.probe s j))
  let d := (dfsStateNumber (.probe s j)).val
  have hmv : ∀ i : Fin (n + 1), emittedRegs ρ d (rMv n i.val) = (m i).val := by
    intro i
    simp only [emittedRegs, Function.update_of_ne (outputMove_ne i.isLt (by omega : 9 < 80)),
      Function.update_of_ne (outputMove_ne i.isLt (by omega : 8 < 80))]
    exact hm i
  obtain ⟨hsm, hmv'⟩ := reversedMoves_run (Z := Z) _ m h.two_le hmv
  exact emit_spec ρ _ d (negM m) reversedMoves (by have := h.two_le; omega)
    (by simp (disch := omega) [probeIndex, Env.RegsOk, Ex.regs, plain_ge]) (by change 5 ≤ 12; omega)
    hok hv (setMoves_not_writes (by omega)) (setMoves_not_writes (by omega)) hsm hmv'

/-- For a port query, the numbers read from registers agree with the abstract
predecessor state and view. -/
theorem port_drained_spec {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e)
    (p : PortRegs n e v s j ρ) (hc : Ex.Clean (envR n) 0 (portRegs n j.val ρ)) :
    RowCorrect n W Z drainedRow (portRegs n j.val ρ)
      ((searchSource n e).act (j.val / viewCount n) (viewOfIdx (n + 1) (j.val % viewCount n))) := by
  let sv : SourceState e := ⟨j.val / viewCount n, portA_lt (T := searchSource n e) j⟩
  let vv := viewOfIdx (n + 1) (j.val % viewCount n)
  have hv := viewIdx_viewOfIdx (k := n + 1) (Nat.mod_lt j.val (A_pos n))
  let ρa := portRegs n j.val ρ
  have q := p.read.phase
  have hlookup : LkH n W (ρa, Z) :=
    h.lookupFields _ hc sv vv q.code q.count (portRegs_sourceState _ _)
      ((portRegs_sourceView _ _).trans hv.symm)
  exact drainedRow_spec ρa vv hlookup q.code q.count (portRegs_sourceState _ _)
    ((portRegs_sourceView _ _).trans hv.symm) (Nat.le_of_lt_succ sv.isLt)

theorem searchSource_ok {W Z e : ℕ} (h : RowBounds n W Z e) : TabOk (searchSource n e) :=
  tbar_ok (flipFin_ok (codeTab_ok_of_pos _ _ h.positive))

theorem RowCorrect.eqBranch_yes {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} {r} (h : Ex.eval ρ a = Ex.eval ρ b)
    (ht : RowCalc.Safe W Z (.set (test n) (Ex.neq a b)) ρ)
    (hy : RowCorrect n W Z y (upd ρ (test n) 0) r) :
    RowCorrect n W Z (branchEq a b y z) ρ r := by
  obtain ⟨hSafe, hEq⟩ := branchEq_yes h ht hy.1
  refine ⟨hSafe, ?_⟩
  rw [hEq]
  exact hy.2

theorem RowCorrect.eqBranch_no {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} {a b : Ex (Rn n)}
    {y z : RowCalc n} {r} (h : Ex.eval ρ a ≠ Ex.eval ρ b)
    (ht : RowCalc.Safe W Z (.set (test n) (Ex.neq a b)) ρ)
    (hz : RowCorrect n W Z z (upd ρ (test n) (Ex.eval ρ (Ex.neq a b))) r) :
    RowCorrect n W Z (branchEq a b y z) ρ r := by
  obtain ⟨hSafe, hEq⟩ := branchEq_no h ht hz.1
  refine ⟨hSafe, ?_⟩
  rw [hEq]
  exact hz.2

/-- A port from the predecessor enumeration, read as a scan index. -/
def scanPortIndex {e : ℕ} (j : SourcePort n e) : Fin (portCount n e + 1) :=
  ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

theorem scanPort_spec {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ}
    (h : RowBounds n W Z e) (p : PortRegs n e v s j ρ) (hc : Ex.Clean (envR n) 0 ρ) :
    RowCorrect n W Z scanPort ρ (searchAction e (.scan s (scanPortIndex j)) v) := by
  obtain ⟨hread, hreadEq⟩ := readPort_spec h ρ j p.port
  unfold scanPort
  apply RowCorrect.seq hread
  rw [hreadEq]
  let ρa := portRegs n j.val ρ
  have hca : Ex.Clean (envR n) 0 ρa := by
    change Ex.Clean (envR n) 0 (portRegs n j.val ρ)
    rw [← hreadEq]
    exact RowCalc.eval_clean _ ρ hc hread
  obtain ⟨haSafe, haVal⟩ := port_drained_spec h p hca
  apply RowCorrect.seq haSafe
  let ρb := RowCalc.eval Z drainedRow ρa
  have pb : PortRegs n e v s j ρb := p.read.drain
  let vr := viewOfIdx (n + 1) (j.val % viewCount n)
  have hportLt : j.val < (searchSource n e).q * 3 ^ (n + 1) := j.isLt
  cases hact : (searchSource n e).act (j.val / viewCount n) vr with
  | none =>
      rw [show (searchSource n e).act (j.val / viewCount n)
        (viewOfIdx (n + 1) (j.val % viewCount n)) = none from hact] at haVal
      have hDef : ρb (rDef n) = 0 := haVal
      apply RowCorrect.ifZ_yes hDef
      simp only [searchAction, dfsAct, scanPortIndex, dif_pos hportLt, actScan, hact, vr, Option.map_some]
      exact scanNext_const h pb
  | some a =>
      rcases a with ⟨d, m⟩
      rw [show (searchSource n e).act (j.val / viewCount n)
        (viewOfIdx (n + 1) (j.val % viewCount n)) = some (d, m) from hact] at haVal
      obtain ⟨hDef, hDest, hMoves⟩ := haVal
      have hNonzero : ρb (rDef n) ≠ 0 := by
        rw [show ρb (rDef n) = 1 from hDef]
        exact Nat.one_ne_zero
      apply RowCorrect.ifZ_no hNonzero
      have hLegal : viewLegal vr m := tbar_viewLegal hact
      have hdQ := (searchSource_ok h).2.1 _ _ _ _ hact
      have hsW := s.isLt.le.trans ((Q_le_P n e).trans (h.count.trans h.zle))
      have hdW := hdQ.le.trans ((Q_le_P n e).trans (h.count.trans h.zle))
      have htest : RowCalc.Safe W Z (.set (test n)
          (Ex.neq (.reg (rDst n)) (.reg (vertex n)))) ρb :=
        branchEq_test (regsOk_reg _ (plain_lt (by omega)))
          (regsOk_reg _ (plain_ge (by omega) (by omega))) (by change 1 ≤ 10; omega) (by change 1 ≤ 10; omega)
          (reg_eq_ok hDest hdW) (reg_eq_ok pb.vertex hsW)
      by_cases he : d = s.val
      · have he' : Ex.eval ρb (.reg (rDst n)) = Ex.eval ρb (.reg (vertex n)) :=
          hDest.trans (he.trans pb.vertex.symm)
        apply RowCorrect.eqBranch_yes he' htest
        let ρc := upd ρb (test n) 0
        have pc : PortRegs n e v s j ρc := pb.updateTest
        have hmC (i : Fin (n + 1)) : ρc (rMv n i.val) = (m i).val := by
          simpa only [ρc, Function.update_of_ne (outputMove_ne i.isLt (by omega : 79 < 80))]
            using hMoves i
        obtain ⟨hCheck, hCheckResult⟩ := checkMoves_spec (Z := Z) ρc (rDfsView n) reverseMove v (negM m)
          (plain_ge (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
          pc.phase.view (h.views.trans h.zle) (by have := h.moveWidth; have := h.zle; omega)
          h.two_le (reverseMove_ok m h.two_le hmC)
        apply RowCorrect.seq hCheck
        let ρd := RowCalc.eval Z (checkMoves (rDfsView n) reverseMove) ρc
        have pd : PortRegs n e v s j ρd := pc.markerCheck _ _
        by_cases hVi : viewLegal v (negM m)
        · apply RowCorrect.ifZ_yes (hCheckResult.2 hVi)
          have hmD (i : Fin (n + 1)) : ρd (rMv n i.val) = (m i).val :=
            (checkMoves_frame Z ρc _ _ (outputMove_ne i.isLt (by omega : 78 < 80))).trans (hmC i)
          simp only [searchAction, dfsAct, scanPortIndex, dif_pos hportLt, actScan,
            hact, vr, he, hLegal, hVi, true_and, if_true, Option.map_some]
          exact emitProbe_reverse h pd m hmD
        · apply RowCorrect.ifZ_no (fun h0 => hVi (hCheckResult.1 h0))
          simp only [searchAction, dfsAct, scanPortIndex, dif_pos hportLt, actScan,
            hact, vr, he, hLegal, hVi, true_and, if_false, Option.map_some]
          exact scanNext_const h pd
      · have he' : Ex.eval ρb (.reg (rDst n)) ≠ Ex.eval ρb (.reg (vertex n)) :=
          fun hh => he (hDest.symm.trans (hh.trans pb.vertex))
        apply RowCorrect.eqBranch_no he' htest
        simp only [searchAction, dfsAct, scanPortIndex, dif_pos hportLt, actScan,
          hact, vr, he, false_and, if_false, Option.map_some]
        exact scanNext_const h pb.updateTest

theorem probePort_spec {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {j : SourcePort n e} {ρ : Fin (Rn n) → ℕ}
    (h : RowBounds n W Z e) (p : PortRegs n e v s j ρ) (hc : Ex.Clean (envR n) 0 ρ) :
    RowCorrect n W Z probePort ρ (searchAction e (.probe s j) v) := by
  obtain ⟨hread, hreadEq⟩ := readPort_spec h ρ j p.port
  unfold probePort
  apply RowCorrect.seq hread
  rw [hreadEq]
  let ρa := portRegs n j.val ρ
  have pa : PortRegs n e v s j ρa := p.read
  have hca : Ex.Clean (envR n) 0 ρa := by
    change Ex.Clean (envR n) 0 (portRegs n j.val ρ)
    rw [← hreadEq]
    exact RowCalc.eval_clean _ ρ hc hread
  let va := viewOfIdx (n + 1) (j.val % viewCount n)
  let sa : SourceState e := ⟨j.val / viewCount n, portA_lt (T := searchSource n e) j⟩
  have hvi : viewIdx va = j.val % viewCount n :=
    viewIdx_viewOfIdx (Nat.mod_lt j.val (A_pos n))
  have hvs : ρa (rV n) = viewIdx va := (portRegs_sourceView _ _).trans hvi.symm
  have hsS : ρa (rS n) = sa.val := portRegs_sourceState _ _
  have hVW := (viewIdx_lt (n + 1) v).le.trans (h.views.trans h.zle)
  have hAW := (viewIdx_lt (n + 1) va).le.trans (h.views.trans h.zle)
  have htest : RowCalc.Safe W Z (.set (test n)
      (Ex.neq (.reg (rV n)) (.reg (rDfsView n)))) ρa :=
    branchEq_test (regsOk_reg _ (plain_lt (by omega))) (regsOk_reg _ (plain_ge (by omega) (by omega)))
      (by change 1 ≤ 10; omega) (by change 1 ≤ 10; omega) (reg_eq_ok hvs hAW) (reg_eq_ok pa.phase.view hVW)
  by_cases hV : v = va
  · have hEq : Ex.eval ρa (.reg (rV n)) = Ex.eval ρa (.reg (rDfsView n)) := by
      simp only [Ex.eval, hvs, pa.phase.view, hV]
    apply RowCorrect.eqBranch_yes hEq htest
    let ρb := upd ρa (test n) 0
    have hsW : 3 + sa.val ≤ W := h.number_le (.enter sa)
    have hsB : upd ρb (rDef n) 1 (rS n) = sa.val := by
      simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using hsS
    have hemit := emitConst_spec (Z := Z) ρb (.add (.const 3) (.reg (rS n))) (3 + sa.val) 1
      h.two_le (by simp (disch := omega) [Env.RegsOk, Ex.regs, plain_lt]) (by change 4 ≤ 12; omega)
      (by simp only [Ex.ok, Ex.eval, hsB]; omega)
      (by simp only [Ex.eval, hsB])
    simp only [searchAction, dfsAct, actProbe, va, if_pos hV, Option.map_some, dfsStateNumber]
    exact hemit
  · have hn : Ex.eval ρa (.reg (rV n)) ≠ Ex.eval ρa (.reg (rDfsView n)) := by
      intro he
      apply hV
      apply viewIdx_inj (n + 1)
      exact pa.phase.view.symm.trans (he.symm.trans hvs)
    apply RowCorrect.eqBranch_no hn htest
    let ρb := upd ρa (test n) (Ex.eval ρa (Ex.neq (.reg (rV n)) (.reg (rDfsView n))))
    have pb : PortRegs n e v s j ρb := pa.updateTest
    have hcb : Ex.Clean (envR n) 0 ρb := clean_updP hca (plain_ge (by omega) (by omega)) _
    have hsb : ρb (rS n) = sa.val := by
      simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using hsS
    have hvb : ρb (rV n) = viewIdx va := by
      simpa (disch := omega) [ρb, Function.update_apply, rg_eq_iff] using hvs
    have hLk := h.lookupFields ρb hcb sa va pb.phase.code pb.phase.count hsb hvb
    obtain ⟨hSafe, hVal⟩ := drainedRow_spec ρb va hLk pb.phase.code pb.phase.count hsb hvb
      (by have := sa.isLt; change sa.val < codeQ e + 1 at this; omega)
    apply RowCorrect.seq hSafe
    let ρc := RowCalc.eval Z drainedRow ρb
    have pc : PortRegs n e v s j ρc := pb.drain
    cases hact : (searchSource n e).act sa.val va with
    | none =>
        change RowResult n ((searchSource n e).act sa.val va) ρc at hVal
        rw [hact] at hVal
        apply RowCorrect.ifZ_yes (show ρc (rDef n) = 0 from hVal)
        simp only [searchAction, dfsAct, actProbe, va, if_neg hV, hact, sa, Option.map_none]
        exact absentRow_spec ρc
    | some a =>
        rcases a with ⟨d, m⟩
        change RowResult n ((searchSource n e).act sa.val va) ρc at hVal
        rw [hact] at hVal
        have hDef : ρc (rDef n) = 1 := hVal.1
        apply RowCorrect.ifZ_no (show ρc (rDef n) ≠ 0 by omega)
        simp only [searchAction, dfsAct, actProbe, va, if_neg hV, hact, sa, Option.map_some]
        exact scanNext_keep h pc m hVal.2.2

/-- The last scan index is the sentinel for moving to the successor. -/
def scanEndIndex (n e : ℕ) : Fin (portCount n e + 1) :=
  ⟨portCount n e, Nat.lt_succ_self _⟩

theorem scanEnd_spec {W Z e : ℕ} {v : Fin (n + 1) → Fin 3} {s : SourceState e}
    {ρ : Fin (Rn n) → ℕ} (h : RowBounds n W Z e) (f : PhaseRegs n e v ρ)
    (hs : ρ (vertex n) = s.val) (hc : Ex.Clean (envR n) 0 ρ) :
    RowCorrect n W Z scanEnd ρ (searchAction e (.scan s (scanEndIndex n e)) v) := by
  have hQW := (Q_le_P n e).trans (h.count.trans h.zle)
  have hsW := s.isLt.le.trans hQW
  have hvW := (viewIdx_lt (n + 1) v).le.trans (h.views.trans h.zle)
  let ρa := upd ρ (rS n) s.val
  let ρb := upd ρa (rV n) (viewIdx v)
  have fa : PhaseRegs n e v ρa := f.update (d := 0) (by omega) (by simp)
  have fb : PhaseRegs n e v ρb := fa.update (d := 7) (by omega) (by simp)
  have hsA : RowCalc.Safe W Z (.set (rS n) (.reg (vertex n))) ρ :=
    ⟨plain_lt (by omega), regsOk_reg _ (plain_ge (by omega) (by omega)), by change 1 ≤ 12; omega, reg_eq_ok hs hsW⟩
  have hsB : RowCalc.Safe W Z (.set (rV n) (.reg (rDfsView n))) ρa :=
    ⟨plain_lt (by omega), regsOk_reg _ (plain_ge (by omega) (by omega)), by change 1 ≤ 12; omega, reg_eq_ok fa.view hvW⟩
  have hsa : RowCalc.eval Z (.set (rS n) (.reg (vertex n))) ρ = ρa := by
    simp only [RowCalc.eval, Ex.eval, hs, ρa]
  have hsb : RowCalc.eval Z (.set (rV n) (.reg (rDfsView n))) ρa = ρb := by
    simp only [RowCalc.eval, Ex.eval, fa.view, ρb]
  have hcb : Ex.Clean (envR n) 0 ρb :=
    clean_updP (clean_updP hc (plain_lt (by omega)) _) (plain_lt (by omega)) _
  have hbS : ρb (rS n) = s.val := by simp (disch := omega) [ρb, ρa, Function.update_apply, rg_eq_iff]
  have hbV : ρb (rV n) = viewIdx v := Function.update_self ..
  have hbvert : ρb (vertex n) = s.val := by
    simpa (disch := omega) [ρb, ρa, Function.update_apply, rg_eq_iff] using hs
  have hLk := h.lookupFields ρb hcb s v fb.code fb.count hbS hbV
  obtain ⟨hSafe, hVal⟩ := drainedRow_spec ρb v hLk fb.code fb.count hbS hbV
    (by have := s.isLt; change s.val < codeQ e + 1 at this; omega)
  unfold scanEnd
  apply RowCorrect.seq hsA
  rw [hsa]
  apply RowCorrect.seq hsB
  rw [hsb]
  apply RowCorrect.seq hSafe
  let ρc := RowCalc.eval Z drainedRow ρb
  have fc : PhaseRegs n e v ρc := fb.drained
  have hcv : ρc (vertex n) = s.val := (drained_vertex _ _).trans hbvert
  have hportEnd : ¬ portCount n e < (searchSource n e).q * 3 ^ (n + 1) := Nat.lt_irrefl _
  cases hact : (searchSource n e).act s.val v with
  | none =>
      change RowResult n ((searchSource n e).act s.val v) ρc at hVal
      rw [hact] at hVal
      apply RowCorrect.ifZ_yes (show ρc (rDef n) = 0 from hVal)
      simp only [searchAction, dfsAct, scanEndIndex, dif_neg hportEnd, actEnd, hact,
        Option.map_some, dfsStateNumber]
      exact emitNumeral (Z := Z) ρc 2 1 h.two_le h.two_le
  | some a =>
      rcases a with ⟨d, m⟩
      change RowResult n ((searchSource n e).act s.val v) ρc at hVal
      rw [hact] at hVal
      obtain ⟨hFlag, hDst, hMov⟩ := hVal
      apply RowCorrect.ifZ_no (show ρc (rDef n) ≠ 0 by omega)
      have hd := (searchSource_ok h).2.1 _ _ _ _ hact
      have hv := tbar_viewLegal hact
      let d' : SourceState e := ⟨d, hd⟩
      have hp := portNum_lt (T := searchSource n e) s v
      let j' : Fin (portCount n e + 1) :=
        ⟨s.val * viewCount n + viewIdx v + 1, Nat.succ_lt_succ hp⟩
      let σ := upd ρc (rDef n) 1
      have fσ : PhaseRegs n e v σ := fc.update (d := 8) (by omega) (by simp)
      have hdσ : σ (rDst n) = d := by
        simpa (disch := omega) [σ, Function.update_apply, rg_eq_iff] using hDst
      have hsσ : σ (vertex n) = s.val := by
        simpa (disch := omega) [σ, Function.update_apply, rg_eq_iff] using hcv
      let nex : Ex (Rn n) :=
        .add (.add (.mul (.reg (vertex n)) (.const (viewCount n))) (.reg (rDfsView n))) (.const 1)
      have hN : Ex.eval σ nex = j'.val := by simp only [nex, Ex.eval, hsσ, fσ.view, j']
      have hNok : Ex.ok W σ nex := by
        have hjW : s.val * viewCount n + viewIdx v + 1 ≤ W := (Nat.succ_le_of_lt hp).trans
          ((Nat.le_succ _).trans ((bSucc_le_P n e).trans (h.count.trans h.zle)))
        have hA := h.views.trans h.zle
        have hW2 := h.two_le
        simp only [nex, Ex.ok, Ex.eval, hsσ, fσ.view]
        exact ⟨⟨⟨hsW, hA, by omega⟩, hvW, by omega⟩, by omega, hjW⟩
      obtain ⟨hok, hev⟩ := scanIndex_spec (W := W) (ρ := σ) (s := d') (port := j')
        (a := .reg (rDst n)) (j := nex) hdσ hN fσ.scan fσ.ports
        (reg_eq_ok hdσ (d'.isLt.le.trans hQW)) hNok
        ((bSucc_le_P n e).trans (h.count.trans h.zle)) (h.number_le (.scan d' j'))
      have hr : RowCorrect n W Z (emitRow (scanIndex (.reg (rDst n)) nex) .skip) ρc
          (some ((dfsStateNumber (.scan d' j')).val, m)) :=
        keepMoves_spec ρc _ _ m (by have := h.two_le; omega)
          (by simp (disch := omega) [nex, scanIndex, Env.RegsOk, Ex.regs, plain_lt, plain_ge])
          (by change 6 ≤ 12; omega) hok hev hMov
      simp only [searchAction, dfsAct, scanEndIndex, dif_neg hportEnd, actEnd, hact,
        dif_pos (And.intro hd hv), Option.map_some]
      exact hr


#print axioms Agafonov.Holzer.Alg.DfsRows.PhaseRegs.drained
#print axioms Agafonov.Holzer.Alg.DfsRows.PhaseRegs.readPort
#print axioms Agafonov.Holzer.Alg.DfsRows.portRegs_vertex
#print axioms Agafonov.Holzer.Alg.DfsRows.portRegs_port
#print axioms Agafonov.Holzer.Alg.DfsRows.portRegs_sourceState
#print axioms Agafonov.Holzer.Alg.DfsRows.portRegs_sourceView
#print axioms Agafonov.Holzer.Alg.DfsRows.drained_vertex
#print axioms Agafonov.Holzer.Alg.DfsRows.drained_port
#print axioms Agafonov.Holzer.Alg.DfsRows.reverseMove_ok
#print axioms Agafonov.Holzer.Alg.DfsRows.reversedMoves_run
#print axioms Agafonov.Holzer.Alg.DfsRows.PortRegs.read
#print axioms Agafonov.Holzer.Alg.DfsRows.PortRegs.drain
#print axioms Agafonov.Holzer.Alg.DfsRows.PortRegs.updateTest
#print axioms Agafonov.Holzer.Alg.DfsRows.PortRegs.markerCheck
#print axioms Agafonov.Holzer.Alg.DfsRows.scanNext_terms
#print axioms Agafonov.Holzer.Alg.DfsRows.scanNext_const
#print axioms Agafonov.Holzer.Alg.DfsRows.scanNext_keep
#print axioms Agafonov.Holzer.Alg.DfsRows.emitProbe_reverse
#print axioms Agafonov.Holzer.Alg.DfsRows.port_drained_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.searchSource_ok
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.eqBranch_yes
#print axioms Agafonov.Holzer.Alg.DfsRows.RowCorrect.eqBranch_no
#print axioms Agafonov.Holzer.Alg.DfsRows.scanPort_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.probePort_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.scanEnd_spec

end Agafonov.Holzer.Alg.DfsRows
