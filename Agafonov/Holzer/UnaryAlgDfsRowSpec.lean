import Agafonov.Holzer.UnaryAlgDfsDrain

/-!
# Arithmetic bounds and decoding for numbered reverse-search rows

This module implements the numbered reverse search used in Holzer’s Theorem 17.

The query recomputes the interval boundaries from the source table's state
count. An offset inside the scan or probe interval is split into its
vertex and port by Euclidean division.
-/

namespace Agafonov.Holzer.Alg.DfsRows

open Agafonov.Holzer Agafonov.Holzer.Alg Agafonov.Holzer.Diag Agafonov.Holzer.Sim

local notation "upd" => Function.update

variable {n : ℕ}

abbrev sourceCount (e : ℕ) : ℕ := codeQ e + 1
abbrev portCount (n e : ℕ) : ℕ := sourceCount e * viewCount n
abbrev rowCount (n e : ℕ) : ℕ := dfsNumberSize (sourceCount e) (portCount n e)

/-- The register limits needed by a numbered row lookup. -/
structure RowBounds (n W Z e : ℕ) : Prop where
  positive : 0 < codeQ e
  small : 4 ≤ Z
  source : e ≤ Z
  count : rowCount n e ≤ Z
  views : viewCount n ≤ Z
  moveWidth : 1 + 2 * (n + 1) ≤ Z
  sourcePower : 2 ^ codeQ e ≤ Z
  width : Z ^ 6 ≤ W

theorem RowBounds.zle {W Z e : ℕ} (h : RowBounds n W Z e) : Z ≤ W :=
  (Nat.le_self_pow (by decide) _).trans h.width

theorem RowBounds.two_le {W Z e : ℕ} (h : RowBounds n W Z e) : 2 ≤ W :=
  (show 2 ≤ Z by have := h.small; omega).trans h.zle

theorem Q_pos (e : ℕ) : 0 < sourceCount e := Nat.succ_pos _

theorem A_pos (n : ℕ) : 0 < viewCount n := by
  exact Nat.pow_pos (by decide)

theorem b_pos (n e : ℕ) : 0 < portCount n e :=
  Nat.mul_pos (Q_pos e) (A_pos n)

theorem bSucc_le_P (n e : ℕ) : portCount n e + 1 ≤ rowCount n e := by
  have h := Nat.le_mul_of_pos_left (portCount n e + 1) (Q_pos e)
  change portCount n e + 1 ≤
    dfsNumberSize (sourceCount e) (portCount n e)
  unfold dfsNumberSize dfsProbeBase
  omega

theorem Q_le_P (n e : ℕ) : sourceCount e ≤ rowCount n e := by
  unfold rowCount dfsNumberSize dfsProbeBase dfsScanBase
  omega

theorem scan_le_P (n e : ℕ) : dfsScanBase (sourceCount e) ≤ rowCount n e := by
  unfold rowCount dfsNumberSize dfsProbeBase
  omega

theorem probe_le_P (n e : ℕ) :
    dfsProbeBase (sourceCount e) (portCount n e) ≤ rowCount n e := by
  unfold rowCount dfsNumberSize
  omega

/-- The interval boundaries are stored without changing any other register. -/
def phaseRegs (n e : ℕ) (ρ : Fin (Rn n) → ℕ) : Fin (Rn n) → ℕ :=
  upd (upd (upd ρ (ports n) (portCount n e)) (scanBase n) (dfsScanBase (sourceCount e)))
    (probeBase n) (dfsProbeBase (sourceCount e) (portCount n e))

theorem phaseBounds_spec {W Z e : ℕ} (h : RowBounds n W Z e)
    (ρ : Fin (Rn n) → ℕ) (hq : ρ (rQ n) = codeQ e) :
    RowCalc.Safe W Z phaseBounds ρ ∧ RowCalc.eval Z phaseBounds ρ = phaseRegs n e ρ := by
  have hP := h.count.trans h.zle
  have hqW := (Q_le_P n e).trans hP
  have hb := (bSucc_le_P n e).trans hP
  have hA := h.views.trans h.zle
  have hscan := (scan_le_P n e).trans hP
  have hprobe := (probe_le_P n e).trans hP
  have hQb : sourceCount e * (portCount n e + 1) ≤ W := by
    exact (Nat.le_add_left _ _).trans hprobe
  have hW2 := h.two_le
  have hsrcW : codeQ e ≤ W := (Nat.le_succ _).trans hqW
  let ρ₁ := upd ρ (ports n) (portCount n e)
  let ρ₂ := upd ρ₁ (scanBase n) (dfsScanBase (sourceCount e))
  let Q : Ex (Rn n) := .add (.reg (rQ n)) (.const 1)
  have hq₁ : ρ₁ (rQ n) = codeQ e := by
    simpa (disch := omega) [ρ₁, Function.update_apply, rg_eq_iff] using hq
  have hq₂ : ρ₂ (rQ n) = codeQ e := by
    simpa (disch := omega) [ρ₂, Function.update_apply, rg_eq_iff] using hq₁
  have hb₂ : ρ₂ (ports n) = portCount n e := by
    simp (disch := omega) [ρ₂, ρ₁, Function.update_apply, rg_eq_iff]
  have hscan₂ : ρ₂ (scanBase n) = dfsScanBase (sourceCount e) := Function.update_self ..
  have hE₁ : Ex.eval ρ (.mul Q (.const (viewCount n))) = portCount n e := by
    simp [Q, Ex.eval, hq]
  have hE₂ : Ex.eval ρ₁ (.add (.add (.const 3) Q) Q) = dfsScanBase (sourceCount e) := by
    simp [Q, Ex.eval, hq₁, dfsScanBase]
  have hE₃ : Ex.eval ρ₂ (.add (.reg (scanBase n)) (.mul Q (.add (.reg (ports n)) (.const 1)))) =
      dfsProbeBase (sourceCount e) (portCount n e) := by
    simp [Q, Ex.eval, hq₂, hb₂, hscan₂, dfsProbeBase]
  have hs₁ : RowCalc.Safe W Z (.set (ports n) (.mul Q (.const (viewCount n)))) ρ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 4 ≤ 12; omega, ?_⟩
    · simp (disch := omega) [Env.RegsOk, Ex.regs, Q, plain_lt]
    · unfold Q
      simp only [Ex.ok, Ex.eval, hq]
      exact ⟨⟨hsrcW, by omega, hqW⟩, hA, (Nat.le_succ _).trans hb⟩
  have hs₂ : RowCalc.Safe W Z (.set (scanBase n) (.add (.add (.const 3) Q) Q)) ρ₁ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 5 ≤ 12; omega, ?_⟩
    · simp (disch := omega) [Env.RegsOk, Ex.regs, Q, plain_lt]
    · have hS : 3 + (codeQ e + 1) + (codeQ e + 1) ≤ W := hscan
      unfold Q
      simp only [Ex.ok, Ex.eval, hq₁]
      omega
  have hs₃ : RowCalc.Safe W Z
      (.set (probeBase n) (.add (.reg (scanBase n))
        (.mul Q (.add (.reg (ports n)) (.const 1))))) ρ₂ := by
    refine ⟨plain_ge (by omega) (by omega), ?_, by change 6 ≤ 12; omega, ?_⟩
    · simp (disch := omega) [Env.RegsOk, Ex.regs, Q, plain_ge, plain_lt]
    · unfold Q
      simp only [Ex.ok, Ex.eval, hq₂, hb₂, hscan₂]
      exact ⟨hscan, ⟨⟨hsrcW, by omega, hqW⟩, ⟨(Nat.le_succ _).trans hb, by omega, hb⟩, hQb⟩, hprobe⟩
  constructor
  · unfold phaseBounds
    refine ⟨hs₁, ?_⟩
    change RowCalc.Safe W Z _ (upd ρ (ports n) (Ex.eval ρ (.mul Q (.const (viewCount n)))))
    rw [hE₁]
    refine ⟨hs₂, ?_⟩
    change RowCalc.Safe W Z _ (upd ρ₁ (scanBase n) (Ex.eval ρ₁ (.add (.add (.const 3) Q) Q)))
    rw [hE₂]
    exact hs₃
  · unfold phaseBounds
    simp only [RowCalc.eval]
    change upd (upd (upd ρ (ports n) (Ex.eval ρ (.mul Q (.const (viewCount n)))))
      (scanBase n) _) (probeBase n) _ = _
    rw [hE₁]
    change upd (upd ρ₁ (scanBase n) (Ex.eval ρ₁ (.add (.add (.const 3) Q) Q)))
      (probeBase n) _ = _
    rw [hE₂]
    change upd ρ₂ (probeBase n)
      (Ex.eval ρ₂ (.add (.reg (scanBase n)) (.mul Q (.add (.reg (ports n)) (.const 1))))) = _
    rw [hE₃]
    rfl

/-- Actions of the encoder's table are numbered DFS actions on the drained,
sign-complemented source table. -/
theorem transformTable_act (e : ℕ) (c : DState (sourceCount e) (portCount n e))
    (v : Fin (n + 1) → Fin 3) :
    (transformTable (n + 1) e).act (dfsStateNumber c).val v =
      (dfsAct (tbar (flipFin (codeTab (n + 1) e))) (rootS (flipFin (codeTab (n + 1) e))) c v).map
        (fun a => ((dfsStateNumber a.1).val, a.2)) := by
  exact numberedCtlTab_act (dfsCtl (tbar (flipFin (codeTab (n + 1) e)))
    (rootS (flipFin (codeTab (n + 1) e)))) (dfsNumberEquiv _ _) c v

/-- The drained table only returns moves legal for the view used in its query. -/
theorem tbar_viewLegal {k : ℕ} {t : Tab k} {s d : ℕ} {v m : Fin k → Fin 3}
    (h : (tbar t).act s v = some (d, m)) : viewLegal v m := by
  have drain (hh : enterDrain t s = some (d, m)) : viewLegal v m := by
    unfold enterDrain at hh
    split at hh
    · have hm : (fun _ : Fin k => (1 : Fin 3)) = m := congrArg Prod.snd (Option.some.inj hh)
      rw [← hm]
      intro i
      simp
    · cases hh
  change (if s < t.q then (legalAct t s v).or (enterDrain t s)
    else if s = t.q then sweepAct t.q v else none) = some (d, m) at h
  split at h
  · cases hact : t.act s v with
    | none =>
        apply drain
        simpa [legalAct, hact, Option.or] using h
    | some a =>
        obtain ⟨x, p⟩ := a
        by_cases hp : viewLegal v p
        · have hh : some (x, p) = some (d, m) := by
            simpa [legalAct, hact, hp, Option.or] using h
          exact (show p = m from congrArg Prod.snd (Option.some.inj hh)) ▸ hp
        · have hh : enterDrain t s = some (d, m) := by
            simpa [legalAct, hact, hp, Option.or] using h
          exact drain hh
  · split at h
    · unfold sweepAct at h
      split at h
      · cases h
      · have hm : (fun i => if v i = 0 then (1 : Fin 3) else 0) = m := congrArg Prod.snd (Option.some.inj h)
        rw [← hm]
        intro i
        constructor
        · intro h0
          simp [h0]
        · intro h2
          have h0 : v i ≠ 0 := fun h0 => by rw [h0] at h2; cases h2
          simp [h0]
    · cases h


#print axioms Agafonov.Holzer.Alg.DfsRows.RowBounds.zle
#print axioms Agafonov.Holzer.Alg.DfsRows.RowBounds.two_le
#print axioms Agafonov.Holzer.Alg.DfsRows.Q_pos
#print axioms Agafonov.Holzer.Alg.DfsRows.A_pos
#print axioms Agafonov.Holzer.Alg.DfsRows.b_pos
#print axioms Agafonov.Holzer.Alg.DfsRows.bSucc_le_P
#print axioms Agafonov.Holzer.Alg.DfsRows.Q_le_P
#print axioms Agafonov.Holzer.Alg.DfsRows.scan_le_P
#print axioms Agafonov.Holzer.Alg.DfsRows.probe_le_P
#print axioms Agafonov.Holzer.Alg.DfsRows.phaseBounds_spec
#print axioms Agafonov.Holzer.Alg.DfsRows.transformTable_act
#print axioms Agafonov.Holzer.Alg.DfsRows.tbar_viewLegal

end Agafonov.Holzer.Alg.DfsRows
