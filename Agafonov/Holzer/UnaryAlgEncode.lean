module
public import Agafonov.Holzer.UnaryAlgCodeLoop
public import Agafonov.Holzer.UnaryAlgDfsQuery
public import Agafonov.Holzer.UnaryAlgPackDigit
public import Agafonov.Holzer.UnaryAlgRowIndex
@[expose] public section

/-!
# The register program that builds the total simulation table (Holzer, Theorem 17)

Index division selects a row of the numbered search table. After querying
that row, the encoder packs its destination and moves and appends its field.
The last command writes the header and initializes the inner simulator.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

private theorem fieldFetch (n B : ℕ) : ∃ cmd : RMCmd (Rn n) n,
    ∀ W M Z e, DfsRows.RowBounds n W Z e →
    ∀ (s : RMState (Rn n) n) j, RMInv B W M s → PackEnv n W e s →
      j < (transformTable (n + 1) e).q * 3 ^ (n + 1) → s.reg (packIndex n) = j →
      ∃ t, RMExec B W M cmd s t ∧ PackEnv n W e t ∧ Ex.Clean (registerEnv n) 0 t.reg ∧
        t.reg (packIndex n) = j ∧ t.reg (packAcc n) = s.reg (packAcc n) ∧
        t.reg (packBase n) = 2 ^ rowW (n + 1) (transformTable (n + 1) e).q ∧
        t.reg (packDigit n) = rowAt (transformTable (n + 1) e) j := by
  obtain ⟨read, hread⟩ := DfsRows.dfsRow_uniform n B
  refine ⟨.seq (splitIndex n) (.seq read (writeEntry n)), ?_⟩
  intro W M Z e hb s j hs hp hj hi
  let A := 3 ^ (n + 1)
  let tab := transformTable (n + 1) e
  let v := viewOfIdx (n + 1) (j % A)
  have hA : 0 < A := Nat.pow_pos (by decide)
  have hx := splitIndex_run hs hp (hb.views.trans hb.zle) j hi
  let x := splitState n j s
  have hxp : PackEnv n W e x :=
    (hp.upd (i := 70) (by decide) _).upd (i := 71) (by decide) _
  have hstate : j / A < tab.q := (Nat.div_lt_iff_lt_mul hA).2 hj
  have hcnt := (DfsRows.rowCount_eq_totalStateCount n e).trans (transformTable_count (n + 1) e).symm
  let i : Fin (DfsRows.rowCount n e) := ⟨j / A, hcnt.symm ▸ hstate⟩
  have hxi : x.reg (rDfsState n) = i.val := by
    simp (disch := omega) [x, splitState, RMState.setReg, Function.update_apply, rg_eq_iff, i, A]
  have hxv : x.reg (rDfsView n) = viewIdx v := by
    rw [viewIdx_viewOfIdx (Nat.mod_lt j hA)]
    exact Function.update_self ..
  obtain ⟨y, hy, hr, hyc, hslot, hframe⟩ := hread W M Z e i v x (rm_exec_inv hx hs)
    hb hxp.clean hxp.code hxp.sourceCount hxi hxv
  have hf (k : ℕ) (hk : packKeep k) : y.reg (rg n k) = s.reg (rg n k) :=
    (hframe _ (dfsRow_keeps k hk)).trans (splitState_frame s j k hk)
  have hyp : PackEnv n W e y := hp.frame hyc hslot (by
    intro k hk
    apply hf
    simp only [List.mem_cons] at hk
    simp only [packKeep, List.mem_cons]
    tauto)
  have hbase : 2 ^ rowW (n + 1) tab.q ≤ W := hp.base ▸ hs.1 (packBase n)
  have hwrite := writeEntry_run (B := B) (M := M) tab (transformTable_spec hb.positive).1 y
    i.val hstate v hyc hyp.unit hbase hr
  let z := y.setReg (packDigit n) (rowEntry tab i.val v)
  have hzp : PackEnv n W e z := hyp.upd (i := 53) (by decide) _
  have htail (k : ℕ) (hk : k = 68 ∨ k = 69) : z.reg (rg n k) = y.reg (rg n k) :=
    Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)) _ _
  exact ⟨z, RMExec.seq hx (RMExec.seq hy hwrite), hzp, hzp.clean,
    (htail 68 (Or.inl rfl)).trans ((hf 68 (by unfold packKeep; decide)).trans hi),
    (htail 69 (Or.inr rfl)).trans (hf 69 (by unfold packKeep; decide)), hzp.base,
    (Function.update_self ..).trans (rowAt_split tab hj).symm⟩

/-- One register command encodes every eligible positive-state source table. -/
theorem encodeTable {B : ℕ} (hB : 2 ≤ B) : EncodeSpec n B := by
  obtain ⟨fetch, hf⟩ := fieldFetch n B
  refine ⟨.seq (startTable n) (.seq (packFieldsCmd n fetch) (finishTable n)), ?_⟩
  rintro W M e s hs ⟨he, hg, hq⟩
  obtain ⟨x, hx, hxp, hi, ha⟩ := startTable_run hq hg s he.2.2.2.2
  let tab := transformTable (n + 1) e
  let m := tab.q * 3 ^ (n + 1)
  let w := rowW (n + 1) tab.q
  have hm : m * w ≤ codeBits (n + 1) tab.q := by unfold codeBits m w; omega
  have hcap := (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (encoder_capacity hq hg)
  have ht : TabOk tab := (transformTable_spec hq).1
  have hbounds := rowBounds_entry hB hq he
  obtain ⟨y, hy, hyp, _, hrows⟩ := packFields_run fetch (rowAt tab) (fun _ hj => rowAt_lt tab ht hj)
    hcap (PackEnv n W e) (fun _ hp _ => hp.upd (i := 68) (by decide) _)
    (fun _ hp _ => hp.upd (i := 69) (by decide) _) (hf W M _ e hbounds)
    x (rm_exec_inv hx hs) hxp hi ha
  exact ⟨_, rfl, RMExec.seq hx (RMExec.seq hy (finishTable_run y (rm_exec_inv hy (rm_exec_inv hx hs))
    hyp.clean hq hg he.1 hyp.wd hyp.slots hyp.states hyp.unit hrows))⟩


end Agafonov.Holzer.Alg
