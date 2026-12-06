module
public import Agafonov.Holzer.UnaryAlgReanchor
public import Agafonov.Holzer.UnaryAlgOrd
@[expose] public section

/-!
# The near-marker cases of a checkpoint (Holzer, Theorem 17)

On a small anchor offset the program resets the step counter. Otherwise it
searches the physical slots for a near marker, preserving the represented
state during each probe. A successful probe changes the anchor. The far
continuation receives the original represented state and the far hypotheses.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n B W M Z e : ℕ}

def markerLimitE (n : ℕ) (offset : ℕ) : Ex (Rn n) :=
  .add (.mul (.const 2) (.reg (rQ n))) (.const offset)

private theorem markerLimit_regs (n offset : ℕ) : (registerEnv n).RegsOk (markerLimitE n offset) := by
  intro r hr
  simp only [markerLimitE, Ex.regs, List.nil_append, List.append_nil] at hr
  exact regsOk_reg (registerEnv n) (r := rQ n) (plain_lt (by omega)) r hr

private theorem markerLimit_ok (s : RMState (Rn n) n) (offset q : ℕ)
    (hq : s.reg (rQ n) = q) (hW : 2 ≤ W) (hv : 2 * q + offset ≤ W) :
    Ex.ok W s.reg (markerLimitE n offset) := by
  simp only [markerLimitE, Ex.ok, Ex.eval, hq]
  exact ⟨⟨hW, by omega, by omega⟩, by omega, hv⟩

private theorem nearSpace {st : St n} {s : RMState (Rn n) n}
    (h : Rep n W Z e (B * M) st s) :
    2 * codeQ e + 3 ≤ Z ∧ Z ≤ W := by
  have hq := h.hz4
  have hZ := h.good.hZ
  exact ⟨by omega, (Nat.le_self_pow (by omega) Z).trans h.good.hW⟩

private theorem nearAssign_run {st : St n} {s : RMState (Rn n) n}
    (h : Rep n W Z e (B * M) st s) {d : Fin (Rn n)} (expr : Ex (Rn n))
    (hd : (registerEnv n).Plain d) (hr : (registerEnv n).RegsOk expr)
    (hdep : Ex.dep expr ≤ (registerEnv n).D) (hok : Ex.ok W s.reg expr) :
    RMExec B W M (assign (registerEnv n) d expr) s (s.setReg d (Ex.eval s.reg expr)) :=
  (assign_run (B := B) (M := M) (S := n) (registerEnv n) d expr s.reg hr hok h.good.hc
    hdep hd.1).exec s.slot

def markerBranch (j : Fin n) (right : Bool) (hit miss : RMCmd (Rn n) n) :
    RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (rC n) (markerLimitE n 3)) <|
  .seq (markerScan j right) <|
  .seq (assign (registerEnv n) (rLt n) (.sub (markerLimitE n 3) (.reg (rX n)))) <|
  .ifZ (rLt n) miss hit

private theorem markerBranch_run {st : St n} {s : RMState (Rn n) n} (j : Fin n) (right : Bool)
    (hs : RMInv B W M s) (h : Rep n W Z e (B * M) st s) (hit miss : RMCmd (Rn n) n)
    (P : RMState (Rn n) n → Prop)
    (hHit : ∀ u, RMInv B W M u → Rep n W Z e (B * M) st u →
      u.reg (rX n) = markerDistance (B * M) right (st.xs j) →
      markerDistance (B * M) right (st.xs j) ≤ 2 * codeQ e + 2 →
      ∃ t, P t ∧ RMExec B W M hit u t)
    (hMiss : ∀ u, RMInv B W M u → Rep n W Z e (B * M) st u →
      2 * codeQ e + 2 < markerDistance (B * M) right (st.xs j) →
      ∃ t, P t ∧ RMExec B W M miss u t) :
    ∃ t, P t ∧ RMExec B W M (markerBranch j right hit miss) s t := by
  let d := markerDistance (B * M) right (st.xs j)
  let k := 2 * codeQ e + 3
  let a := s.setReg (rC n) k
  let b := (a.setReg (rC n) 0).setReg (rX n) (min k d)
  let u := b.setReg (rLt n) (k - min k d)
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨hkZ, hZW⟩ := nearSpace h
  have hW : 2 ≤ W := (show 2 ≤ Z by have := h.good.hZ; omega).trans hZW
  have hC : Free n 26 := by unfold Free; omega
  have hX : Free n 25 := by unfold Free; omega
  have hLt : Free n 28 := by unfold Free; omega
  have ha : RMExec B W M (assign (registerEnv n) (rC n) (markerLimitE n 3)) s a := by
    have hr := nearAssign_run h (markerLimitE n 3) hC.plain (markerLimit_regs n 3)
      (by change 4 ≤ 12; omega) (markerLimit_ok s 3 _ h.rq hW (hkZ.trans hZW))
    simpa only [markerLimitE, Ex.eval, h.rq, a, k] using hr
  have hac : a.reg (rC n) = k := Function.update_self _ _ _
  have haRep := h.upd hC hkZ
  have hb : RMExec B W M (markerScan j right) a b := by
    have hr := markerScan_run (B := B) (W := W) (M := M) j right a
      (rm_exec_inv ha hs) haRep.good.hc
    have hslot : a.slot j = st.xs j := h.sl j
    simpa only [b, d, hac, hslot] using hr
  have hbRep : Rep n W Z e (B * M) st b :=
    (haRep.upd hC (Nat.zero_le _)).upd hX ((min_le_left _ _).trans hkZ)
  have hbx : b.reg (rX n) = min k d := Function.update_self _ _ _
  have hu : RMExec B W M (assign (registerEnv n) (rLt n) (.sub (markerLimitE n 3) (.reg (rX n)))) b u := by
    have hregs : (registerEnv n).RegsOk (.sub (markerLimitE n 3) (.reg (rX n))) := by
      intro r hr
      simp only [Ex.regs, List.mem_append] at hr
      exact hr.elim (markerLimit_regs n 3 r) (regsOk_reg _ hX.plain r)
    have hok : Ex.ok W b.reg (.sub (markerLimitE n 3) (.reg (rX n))) :=
      ⟨markerLimit_ok b 3 _ hbRep.rq hW (hkZ.trans hZW),
        by change b.reg (rX n) ≤ W; rw [hbx]; exact (min_le_left _ _).trans (hkZ.trans hZW)⟩
    have hr := nearAssign_run hbRep _ hLt.plain hregs (by change 4 ≤ 12; omega) hok
    simpa only [u, Ex.eval, markerLimitE, hbRep.rq, hbx, k] using hr
  have huRep : Rep n W Z e (B * M) st u :=
    hbRep.upd hLt ((Nat.sub_le _ _).trans hkZ)
  have huInv : RMInv B W M u := rm_exec_inv hu (rm_exec_inv hb (rm_exec_inv ha hs))
  have huval : u.reg (rLt n) = k - min k d := Function.update_self _ _ _
  have hux : u.reg (rX n) = min k d :=
    (Function.update_of_ne (rg_ne (by omega) (by omega) (by omega)) _ _).trans hbx
  have ht : ∃ t, P t ∧ RMExec B W M (.ifZ (rLt n) miss hit) u t := by
    by_cases hd : d < k
    · have hm : min k d = d := min_eq_right hd.le
      have hpos : 0 < u.reg (rLt n) := by rw [huval, hm]; omega
      have hbound : d ≤ 2 * codeQ e + 2 := by change d < 2 * codeQ e + 3 at hd; omega
      obtain ⟨t, ht, hr⟩ := hHit u huInv huRep (hux.trans hm) hbound
      exact ⟨t, ht, RMExec.ifZ_nz hpos hr⟩
    · have hz : u.reg (rLt n) = 0 := by rw [huval, min_eq_left (by omega), Nat.sub_self]
      have hbound : 2 * codeQ e + 2 < d := by change ¬ d < 2 * codeQ e + 3 at hd; omega
      obtain ⟨t, ht, hr⟩ := hMiss u huInv huRep hbound
      exact ⟨t, ht, RMExec.ifZ_z hz hr⟩
  obtain ⟨t, ht, hr⟩ := ht
  exact ⟨t, ht, RMExec.seq ha (RMExec.seq hb (RMExec.seq hu hr))⟩

def markerSearch (done far : RMCmd (Rn n) n) :
    List (Fin n) → RMCmd (Rn n) n
  | [] => far
  | j :: js =>
    markerBranch j false (.seq (reanchorCmd j false) done)
      (markerBranch j true (.seq (reanchorCmd j true) done) (markerSearch done far js))

private theorem markerSearch_run {st : St n} {s : RMState (Rn n) n}
    (js : List (Fin n)) (hs : RMInv B W M s) (hr : Rep n W Z e (B * M) st s)
    (done far : RMCmd (Rn n) n) (P : RMState (Rn n) n → Prop)
    (hDone : ∀ j u, near (B * M) (codeQ e) (st.xs j) →
      RMInv B W M u → Rep n W Z e (B * M) (st.reanchor (B * M) j) u →
      ∃ t, P t ∧ RMExec B W M done u t)
    (hFar : ∀ u, RMInv B W M u → Rep n W Z e (B * M) st u →
      (∀ j ∈ js, ¬ near (B * M) (codeQ e) (st.xs j)) →
      ∃ t, P t ∧ RMExec B W M far u t) :
    ∃ t, P t ∧ RMExec B W M (markerSearch done far js) s t := by
  induction js generalizing s with
  | nil =>
    exact hFar s hs hr (fun _ hj => (List.not_mem_nil hj).elim)
  | cons j js ih =>
    have hHit (side : Bool) (u : RMState (Rn n) n) (hu : RMInv B W M u)
        (hRep : Rep n W Z e (B * M) st u)
        (hx : u.reg (rX n) = markerDistance (B * M) side (st.xs j))
        (hd : markerDistance (B * M) side (st.xs j) ≤ 2 * codeQ e + 2) :
        ∃ t, P t ∧ RMExec B W M (.seq (reanchorCmd j side) done) u t := by
      have hnear : near (B * M) (codeQ e) (st.xs j) := by
        cases side
        · exact Or.inl hd
        · exact Or.inr hd
      obtain ⟨v, hv, hstep⟩ := reanchorCmd_run hu hRep j side hx hd
      obtain ⟨t, ht, hrun⟩ := hDone j v hnear (rm_exec_inv hstep hu) hv
      exact ⟨t, ht, RMExec.seq hstep hrun⟩
    refine markerBranch_run j false hs hr _ _ P (hHit false) ?_
    intro u hu hRep hleft
    refine markerBranch_run j true hu hRep _ _ P (hHit true) ?_
    intro v hv hRep' hright
    refine ih hv hRep' ?_
    intro w hw hRep'' hnone
    refine hFar w hw hRep'' (fun i hi => ?_)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact fun hnear => hnear.elim (fun h => (not_le_of_gt hleft) h) (fun h => (not_le_of_gt hright) h)
    · exact hnone i hi

/-- Dispatch the small-anchor and near-slot branches of a checkpoint. -/
def nearCheckpoint (n : ℕ) (done far : RMCmd (Rn n) n) : RMCmd (Rn n) n :=
  .seq (assign (registerEnv n) (rV n) (.sub (.reg (rE n)) (markerLimitE n 2))) <|
  .ifZ (rV n) (.seq (clearRegister (rM n)) done) (markerSearch done far (List.ofFn id))

/-- A successful checkpoint branch realizes a small or re-anchoring transition.
The far continuation receives the original simulation representation and proof
that its anchor and every physical slot are far from the markers. -/
theorem nearCheckpoint_run {st : St n} {s : RMState (Rn n) n}
    (hs : RMInv B W M s) (hr : Rep n W Z e (B * M) st s)
    (done far : RMCmd (Rn n) n) (P : RMState (Rn n) n → Prop)
    (hDone : ∀ st₂ u, RMInv B W M u → Rep n W Z e (B * M) st₂ u →
      CheckpointOutcome (B * M) (codeTab (n + 1) e) st (some st₂) →
      ∃ t, P t ∧ RMExec B W M done u t)
    (hFar : ∀ u, RMInv B W M u → Rep n W Z e (B * M) st u →
      2 * codeQ e + 2 < st.e → (∀ j, ¬ near (B * M) (codeQ e) (st.xs j)) →
      ∃ t, P t ∧ RMExec B W M far u t) :
    ∃ t, P t ∧ RMExec B W M (nearCheckpoint n done far) s t := by
  let k := 2 * codeQ e + 2
  let u := s.setReg (rV n) (st.e - k)
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨hkZ, hZW⟩ := nearSpace hr
  have hW : 2 ≤ W := (show 2 ≤ Z by have := hr.good.hZ; omega).trans hZW
  have hV : Free n 7 := by unfold Free; omega
  have hregs : (registerEnv n).RegsOk (.sub (.reg (rE n)) (markerLimitE n 2)) := by
    intro r h
    simp only [Ex.regs, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact plain_lt (by omega)
    · exact markerLimit_regs n 2 r h
  have ha : RMExec B W M (assign (registerEnv n) (rV n) (.sub (.reg (rE n)) (markerLimitE n 2))) s u := by
    have hok : Ex.ok W s.reg (.sub (.reg (rE n)) (markerLimitE n 2)) :=
      ⟨hs.1 _, markerLimit_ok s 2 _ hr.rq hW ((show k ≤ Z by omega).trans hZW)⟩
    have h := nearAssign_run hr _ hV.plain hregs (by change 5 ≤ 12; omega) hok
    simpa only [u, k, Ex.eval, markerLimitE, hr.rq, hr.re] using h
  have hE : st.e ≤ Z := by
    rw [← hr.re]
    exact hr.good.hb _ (smallReg_rg (by omega) (by omega) (by omega) (by omega))
  have hu : Rep n W Z e (B * M) st u := hr.upd hV ((Nat.sub_le _ _).trans hE)
  have huInv := rm_exec_inv ha hs
  have huv : u.reg (rV n) = st.e - k := by
    change Function.update s.reg (rV n) (st.e - k) (rV n) = st.e - k
    exact Function.update_self _ _ _
  have ht : ∃ t, P t ∧ RMExec B W M
      (.ifZ (rV n) (.seq (clearRegister (rM n)) done) (markerSearch done far (List.ofFn id))) u t := by
    by_cases hsmall : st.e ≤ k
    · let v := u.setReg (rM n) 0
      have hclear : RMExec B W M (clearRegister (rM n) : RMCmd (Rn n) n) u v :=
        (clrR_run _ u.reg).exec u.slot
      have hRep : Rep n W Z e (B * M) (st.setM 0) v :=
        (hu.toC.setM 0 (Nat.zero_le _)).toRep hu.sl (hu.hI.setM hsmall)
      obtain ⟨t, ht, hr⟩ := hDone (st.setM 0) v (rm_exec_inv hclear huInv) hRep
        (CheckpointOutcome.small hsmall)
      exact ⟨t, ht, RMExec.ifZ_z (by rw [huv]; omega) (RMExec.seq hclear hr)⟩
    · have hlarge : k < st.e := by omega
      obtain ⟨t, ht, hr⟩ := markerSearch_run (List.ofFn id) huInv hu done far P
        (fun j v hj hv hRep => hDone _ v hv hRep (CheckpointOutcome.anchor hlarge j hj))
        (fun v hv hRep hnone => hFar v hv hRep hlarge
          (fun j => hnone j (List.mem_ofFn.mpr ⟨j, rfl⟩)))
      exact ⟨t, ht, RMExec.ifZ_nz (by rw [huv]; omega) hr⟩
  obtain ⟨t, ht, hrun⟩ := ht
  exact ⟨t, ht, RMExec.seq ha hrun⟩


end Agafonov.Holzer.Alg
