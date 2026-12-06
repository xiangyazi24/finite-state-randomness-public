module
public import Agafonov.Holzer.UnaryAlgMarkerScan
@[expose] public section

/-!
# Change the anchor to a slot near a marker (Holzer, Theorem 17)

The old anchor is placed in the selected slot from its marker and offset.
The hardware slot permutation is updated by exchanging the displayed head
identifiers of that slot and the anchor.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n B W M : ℕ}

def anchorCopy (d r : Fin (Rn n)) : RMCmd (Rn n) n :=
  assign (registerEnv n) d (.reg r)

private theorem anchorCopy_run (s : RMState (Rn n) n) {d r : Fin (Rn n)}
    (hd : (registerEnv n).Plain d) (hr : (registerEnv n).Plain r)
    (hc : Ex.Clean (registerEnv n) 0 s.reg) (hv : s.reg r ≤ W) :
    RMExec B W M (anchorCopy d r) s (s.setReg d (s.reg r)) := by
  exact (assign_run (B := B) (M := M) (S := n) (registerEnv n) d (.reg r) s.reg
    (regsOk_reg _ hr) hv hc (by change 1 ≤ 12; omega) hd.1).exec s.slot

private theorem anchorSet_run (s : RMState (Rn n) n) (r : Fin (Rn n)) (v : ℕ) (hv : v ≤ W) :
    RMExec B W M (setC r v : RMCmd (Rn n) n) s (s.setReg r v) := by
  exact (setC_run (B := B) (M := M) (S := n) r v s.reg hv).exec s.slot

private theorem anchorRegSelf (s : RMState (Rn n) n) (r : Fin (Rn n)) (v : ℕ) :
    (s.setReg r v).reg r = v := Function.update_self _ _ _

private theorem anchorRegOther (s : RMState (Rn n) n) {r d : Fin (Rn n)} (h : r ≠ d) (v : ℕ) :
    (s.setReg d v).reg r = s.reg r := Function.update_of_ne h _ _

def storeOldAnchor (j : Fin n) : RMCmd (Rn n) n :=
  .seq (anchorCopy (rC n) (rE n)) <|
    .ifZ (rAl n) (.seq (.slotClr j) (markerTravel j true))
      (.seq (.slotFill j) (markerTravel j false))

private theorem storeOldAnchor_run (s : RMState (Rn n) n) (j : Fin n) (right : Bool)
    (hal : s.reg (rAl n) = if right then 1 else 0)
    (he : s.reg (rE n) ≤ B * M) (heW : s.reg (rE n) ≤ W)
    (hclean : Ex.Clean (registerEnv n) 0 s.reg) :
    RMExec B W M (storeOldAnchor j) s
      ((s.setReg (rC n) 0).setSlot j (apos (B * M) right (s.reg (rE n)))) := by
  let k := s.reg (rE n)
  let counted := s.setReg (rC n) k
  have hcopy : RMExec B W M (anchorCopy (rC n) (rE n)) s counted :=
    anchorCopy_run s (plain_ge (by omega) (by omega)) (plain_lt (by omega)) hclean heW
  have hal' : counted.reg (rAl n) = if right then 1 else 0 :=
    (anchorRegOther s (rg_ne (by omega) (by omega) (by omega)) k).trans hal
  have hreset (a b : ℕ) :
      (((counted.setSlot j a).setReg (rC n) 0).setSlot j b) =
        (s.setReg (rC n) 0).setSlot j b := by
    apply RMState.ext'
    · change Function.update (Function.update s.reg (rC n) k) (rC n) 0 =
        Function.update s.reg (rC n) 0
      rw [Function.update_idem]
    · change Function.update (Function.update s.slot j a) j b = Function.update s.slot j b
      rw [Function.update_idem]
  refine RMExec.seq hcopy ?_
  cases right
  · have hz : counted.reg (rAl n) = 0 := hal'
    refine RMExec.ifZ_z hz (RMExec.seq (RMExec.slotClr j _) ?_)
    let l := counted.setSlot j 0
    have hl : l.slot j = 0 := Function.update_self _ _ _
    have hcnt : l.reg (rC n) = k := anchorRegSelf _ _ _
    have hr := markerTravel_run (B := B) (W := W) (M := M) j true l
      (by rw [hl]; exact Nat.zero_le _)
      (by rw [hl, hcnt]; simpa [markerDistance] using he)
    have hpos : markerPosition true (l.slot j) (l.reg (rC n)) = k := by
      rw [hl, hcnt]
      simp [markerPosition]
    rw [hpos, hreset] at hr
    exact hr
  · have hal1 : counted.reg (rAl n) = 1 := hal'
    have hp : 0 < counted.reg (rAl n) := hal1.symm ▸ Nat.zero_lt_one
    refine RMExec.ifZ_nz hp (RMExec.seq (RMExec.slotFill j _) ?_)
    let r := counted.setSlot j (B * M)
    have hr : r.slot j = B * M := Function.update_self _ _ _
    have hcnt : r.reg (rC n) = k := anchorRegSelf _ _ _
    have h := markerTravel_run (B := B) (W := W) (M := M) j false r
      (by rw [hr]) (by rw [hr, hcnt]; exact he)
    have hpos : markerPosition false (r.slot j) (r.reg (rC n)) = B * M - k := by
      rw [hr, hcnt]
      rfl
    rw [hpos, hreset] at h
    exact h

/-- Replace the anchor by the selected slot. Its measured distance is in `rX`. -/
def reanchorCmd (j : Fin n) (right : Bool) : RMCmd (Rn n) n :=
  .seq (storeOldAnchor j) <|
  .seq (anchorCopy (rV n) (rHd n j.val)) <|
  .seq (anchorCopy (rHd n j.val) (rHd n n)) <|
  .seq (anchorCopy (rHd n n) (rV n)) <|
  .seq (anchorCopy (rE n) (rX n)) <|
  .seq (setC (rAl n) (if right then 1 else 0)) (clearRegister (rM n))

private theorem near_side {N q x : ℕ} (right : Bool) (hN : 10 * (q + 1) ≤ N)
    (hx : x ≤ N) (hd : markerDistance N right x ≤ 2 * q + 2) :
    near N q x ∧ decide (N - x < x) = right ∧
      (if N - x < x then N - x else x) = markerDistance N right x := by
  cases right
  · change x ≤ 2 * q + 2 at hd
    have h : ¬ N - x < x := by omega
    exact ⟨Or.inl hd, decide_eq_false h, ite_eq_right h⟩
  · change N - x ≤ 2 * q + 2 at hd
    have h : N - x < x := by omega
    exact ⟨Or.inr hd, decide_eq_true h, ite_eq_left h⟩

/-- The re-anchoring command returns a representation of the unchanged simulated
configuration with a new anchor and a reset step counter. -/
theorem reanchorCmd_run {Z e : ℕ} {st : St n} {s : RMState (Rn n) n}
    (hs : RMInv B W M s) (h : Rep n W Z e (B * M) st s) (j : Fin n) (right : Bool)
    (hx : s.reg (rX n) = markerDistance (B * M) right (st.xs j))
    (hd : markerDistance (B * M) right (st.xs j) ≤ 2 * codeQ e + 2) :
    ∃ t, Rep n W Z e (B * M) (st.reanchor (B * M) j) t ∧
      RMExec B W M (reanchorCmd j right) s t := by
  let N := B * M
  let x := markerDistance N right (st.xs j)
  let a := (st.f.symm j.castSucc).val
  let b := (st.f.symm (Fin.last n)).val
  let side := if right then 1 else 0
  let u := (s.setReg (rC n) 0).setSlot j (apos N st.α st.e)
  let u1 := u.setReg (rV n) a
  let u2 := u1.setReg (rHd n j.val) b
  let u3 := u2.setReg (rHd n n) a
  let u4 := u3.setReg (rE n) x
  let u5 := u4.setReg (rAl n) side
  let out := u5.setReg (rM n) 0
  have hj := j.isLt
  have hZ : Z ≤ W := by
    have hz := h.good.hZ
    exact (Nat.le_self_pow (by omega) Z).trans h.good.hW
  have hXs : x ≤ Z := hd.trans (by have := h.hz4; omega)
  have ha : a ≤ Z := by
    have := (st.f.symm j.castSucc).isLt
    have := h.hz2
    omega
  have hb : b ≤ Z := by
    have := (st.f.symm (Fin.last n)).isLt
    have := h.hz2
    omega
  have hside : side ≤ Z := by
    have hz := h.good.hZ
    cases right with
    | false => exact Nat.zero_le Z
    | true =>
      change 1 ≤ Z
      omega
  have hc : (registerEnv n).Plain (rC n) := plain_ge (by omega) (by omega)
  have hp : (registerEnv n).Plain (rV n) := plain_lt (by omega)
  have pA : (registerEnv n).Plain (rHd n j.val) := plain_arr hj.le (by omega)
  have pB : (registerEnv n).Plain (rHd n n) := plain_arr le_rfl (by omega)
  have pE : (registerEnv n).Plain (rE n) := plain_lt (by omega)
  have pX : (registerEnv n).Plain (rX n) := plain_ge (by omega) (by omega)
  have pAl : (registerEnv n).Plain (rAl n) := plain_lt (by omega)
  have pM : (registerEnv n).Plain (rM n) := plain_lt (by omega)
  have hstore : RMExec B W M (storeOldAnchor j) s u := by
    have he := (rep_e_lt h).le
    have hr := storeOldAnchor_run (B := B) (W := W) (M := M) s j st.α h.ral
      (by rwa [h.re]) (hs.1 _) h.good.hc
    simpa only [h.re] using hr
  have hu : Good n W Z u.reg :=
    h.good.upd hc (rg_ne (by omega) (by omega) (by omega)) (Nat.zero_le _)
  have hu1 : Good n W Z u1.reg := hu.upd hp (rg_ne (by omega) (by omega) (by omega)) ha
  have hu2 : Good n W Z u2.reg := hu1.upd pA (rg_ne (by omega) (by omega) (by omega)) hb
  have hu3 : Good n W Z u3.reg := hu2.upd pB (rg_ne (by omega) (by omega) (by omega)) ha
  have hu4 : Good n W Z u4.reg := hu3.upd pE (rg_ne (by omega) (by omega) (by omega)) hXs
  have hu5 : Good n W Z u5.reg := hu4.upd pAl (rg_ne (by omega) (by omega) (by omega)) hside
  have hout : Good n W Z out.reg := hu5.upd pM (rg_ne (by omega) (by omega) (by omega)) (Nat.zero_le _)
  have hreadA : u.reg (rHd n j.val) = a :=
    (anchorRegOther s (rg_ne (by omega) (by omega) (by omega)) 0).trans (h.rhd j.castSucc)
  have hreadB : u1.reg (rHd n n) = b :=
    (anchorRegOther u (rg_ne (by omega) (by omega) (by omega)) a).trans
      ((anchorRegOther s (rg_ne (by omega) (by omega) (by omega)) 0).trans (h.rhd (Fin.last n)))
  have hreadTmp : u2.reg (rV n) = a :=
    (anchorRegOther u1 (rg_ne (by omega) (by omega) (by omega)) b).trans
      (anchorRegSelf u _ _)
  have hreadX : u3.reg (rX n) = x :=
    (anchorRegOther u2 (rg_ne (by omega) (by omega) (by omega)) a).trans
      ((anchorRegOther u1 (rg_ne (by omega) (by omega) (by omega)) b).trans
      ((anchorRegOther u (rg_ne (by omega) (by omega) (by omega)) a).trans
      ((anchorRegOther s (rg_ne (by omega) (by omega) (by omega)) 0).trans hx)))
  have hrun1 : RMExec B W M (anchorCopy (rV n) (rHd n j.val)) u u1 := by
    have hr := anchorCopy_run (B := B) (W := W) (M := M) u hp pA hu.hc (by rw [hreadA]; exact ha.trans hZ)
    rwa [hreadA] at hr
  have hrun2 : RMExec B W M (anchorCopy (rHd n j.val) (rHd n n)) u1 u2 := by
    have hr := anchorCopy_run (B := B) (W := W) (M := M) u1 pA pB hu1.hc (by rw [hreadB]; exact hb.trans hZ)
    rwa [hreadB] at hr
  have hrun3 : RMExec B W M (anchorCopy (rHd n n) (rV n)) u2 u3 := by
    have hr := anchorCopy_run (B := B) (W := W) (M := M) u2 pB hp hu2.hc (by rw [hreadTmp]; exact ha.trans hZ)
    rwa [hreadTmp] at hr
  have hrun4 : RMExec B W M (anchorCopy (rE n) (rX n)) u3 u4 := by
    have hr := anchorCopy_run (B := B) (W := W) (M := M) u3 pE pX hu3.hc (by rw [hreadX]; exact hXs.trans hZ)
    rwa [hreadX] at hr
  have hrun5 : RMExec B W M (setC (rAl n) side) u4 u5 := anchorSet_run _ _ _ (hside.trans hZ)
  have hrun6 : RMExec B W M (clearRegister (rM n)) u5 out := (clrR_run _ u5.reg).exec u5.slot
  obtain ⟨hnear, hright, hdist⟩ := near_side right h.hN (h.hI.hx j) hd
  have hI : Inv N (codeTab (n + 1) e) (st.reanchor N j) := h.hI.reanchor h.hN j hnear
  have hframe {r : Fin (Rn n)} (hM : r ≠ rM n) (hAl : r ≠ rAl n) (hE : r ≠ rE n)
      (hB : r ≠ rHd n n) (hA : r ≠ rHd n j.val) (hV : r ≠ rV n) (hC : r ≠ rC n) :
      out.reg r = s.reg r := by
    simp only [out, u5, u4, u3, u2, u1, u, RMState.setReg, RMState.setSlot,
      Function.update_of_ne hM, Function.update_of_ne hAl, Function.update_of_ne hE,
      Function.update_of_ne hB, Function.update_of_ne hA, Function.update_of_ne hV,
      Function.update_of_ne hC]
  have hscalar {i : ℕ} (hi : i < 7) (hm : i ≠ 1) (hal : i ≠ 3) (he : i ≠ 2) :
      out.reg (rg n i) = s.reg (rg n i) := by
    apply hframe <;> exact rg_ne (by omega) (by omega) (by omega)
  have hre : out.reg (rE n) = x := by
    change (u5.setReg (rM n) 0).reg (rE n) = x
    rw [anchorRegOther _ (rg_ne (by omega) (by omega) (by omega))]
    change (u4.setReg (rAl n) side).reg (rE n) = x
    rw [anchorRegOther _ (rg_ne (by omega) (by omega) (by omega))]
    exact anchorRegSelf _ _ _
  have hral : out.reg (rAl n) = side :=
    (anchorRegOther u5 (rg_ne (by omega) (by omega) (by omega)) 0).trans (anchorRegSelf _ _ _)
  have hheadA : out.reg (rHd n j.val) = b :=
    (anchorRegOther u5 (rg_ne (by omega) (by omega) (by omega)) 0).trans
      ((anchorRegOther u4 (rg_ne (by omega) (by omega) (by omega)) side).trans
      ((anchorRegOther u3 (rg_ne (by omega) (by omega) (by omega)) x).trans
      ((anchorRegOther u2 (rg_ne (by omega) (by omega) (by omega)) a).trans
        (anchorRegSelf _ _ _))))
  have hheadB : out.reg (rHd n n) = a :=
    (anchorRegOther u5 (rg_ne (by omega) (by omega) (by omega)) 0).trans
      ((anchorRegOther u4 (rg_ne (by omega) (by omega) (by omega)) side).trans
      ((anchorRegOther u3 (rg_ne (by omega) (by omega) (by omega)) x).trans (anchorRegSelf _ _ _)))
  have hf (l : Fin (n + 1)) :
      (st.reanchor N j).f.symm l = st.f.symm (Equiv.swap j.castSucc (Fin.last n) l) := by
    change st.f.symm ((Equiv.swap j.castSucc (Fin.last n)).symm l) = _
    apply congrArg st.f.symm
    apply (Equiv.swap j.castSucc (Fin.last n)).injective
    rw [Equiv.apply_symm_apply]
    by_cases ha : l = j.castSucc
    · subst l
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hb : l = Fin.last n
      · subst l
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha hb]
  refine ⟨out, ?_, RMExec.seq hstore (RMExec.seq hrun1 (RMExec.seq hrun2
    (RMExec.seq hrun3 (RMExec.seq hrun4 (RMExec.seq hrun5 hrun6)))))⟩
  refine ⟨hout, (hscalar (i := 0) (by omega) (by omega) (by omega) (by omega)).trans h.rs,
    anchorRegSelf _ _ _, hre.trans hdist.symm, ?_,
    (hscalar (i := 4) (by omega) (by omega) (by omega) (by omega)).trans h.re0,
    (hscalar (i := 5) (by omega) (by omega) (by omega) (by omega)).trans h.rq,
    (hscalar (i := 6) (by omega) (by omega) (by omega) (by omega)).trans h.rwd,
    ?_, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN, hI⟩
  · change out.reg (rAl n) = if decide (N - st.xs j < st.xs j) then 1 else 0
    rw [hright]
    exact hral
  · intro l
    rw [hf]
    by_cases ha' : l = j.castSucc
    · subst l; rw [Equiv.swap_apply_left]
      exact hheadA
    · by_cases hb' : l = Fin.last n
      · subst l; rw [Equiv.swap_apply_right]
        exact hheadB
      · have hl := l.isLt
        have hlj : l.val ≠ j.val := fun e => ha' (Fin.ext e)
        have hln : l.val ≠ n := fun e => hb' (Fin.ext e)
        rw [Equiv.swap_apply_of_ne_of_ne ha' hb', hframe]
        · exact h.rhd l
        all_goals exact rg_ne (by omega) (by omega) (by omega)
  · intro l
    change Function.update s.slot j (apos N st.α st.e) l =
      Function.update st.xs j (apos N st.α st.e) l
    by_cases hl : l = j
    · subst l; simp only [Function.update_self]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, h.sl l]


end Agafonov.Holzer.Alg
