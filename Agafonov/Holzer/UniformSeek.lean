module
public import Agafonov.Holzer.UniformInputRead
public import Agafonov.Holzer.UniformRegLangRun
@[expose] public section

/-!
# Seeking the reading head, and finite dispatch on a register

Holzer (2002), Theorem 8. The seek program moves the reserved reading head
to the cell whose index is held in a register (clipped at the Right marker)
and leaves it there. The dispatch program returns a finite label selected by
the value of a register.
-/

namespace Agafonov.Holzer

open Logspace

local notation "V" => headRegValue
local notation "H" => headRegHeads

section Seek

variable {k d : ℕ}

/-- Move the reserved head to the cell addressed by register `x` (Holzer, Theorem 8). -/
def uniformSeek (L : UniformInputLayout k d 3) : HeadProg k Unit :=
  let T := uniformReadTriple L
  headSeq (uniformClear T.z)
    (headSeq (uniformInputRewind L.readHead)
      (headSeq (uniformCopy T)
        (uniformRepeat T.y (headInputMove L.readHead .right))))

/-- Seeking is deterministic (Holzer, Theorem 8). -/
theorem uniformSeek_det (L : UniformInputLayout k d 3) :
    HeadDet (uniformSeek L) := by
  let T := uniformReadTriple L
  unfold uniformSeek
  exact headSeq_det (uniformClear_det T.z)
    (headSeq_det (uniformInputRewind_det L.readHead)
      (headSeq_det (uniformCopy_det T)
        (uniformRepeat_det T.y
          (headInputMove_holds k L.readHead .right).1)))

/-- Seeking succeeds from every position and leaves the reading head at the
clipped address (Holzer, Theorem 8). -/
theorem uniformSeek_exists (L : UniformInputLayout k d 3) (w : List Bool)
    (p : HeadPos k w.length) :
    ∃ q, HeadExec w (uniformSeek L) p () q ∧
      HeadFrame ((uniformReadTriple L).heads ∪ {L.readHead}) p q ∧
      V (uniformReadTriple L).x q = V (uniformReadTriple L).x p ∧
      V (uniformReadTriple L).y q = 0 ∧
      V (uniformReadTriple L).z q = 0 ∧
      (q L.readHead).val = min (V (uniformReadTriple L).x p) (w.length + 1) := by
  let T := uniformReadTriple L
  let i := L.readHead
  have hreadX := uniformRead_fresh_x L
  have hreadY := uniformRead_fresh_y L
  have hreadZ := uniformRead_fresh_z L
  obtain ⟨u0, hclearFrame, hclearValue⟩ :=
    uniformRegValue_exists T.z p 0 (by
      have hb := headRegValue_bound T.z p
      omega)
  have hclear : HeadExec w (uniformClear T.z) p () u0 :=
    (uniformClear_iff T.z w p u0).mpr ⟨hclearFrame, hclearValue⟩
  obtain ⟨⟨⟩, u1, hrewind⟩ :=
    ((headDigitSeek_spec false i).2 w u0 trivial).1
  have hrewindPost :=
    (((headDigitSeek_spec false i).2 w u0 trivial).2 () u1).mp hrewind
  have hleftMarker :=
    (headDigitEnd_iff false w (u1 i)).mpr hrewindPost.2
  have hleft : (u1 i).val = 0 :=
    (headMark_left_iff w (u1 i)).mp hleftMarker
  have hZ_u1 : V T.z u1 = 0 := by
    have hv := uniformRegValue_frame T.z
      (fun j hj => hreadZ ⟨j, hj⟩) hrewindPost.1
    rw [← hv]
    exact hclearValue
  have hX_u1 : V T.x u1 = V T.x p := by
    have hv := uniformRegValue_frame T.x
      (fun j hj => hreadX ⟨j, hj⟩) hrewindPost.1
    have hv0 := uniformRegValue_frame T.x
      (fun j hj => by
        rcases hj with ⟨t, ht⟩
        exact T.xz j t ht.symm) hclearFrame
    omega
  obtain ⟨u2, hframeCp, hxCp, hyCp, hzCp⟩ :=
    uniformTriple_exists T u1 (V T.x u1) (V T.x u1) 0
      (headRegValue_bound T.x u1)
      (headRegValue_bound T.x u1)
      (Nat.zero_lt_of_lt (headRegValue_bound T.x u1))
  have hcopy : HeadExec w (uniformCopy T) u1 () u2 :=
    (uniformCopy_iff T w u1 u2 hZ_u1).mpr ⟨hframeCp, hxCp, hyCp, hzCp⟩
  have hcopyPost := (uniformCopy_iff T w u1 u2 hZ_u1).mp hcopy
  obtain ⟨u3, hwalk, hwalkFrame, hY_u3, hX_u3, hZ_u3, hposU3⟩ :=
    uniformRepeat_right_exists T i hreadX hreadY hreadZ w u2
  have hY_u2 : V T.y u2 = V T.x p := by
    rw [hcopyPost.2.2.1, hX_u1]
  have hiT : i ∉ T.heads := by
    intro h
    rcases h with h | h | h
    · exact hreadX h
    · exact hreadY h
    · exact hreadZ h
  have hposU2 : (u2 i).val = 0 := by
    rw [hframeCp i hiT]
    exact hleft
  have hposEnd : (u3 i).val = min (V T.x p) (w.length + 1) := by
    rw [hposU2, hY_u2] at hposU3
    simpa using hposU3
  have hframeClear : HeadFrame (T.heads ∪ {i}) p u0 :=
    uniformFrame_mono (by intro j hj; exact Or.inl (Or.inr (Or.inr hj))) hclearFrame
  have hframeRewind : HeadFrame (T.heads ∪ {i}) u0 u1 :=
    uniformFrame_mono (by intro j hj; exact Or.inr hj) hrewindPost.1
  have hframeCopy : HeadFrame (T.heads ∪ {i}) u1 u2 :=
    uniformFrame_mono (by intro j hj; exact Or.inl hj) hcopyPost.1
  have hframeWalk : HeadFrame (T.heads ∪ {i}) u2 u3 :=
    uniformFrame_mono (by
      intro j hj
      rcases hj with hj | hj
      · exact Or.inl (Or.inr (Or.inl hj))
      · exact Or.inr hj) hwalkFrame
  have hframe := transfer_frame_trans
    (transfer_frame_trans
      (transfer_frame_trans hframeClear hframeRewind) hframeCopy) hframeWalk
  have hrun : HeadExec w (uniformSeek L) p () u3 := by
    unfold uniformSeek
    rw [headExec_seq_iff]
    refine ⟨u0, hclear, ?_⟩
    rw [headExec_seq_iff]
    refine ⟨u1, hrewind, ?_⟩
    rw [headExec_seq_iff]
    exact ⟨u2, hcopy, hwalk⟩
  refine ⟨u3, hrun, hframe, ?_, hY_u3, ?_, hposEnd⟩
  · rw [hX_u3, hcopyPost.2.1, hX_u1]
  · rw [hZ_u3, hcopyPost.2.2.2]

end Seek

section Dispatch

variable {k d m : ℕ} {ρ : Type}

/-- Dispatch on the value of the temporary, returning a label (Holzer, Theorem 8). -/
def rChainV (L : UniformRegLayout k d (m + 2)) :
    (n : ℕ) → (Fin n → ρ) → HeadProg k ρ
  | 0, _ => .fail
  | n + 1, f =>
      headBind (uniformZero (L.reg (rT m))) fun z =>
        if z then .ret (f ⟨0, Nat.succ_pos n⟩)
        else headSeq (uniformShift false (L.reg (rT m)))
          (rChainV L n fun c => f c.succ)

theorem rChainV_det (L : UniformRegLayout k d (m + 2)) :
    ∀ (n : ℕ) (f : Fin n → ρ), HeadDet (rChainV L n f)
  | 0, _ => HeadDet.fail
  | n + 1, f => by
      unfold rChainV
      refine HeadDet.bind (uniformZero_det _) fun z => ?_
      by_cases hz : z = true
      · rw [ite_eq_left hz]
        exact HeadDet.ret _
      · rw [ite_eq_right hz]
        exact headSeq_det (uniformShift_det _ _) (rChainV_det L n _)

theorem rChainV_exists (L : UniformRegLayout k d (m + 2)) (w : List Bool) :
    ∀ (n : ℕ) (f : Fin n → ρ) (v : ℕ) (hv : v < n) (p : HeadPos k w.length),
      V (L.reg (rT m)) p = v →
      ∃ q, HeadExec w (rChainV L n f) p (f ⟨v, hv⟩) q ∧
        HeadFrame (H (L.reg (rT m))) p q := by
  intro n
  induction n with
  | zero => intro f v hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
      intro f v hv p hT
      by_cases h0 : v = 0
      · subst h0
        refine ⟨p, ?_, transfer_frame_refl _ p⟩
        unfold rChainV
        refine HeadExec.bind (s := true)
          ((uniformZero_iff _ w p p true).mpr ⟨rfl, by simp [hT]⟩) ?_
        show HeadExec w (HeadProg.ret (f ⟨0, Nat.succ_pos n⟩)) p _ p
        exact HeadExec.ret _ p
      · obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        have hb := headRegValue_bound (L.reg (rT m)) p
        obtain ⟨p1, hf1, hv1⟩ :=
          uniformRegValue_exists (L.reg (rT m)) p v' (by omega)
        have hdec : HeadExec w (uniformShift false (L.reg (rT m))) p () p1 :=
          (uniformShift_iff false _ w p p1).mpr ⟨hf1, by
            simp [uniformDelta]
            omega⟩
        obtain ⟨q, he, hq⟩ := ih (fun c => f c.succ) v' (by omega) p1 hv1
        refine ⟨q, ?_, transfer_frame_trans hf1 hq⟩
        unfold rChainV
        refine HeadExec.bind (s := false)
          ((uniformZero_iff _ w p p false).mpr ⟨rfl, by simp [hT]⟩) ?_
        show HeadExec w (headSeq (uniformShift false (L.reg (rT m)))
          (rChainV L n fun c => f c.succ)) p _ q
        exact (headExec_seq_iff w _ _ p q _).mpr ⟨p1, hdec, he⟩

/-- Copy the register into the temporary and dispatch on its value (Holzer, Theorem 8). -/
def rDispatch (L : UniformRegLayout k d (m + 2)) (i : Fin m) (N : ℕ)
    (f : Fin N → ρ) : HeadProg k ρ :=
  headSeq (uniformCopy (rTriT L i)) (rChainV L N f)

theorem rDispatch_det (L : UniformRegLayout k d (m + 2)) (i : Fin m) (N : ℕ)
    (f : Fin N → ρ) : HeadDet (rDispatch L i N f) :=
  headSeq_det (uniformCopy_det _) (rChainV_det L N f)

/-- A frame on one register leaves every other register unchanged (Holzer, Theorem 8). -/
theorem value_of_apart {M n : ℕ} (L : UniformRegLayout k d M) {g j : Fin M}
    (h : g ≠ j) {p q : HeadPos k n} (hf : HeadFrame (H (L.reg j)) p q) :
    V (L.reg g) q = V (L.reg g) p := by
  refine value_of_frame hf (fun t ht => ?_)
  obtain ⟨s, hs⟩ := ht
  exact L.apart g j h t s hs.symm

theorem rDispatch_exists (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    (i : Fin m) (N : ℕ) (f : Fin N → ρ) (v : ℕ) (hv : v < N)
    (p : HeadPos k w.length) (hz : V (L.reg (rZ m)) p = 0)
    (hi : V (L.reg (rI i)) p = v) :
    ∃ q, HeadExec w (rDispatch L i N f) p (f ⟨v, hv⟩) q ∧
      HeadFrame L.heads p q ∧ V (L.reg (rZ m)) q = 0 ∧
      ∀ j : Fin m, V (L.reg (rI j)) q = V (L.reg (rI j)) p := by
  have hb := headRegValue_bound (L.reg (rI i)) p
  obtain ⟨q1, hframeCp, hxCp, hyCp, hzCp⟩ :=
    uniformTriple_exists (rTriT L i) p v v 0 (by omega) (by omega) (by omega)
  have hcopy : HeadExec w (uniformCopy (rTriT L i)) p () q1 :=
    (uniformCopy_iff (rTriT L i) w p q1 hz).mpr
      ⟨hframeCp, hxCp.trans hi.symm, hyCp.trans hi.symm, hzCp⟩
  obtain ⟨q, hchain, hqf⟩ := rChainV_exists L w N f v hv q1 hyCp
  have hsub : (rTriT L i).heads ⊆ L.heads :=
    triple_heads_sub L (rI_ne_rT i) (rI_ne_rZ i) (rT_ne_rZ m)
  refine ⟨q, (headExec_seq_iff w _ _ p q _).mpr ⟨q1, hcopy, hchain⟩,
    transfer_frame_trans (frame_mono hsub hframeCp)
      (frame_mono (reg_heads_sub L (rT m)) hqf), ?_, ?_⟩
  · rw [value_of_apart L (rT_ne_rZ m).symm hqf]
    exact hzCp
  · intro j
    rw [value_of_apart L (rI_ne_rT j) hqf]
    by_cases hj : j = i
    · subst hj
      exact hxCp.trans hi.symm
    · exact value_triple_other L (rI_ne_rT i) (rI_ne_rZ i) (rT_ne_rZ m)
        (rI_ne hj) (rI_ne_rT j) (rI_ne_rZ j) hframeCp

end Dispatch

end Agafonov.Holzer
