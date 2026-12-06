module
public import Agafonov.Holzer.UnaryRM
@[expose] public section

/-!
# Compilation of `RMCmd` and its soundness
-/

namespace Agafonov.Holzer

open Logspace

variable {R S B W M : ℕ} {w : List Bool}

/-! ### state lemmas -/

theorem RMState.setReg_reg (s : RMState R S) (r : Fin R) (v : ℕ) :
    (s.setReg r v).reg r = v := by simp [RMState.setReg]

theorem reg_setReg_le {s : RMState R S} (hr : ∀ i, s.reg i ≤ W) (r : Fin R) {v : ℕ}
    (hv : v ≤ W) : ∀ i, (s.setReg r v).reg i ≤ W := by
  intro i
  show Function.update s.reg r v i ≤ W
  by_cases hi : i = r
  · subst hi; simpa using hv
  · rw [Function.update_of_ne hi]; exact hr i

theorem rmCnt_setSlot_of {c' : Fin (S + 2) → ℕ} {s : RMState R S} {j : Fin S} {v : ℕ}
    (h1 : c' (slotIdx j) = v) (hs : c' (sIdx S) = 0)
    (h2 : ∀ m, m ≠ slotIdx j → m ≠ sIdx S → c' m = rmCnt s m) :
    c' = rmCnt (s.setSlot j v) := by
  refine rmCnt_ext ?_ hs (fun j' => ?_)
  · rw [h2 _ (slotIdx_ne_a j).symm (aIdx_ne_s S)]
    exact rmCnt_a s
  · by_cases hj : j' = j
    · subst hj; simp [RMState.setSlot, h1]
    · rw [h2 _ (fun h => hj (slotIdx_inj h)) (slotIdx_ne_s j'), rmCnt_slot]
      simp [RMState.setSlot, Function.update_of_ne hj]

/-! ### loops -/

def decH (L : RegLayout (S + 2) R) (r : Fin R) : HeadProg (S + 2) Unit :=
  headBind (regDec L r) (fun _ => .ret ())

def whileH (L : RegLayout (S + 2) R) (r : Fin R) (P : HeadProg (S + 2) Unit) :
    HeadProg (S + 2) Unit :=
  .loop (inferInstance : Fintype Unit)
    (fun _ => headBind (regDec L r) (fun b =>
      cond b (headSeq (regInc L r) (headSeq P (.ret (.inl ()))))
        (.ret (.inr ()) : HeadProg (S + 2) (Unit ⊕ Unit)))) ()

theorem decH_det (L : RegLayout (S + 2) R) (r : Fin R) : HeadDet (decH L r) :=
  HeadDet.bind (regDec_det L r) (fun _ => HeadDet.ret _)

theorem whileH_det (L : RegLayout (S + 2) R) (r : Fin R) {P : HeadProg (S + 2) Unit}
    (hP : HeadDet P) : HeadDet (whileH L r P) := by
  unfold whileH
  refine HeadDet.loop () ?_
  intro t
  refine HeadDet.bind (regDec_det L r) ?_
  intro b
  cases b
  · exact HeadDet.ret _
  · exact headSeq_det (regInc_det L r) (headSeq_det hP (HeadDet.ret _))

theorem rz_while_done (E : RMEnv R w B W M) {s : RMState R S} (hr : ∀ i, s.reg i ≤ W)
    (r : Fin R) (P : HeadProg (S + 2) Unit) (hz : s.reg r = 0) :
    Rz w (whileH (primeLayout S R) r P) s s := by
  unfold Rz whileH
  refine ct_loop_unfold _ _ () _ ?_
  refine ct_bind (rz_dec E hr r) ?_
  intro b c' _ ⟨h1, h2⟩
  cases b
  · refine ct_ret ?_
    show c' = rmCnt s
    rw [h2, s.setReg_self r _ (by omega)]
  · exact absurd (h1.mp rfl) (by omega)

theorem rz_inc_back (E : RMEnv R w B W M) {s : RMState R S} (hr : ∀ i, s.reg i ≤ W)
    (r : Fin R) (hpos : 0 < s.reg r) :
    Rz w (regInc (primeLayout S R) r) (s.setReg r (s.reg r - 1)) s := by
  have h1 := reg_setReg_le hr r (v := s.reg r - 1) (by have := hr r; omega)
  have hreg : (s.setReg r (s.reg r - 1)).reg r = s.reg r - 1 := RMState.setReg_reg _ _ _
  have := rz_inc E (s := s.setReg r (s.reg r - 1)) h1 r (by rw [hreg]; have := hr r; omega)
  have e : (s.setReg r (s.reg r - 1)).setReg r ((s.setReg r (s.reg r - 1)).reg r + 1) = s := by
    rw [hreg, RMState.setReg_setReg, show s.reg r - 1 + 1 = s.reg r by omega]
    exact RMState.setReg_self s r _ rfl
  rw [e] at this
  exact this

theorem rz_while_step (E : RMEnv R w B W M) {s s1 s2 : RMState R S}
    (hr : ∀ i, s.reg i ≤ W) (r : Fin R) (P : HeadProg (S + 2) Unit)
    (hpos : 0 < s.reg r) (hP : Rz w P s s1)
    (hW : Rz w (whileH (primeLayout S R) r P) s1 s2) :
    Rz w (whileH (primeLayout S R) r P) s s2 := by
  unfold Rz whileH at hW ⊢
  refine ct_loop_unfold _ _ () _ ?_
  refine ct_bind (rz_dec E hr r) ?_
  intro b c' _ ⟨h1, h2⟩
  cases b
  · exact absurd (h1.mpr hpos) (by simp)
  · subst h2
    show CTr w (headSeq (regInc (primeLayout S R) r)
      (headSeq P (.ret (Sum.inl () : Unit ⊕ Unit)))) _ _
    refine ct_seq (A := fun c'' => c'' = rmCnt s) (rz_inc_back E hr r hpos) ?_
    intro c'' _ hc''
    subst hc''
    refine ct_seq (A := fun c''' => c''' = rmCnt s1) hP ?_
    intro c''' _ hc'''
    subst hc'''
    exact ct_ret hW

theorem rz_incs (E : RMEnv R w B W M) (r : Fin R) :
    ∀ (n : ℕ) {s : RMState R S}, (∀ i, s.reg i ≤ W) → s.reg r + n ≤ W →
      Rz w (repH n (regInc (primeLayout S R) r)) s (s.setReg r (s.reg r + n))
  | 0, s, _, _ => by
    show Rz w (.ret ()) s (s.setReg r (s.reg r + 0))
    have e : s.setReg r (s.reg r + 0) = s := s.setReg_self r _ rfl
    rw [e]
    exact rz_ret s
  | n + 1, s, hr, h => by
    show Rz w (headSeq (regInc (primeLayout S R) r) (repH n (regInc (primeLayout S R) r))) s _
    have h1 := rz_inc E hr r (by omega)
    have hr' := reg_setReg_le hr r (v := s.reg r + 1) (by omega)
    have hreg : (s.setReg r (s.reg r + 1)).reg r = s.reg r + 1 := RMState.setReg_reg _ _ _
    have h2 := rz_incs E r n hr' (by rw [hreg]; omega)
    rw [hreg, RMState.setReg_setReg, show s.reg r + 1 + n = s.reg r + (n + 1) by omega] at h2
    exact rz_seq h1 h2

theorem rz_clear (E : RMEnv R w B W M) (r : Fin R) :
    ∀ (n : ℕ) {s : RMState R S}, (∀ i, s.reg i ≤ W) → s.reg r = n →
      Rz w (whileH (primeLayout S R) r (decH (primeLayout S R) r)) s (s.setReg r 0)
  | 0, s, hr, h0 => by
    rw [s.setReg_self r 0 h0]
    exact rz_while_done E hr r _ h0
  | n + 1, s, hr, hn => by
    have hdec : Rz w (decH (primeLayout S R) r) s (s.setReg r (s.reg r - 1)) :=
      ct_bind (rz_dec E hr r) (fun b c' _ ⟨_, h2⟩ => ct_ret h2)
    have hr' := reg_setReg_le hr r (v := s.reg r - 1) (by have := hr r; omega)
    have hreg : (s.setReg r (s.reg r - 1)).reg r = n := by
      rw [RMState.setReg_reg]; omega
    have h2 := rz_clear E r n hr' hreg
    rw [RMState.setReg_setReg] at h2
    exact rz_while_step E hr r _ (by omega) hdec h2

/-! ### compile -/

noncomputable def rmCompile (B : ℕ) (hB : 0 < B) {R S : ℕ} : RMCmd R S → HeadProg (S + 2) Unit
  | .skip => .ret ()
  | .seq c d => headSeq (rmCompile B hB c) (rmCompile B hB d)
  | .inc r => regInc (primeLayout S R) r
  | .dec r => decH (primeLayout S R) r
  | .ifZ r c d => headBind (regDec (primeLayout S R) r) (fun b =>
      cond b (headSeq (regInc (primeLayout S R) r) (rmCompile B hB d)) (rmCompile B hB c))
  | .whileNZ r c => whileH (primeLayout S R) r (rmCompile B hB c)
  | .slotInc j => mvH (slotIdx j) .right
  | .slotDec j => mvH (slotIdx j) .left
  | .slotClr j => clrH (slotIdx j)
  | .slotFill j => fillH (slotIdx j)
  | .ifSlot j c0 cN cm => headBind (HeadProg.read (slotIdx j)) (fun a =>
      match a with
      | .leftEnd => rmCompile B hB c0
      | .rightEnd => rmCompile B hB cN
      | .bit _ => rmCompile B hB cm)
  | .popLow j r => headBind (divRemC B hB (slotIdx j) (sIdx S)) (fun d =>
      headSeq (whileH (primeLayout S R) r (decH (primeLayout S R) r))
        (repH d.val (regInc (primeLayout S R) r)))
  | .pushTop1 j => pushTopN B (slotIdx j) (sIdx S) 1

theorem rmCompile_det (B : ℕ) (hB : 0 < B) {R S : ℕ} (c : RMCmd R S) :
    HeadDet (rmCompile B hB c) := by
  induction c with
  | skip => exact HeadDet.ret _
  | seq c d ihc ihd => exact headSeq_det ihc ihd
  | inc r => exact regInc_det _ r
  | dec r => exact decH_det _ r
  | ifZ r c d ihc ihd =>
    refine HeadDet.bind (regDec_det _ r) ?_
    intro b
    cases b
    · exact ihc
    · exact headSeq_det (regInc_det _ r) ihd
  | whileNZ r c ih => exact whileH_det _ r ih
  | slotInc j => exact det_mvH _ _
  | slotDec j => exact det_mvH _ _
  | slotClr j => exact clrH_det _
  | slotFill j => exact fillH_det _
  | ifSlot j c0 cN cm ih0 ihN ihm =>
    refine HeadDet.bind (HeadDet.read _) ?_
    intro a
    cases a
    · exact ih0
    · exact ihm
    · exact ihN
  | popLow j r =>
    refine HeadDet.bind (divRemC_det _ _ _ _) ?_
    intro d
    exact headSeq_det (whileH_det _ r (decH_det _ r)) (det_repH (regInc_det _ r) _)
  | pushTop1 j => exact pushTopN_det _ _ _ _

theorem rm_sound (E : RMEnv R w B W M) {c : RMCmd R S} {s s' : RMState R S}
    (h : RMExec B W M c s s') :
    RMInv B W M s → Rz w (rmCompile B E.hB c) s s' := by
  induction h with
  | skip s => intro hs; exact rz_ret s
  | seq h1 h2 ih1 ih2 =>
    intro hs
    exact rz_seq (ih1 hs) (ih2 (rm_exec_inv h1 hs))
  | inc hlt => intro hs; exact rz_inc E hs.1 _ hlt
  | dec r s =>
    intro hs
    exact ct_bind (rz_dec E hs.1 r) (fun b c' _ ⟨_, h2⟩ => ct_ret h2)
  | @ifZ_z r c d s s' hz _ ih =>
    intro hs
    refine ct_bind (rz_dec E hs.1 r) ?_
    intro b c' _ ⟨h1, h2⟩
    cases b
    · show CTr w (rmCompile B E.hB c) c' _
      subst h2
      rw [s.setReg_self r _ (by omega)]
      exact ih hs
    · exact absurd (h1.mp rfl) (by omega)
  | @ifZ_nz r c d s s' hpos _ ih =>
    intro hs
    refine ct_bind (rz_dec E hs.1 r) ?_
    intro b c' _ ⟨h1, h2⟩
    cases b
    · exact absurd (h1.mpr hpos) (by simp)
    · show CTr w (headSeq (regInc (primeLayout S R) r) (rmCompile B E.hB d)) c' _
      subst h2
      exact rz_seq (rz_inc_back E hs.1 r hpos) (ih hs)
  | whileNZ_done hz => intro hs; exact rz_while_done E hs.1 _ _ hz
  | whileNZ_step hpos h1 h2 ih1 ih2 =>
    intro hs
    exact rz_while_step E hs.1 _ _ hpos (ih1 hs) (ih2 (rm_exec_inv h1 hs))
  | @slotInc j s hlt =>
    intro hs
    have hc : rmCnt s (slotIdx j) < w.length + 1 := by rw [rmCnt_slot, E.hN]; omega
    refine ct_weaken (ct_inc' (w := w) (slotIdx j) (rmCnt s) hc) ?_
    intro _ c' ⟨h1, h2⟩
    exact rmCnt_setSlot_of (by rw [h1, rmCnt_slot])
      (by rw [h2 _ (slotIdx_ne_s j).symm, rmCnt_s]) (fun m hm _ => h2 m hm)
  | @slotDec j s hpos =>
    intro hs
    have hc : 1 ≤ rmCnt s (slotIdx j) := by rw [rmCnt_slot]; omega
    refine ct_weaken (ct_dec' (w := w) (slotIdx j) (rmCnt s) hc) ?_
    intro _ c' ⟨h1, h2⟩
    exact rmCnt_setSlot_of (by rw [rmCnt_slot] at h1; omega)
      (by rw [h2 _ (slotIdx_ne_s j).symm, rmCnt_s]) (fun m hm _ => h2 m hm)
  | slotClr j s =>
    intro hs
    refine ct_weaken (ct_clr (w := w) (slotIdx j) (rmCnt s)) ?_
    intro _ c' ⟨h1, h2⟩
    exact rmCnt_setSlot_of h1
      (by rw [h2 _ (slotIdx_ne_s j).symm, rmCnt_s]) (fun m hm _ => h2 m hm)
  | slotFill j s =>
    intro hs
    refine ct_weaken (ct_fill' (w := w) (slotIdx j) (rmCnt s)) ?_
    intro _ c' ⟨h1, h2⟩
    exact rmCnt_setSlot_of (by rw [h1, E.hN])
      (by rw [h2 _ (slotIdx_ne_s j).symm, rmCnt_s]) (fun m hm _ => h2 m hm)
  | @ifSlot_0 j c0 cN cm s s' hz _ ih =>
    intro hs
    refine ct_bind (ct_read (w := w) (slotIdx j) (rmCnt s)) ?_
    intro a c' _ ⟨h1, h2, h3⟩
    subst h1
    have ha : a = .leftEnd := h2.mpr (by rw [rmCnt_slot]; exact hz)
    subst ha
    exact ih hs
  | @ifSlot_N j c0 cN cm s s' hz _ ih =>
    intro hs
    refine ct_bind (ct_read (w := w) (slotIdx j) (rmCnt s)) ?_
    intro a c' _ ⟨h1, h2, h3⟩
    subst h1
    have ha : a = .rightEnd := h3.mpr (by rw [rmCnt_slot, E.hN]; exact hz)
    subst ha
    exact ih hs
  | @ifSlot_m j c0 cN cm s s' hz hn _ ih =>
    intro hs
    refine ct_bind (ct_read (w := w) (slotIdx j) (rmCnt s)) ?_
    intro a c' _ ⟨h1, h2, h3⟩
    subst h1
    cases a with
    | leftEnd => exact absurd (by rw [← rmCnt_slot]; exact h2.mp rfl) hz
    | rightEnd =>
      exact absurd (by rw [← E.hN, ← rmCnt_slot]; exact h3.mp rfl) hn
    | bit b => exact ih hs
  | @popLow j r s hle =>
    intro hs
    have hx : rmCnt s (slotIdx j) ≤ w.length + 1 := by rw [rmCnt_slot, E.hN]; exact hs.2 j
    refine ct_bind (A := fun d c' => c' = rmCnt (s.setSlot j (s.slot j / B)) ∧
      d.val = s.slot j % B) ?_ ?_
    · refine ct_weaken (ct_divRem (w := w) B E.hB (slotIdx j) (sIdx S)
        (slotIdx_ne_s j) (rmCnt s) (rmCnt_s s) hx) ?_
      intro d c' ⟨h1, h2, h3, h4⟩
      exact ⟨rmCnt_setSlot_of (by rw [h1, rmCnt_slot]) h3 h4, by rw [h2, rmCnt_slot]⟩
    · intro d c' _ ⟨h1, h2⟩
      subst h1
      have hs1 : RMInv B W M (s.setSlot j (s.slot j / B)) :=
        hs.setSlot j (le_trans (Nat.div_le_self _ _) (hs.2 j))
      have hcl := rz_clear E r _ hs1.1 (rfl : (s.setSlot j (s.slot j / B)).reg r = _)
      have hr0 := reg_setReg_le hs1.1 r (v := 0) (Nat.zero_le _)
      have hin := rz_incs E r d.val hr0 (by
        rw [RMState.setReg_reg, h2]; omega)
      rw [RMState.setReg_setReg, RMState.setReg_reg, h2, Nat.zero_add] at hin
      have hd : d.val = s.slot j % B := h2
      rw [hd]
      exact rz_seq hcl hin
  | @pushTop1 j s hle =>
    intro hs
    have hx : rmCnt s (slotIdx j) + 1 * M ≤ w.length + 1 := by
      rw [rmCnt_slot, E.hN]; omega
    refine ct_weaken (ct_pushTop (w := w) B M (slotIdx j) (sIdx S) 1 (slotIdx_ne_s j)
      E.hN (rmCnt s) (rmCnt_s s) hx) ?_
    intro _ c' ⟨h1, h2, h3⟩
    exact rmCnt_setSlot_of (by rw [h1, rmCnt_slot]; omega) h2 h3

end Agafonov.Holzer
