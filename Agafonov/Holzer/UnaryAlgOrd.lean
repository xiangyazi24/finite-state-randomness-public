module
public import Agafonov.Holzer.UnaryAlgMoveCheck
@[expose] public section

/-!
# The ordinary step of the unary simulation

After the legality check, the program advances the slots and scalar registers.
The complete step either returns a blocked configuration or represents the
next configuration in the simulation for Holzer's Theorem 17.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim Agafonov.Holzer.Diag

variable {n : ℕ}

namespace RT

variable {S : ℕ} {α : Type} {B : ℕ} {R : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}

/-- Increment a slot. -/
theorem incrementSlot (j : Fin S)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → s.slot j < B * M)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setSlot j (s.slot j + 1))) :
    RT B P Q :=
  RT.ofFun (.slotInc j) (fun _ _ _ s => s.setSlot j (s.slot j + 1))
    (fun W M a s hs hp => RMExec.slotInc (hP W M a s hs hp)) hQ

/-- Decrement a slot. -/
theorem decrementSlot (j : Fin S)
    (hP : ∀ W M a s, RMInv B W M s → P W M a s → 0 < s.slot j)
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (s.setSlot j (s.slot j - 1))) :
    RT B P Q :=
  RT.ofFun (.slotDec j) (fun _ _ _ s => s.setSlot j (s.slot j - 1))
    (fun W M a s hs hp => RMExec.slotDec (hP W M a s hs hp)) hQ

end RT

/-- The sum of the badness of all heads is written to `rBad`. -/
theorem badLoop (B : ℕ) :
    RT (S := n) B (fun W M (p : Gp n) s => Stg n B W M p s)
      (fun W M p s => Stg n B W M p s ∧
        s.reg (rBad n) = bsum (bvF (B * M) p.1.st p.2.1) (n + 1)) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hset : RT (S := n) B (fun W M (p : Gp n) s => Stg n B W M p s)
      (fun W M p s => Stg n B W M p s ∧ s.reg (rBad n) = 0) := by
    refine RT.setC (Zf := fun p : Gp n => p.1.Z) (rBad n) 0 (plain_ge (by omega) (by omega)) ?_ ?_
    · intro W M p s _ hp
      exact ⟨hp.1.1.1.good, by omega⟩
    · intro W M p s _ hp
      refine ⟨hp.upd (i := 30) (sfree_idx (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (by omega), ?_⟩
      simp [RMState.setReg]
  have hl := RT.loopRange (R := Rn n) (S := n) (B := B) (α := Gp n) (n + 1)
    (fun k W M p s => Stg n B W M p s ∧
      s.reg (rBad n) = bsum (bvF (B * M) p.1.st p.2.1) k) ?_
  · exact RT.seq hset (RT.mono hl (fun W M p s _ hp => ⟨hp.1, by simpa [bsum] using hp.2⟩)
      (fun _ _ _ _ _ hq => hq))
  · intro k hk
    have hnk : k < n + 1 := hk
    refine RT.asgG (fun p : Gp n => p.1.Z) (rBad n)
      (.add (.reg (rBad n)) (.add (.mul (.sub (.const 1) (.reg (rMv n k)))
        (.sub (.const 1) (.reg (rVw n k))))
        (.mul (.sub (.reg (rMv n k)) (.const 1)) (.sub (.reg (rVw n k)) (.const 1)))))
      ?_ ?_ (plain_ge (by omega) (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
    · intro r hr
      have hr' : r = rBad n ∨ r = rMv n k ∨ r = rVw n k := by simp [Ex.regs] at hr; tauto
      rcases hr' with rfl | rfl | rfl
      · exact plain_ge (by omega) (by omega)
      · exact plain_arr (h := k) (c := 0) (by omega) (by omega)
      · exact plain_arr (by omega) (by omega)
    · simp [Ex.dep]
    · intro r hr
      have hr' : r = rBad n ∨ r = rMv n k ∨ r = rVw n k := by simp [Ex.regs] at hr; tauto
      rcases hr' with rfl | rfl | rfl
      · exact smallReg_rg (i := 30) (by omega) (by omega) (by omega) (by omega)
      · exact smallReg_rg (i := 80 + 8 * k) (by omega) (by omega) (by omega) (by omega)
      · exact smallReg_rg (i := 80 + 8 * k + 2) (by omega) (by omega) (by omega) (by omega)
    · intro W M p s _ hp
      refine ⟨hp.1.1.1.1.good, ?_, by simp [Ex.dpos]⟩
      have := hp.1.1.1.1.zle
      simp [Ex.cle]
      omega
    · intro W M p s _ hp
      have hmv := hp.1.2.1 ⟨k, hnk⟩
      have hvw := hp.1.1.2 ⟨k, hnk⟩
      have hev : Ex.eval s.reg (.add (.reg (rBad n)) (.add (.mul (.sub (.const 1) (.reg (rMv n k)))
          (.sub (.const 1) (.reg (rVw n k))))
          (.mul (.sub (.reg (rMv n k)) (.const 1)) (.sub (.reg (rVw n k)) (.const 1))))) =
          bsum (bvF (B * M) p.1.st p.2.1) (k + 1) := by
        simp only [Ex.eval, bsum, bvF, bv, mvN, wf, dite_eq_left hnk, hp.2]
        simp only [] at hmv hvw
        rw [hmv, hvw]
      rw [hev]
      refine ⟨hp.1.upd (i := 30) (sfree_idx (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) ?_, ?_⟩
      · have h1 := bsum_le (bvF (B * M) p.1.st p.2.1) (bvF_le _ _ _) (k + 1)
        have := hp.1.1.1.1.hz2
        omega
      · simp [RMState.setReg]

/-! ### the slot loop -/

theorem RepC.zW {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s) :
    Z ≤ W := by
  have h1 := h.good.hZ
  have h2 := h.good.hW
  have : Z ≤ Z ^ 6 := Nat.le_self_pow (by norm_num) Z
  omega

theorem RepC.ofReg {W Z e N : ℕ} {st : St n} {s s' : RMState (Rn n) n}
    (h : RepC n W Z e N st s) (hreg : s'.reg = s.reg) : RepC n W Z e N st s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN⟩
  · rw [hreg]; exact h.good
  · rw [hreg]; exact h.rs
  · rw [hreg]; exact h.rm
  · rw [hreg]; exact h.re
  · rw [hreg]; exact h.ral
  · rw [hreg]; exact h.re0
  · rw [hreg]; exact h.rq
  · rw [hreg]; exact h.rwd
  · intro j; rw [hreg]; exact h.rhd j

/-- The new position of location `j`. -/
def newx (st : St n) (mv : Fin (n + 1) → Fin 3) (j : Fin n) : ℕ :=
  st.xs j + (mv (st.f.symm j.castSucc)).val - 1

/-- Invariant of the slot loop. -/
def SlI (n B W M : ℕ) (p : Gp n) (k : ℕ) (s : RMState (Rn n) n) : Prop :=
  RepC n W p.1.Z p.1.e (B * M) p.1.st s ∧
  (∀ h : Fin (n + 1), s.reg (rMv n h.val) = (p.2.1 h).val) ∧
  Legal (B * M) p.2.1 (fun h => p.1.st.lp (B * M) (p.1.st.f h)) ∧
  (∀ j : Fin n, s.slot j = if j.val < k then newx p.1.st p.2.1 j else p.1.st.xs j) ∧
  s.reg (rDst n) = p.2.2

theorem SlI.set {B W M : ℕ} {p : Gp n} {k : ℕ} {s s' : RMState (Rn n) n}
    (h : SlI n B W M p k s) (hk : k < n) (hreg : s'.reg = s.reg)
    (hv : s'.slot ⟨k, hk⟩ = newx p.1.st p.2.1 ⟨k, hk⟩)
    (hrest : ∀ j : Fin n, j.val ≠ k → s'.slot j = s.slot j) : SlI n B W M p (k + 1) s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, h3, fun j => ?_, ?_⟩
  · exact h1.ofReg hreg
  · intro hh; rw [hreg]; exact h2 hh
  · by_cases hjk : j.val = k
    · have : j = ⟨k, hk⟩ := Fin.ext hjk
      subst this
      rw [hv]; simp
    · rw [hrest j hjk, h4 j]
      have : (j.val < k + 1) ↔ (j.val < k) := by omega
      simp only [this]
  · rw [hreg]; exact h5

theorem SlI.slot_k {B W M : ℕ} {p : Gp n} {k : ℕ} {s : RMState (Rn n) n}
    (h : SlI n B W M p k s) (hk : k < n) : s.slot ⟨k, hk⟩ = p.1.st.xs ⟨k, hk⟩ := by
  have := h.2.2.2.1 ⟨k, hk⟩
  simpa using this

theorem SlI.leg0 {B W M : ℕ} {p : Gp n} {k : ℕ} {s : RMState (Rn n) n}
    (h : SlI n B W M p k s) (hk : k < n)
    (h0 : (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val = 0) : p.1.st.xs ⟨k, hk⟩ ≠ 0 := by
  have := (h.2.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).1 (Fin.ext (by simpa using h0))
  simp only [Equiv.apply_symm_apply, lp_cast] at this
  exact this

theorem SlI.leg2 {B W M : ℕ} {p : Gp n} {k : ℕ} {s : RMState (Rn n) n}
    (h : SlI n B W M p k s) (hk : k < n)
    (h0 : (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val = 2) :
    p.1.st.xs ⟨k, hk⟩ ≠ B * M := by
  have := (h.2.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).2 (Fin.ext (by simpa using h0))
  simp only [Equiv.apply_symm_apply, lp_cast] at this
  exact this

theorem slotStep (B : ℕ) (k : ℕ) (hk : k < n) :
    RT (S := n) B (fun W M (p : Gp n) s => SlI n B W M p k s)
      (fun W M p s => SlI n B W M p (k + 1) s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have g : RT (S := n) B (fun W M (p : Gp n) s => SlI n B W M p k s)
      (fun W M p s => SlI n B W M p k s ∧
        s.reg (rMl n k) = (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val) := by
    refine RT.gather (rFl n) (rHd n k) (rMl n k) (fun i => rMv n i) (n + 1) ?_
      (plain_arr (by omega) (by omega)) (plain_fl n) (plain_arr (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega))
      (fun i hi => plain_arr (h := i) (c := 0) (by omega) (by omega)) ?_ ?_ ?_ ?_
    · intro W M p s _ hp
      have := hp.1.zW
      have := hp.1.hz2
      omega
    · intro W M p s _ hp; exact hp.1.good.hc
    · intro W M p s _ hp; exact hp.1.good.hf
    · intro W M p s _ hp
      have := hp.1.rhd (Fin.castSucc ⟨k, hk⟩)
      have h2 := (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩)).isLt
      show s.reg (rHd n k) < n + 1
      rw [show s.reg (rHd n k) = _ from this]
      exact h2
    · intro W M p s _ hp
      have hidx : s.reg (rHd n k) = (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩)).val :=
        hp.1.rhd (Fin.castSucc ⟨k, hk⟩)
      have hmv := hp.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))
      have hlt := (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).isLt
      have hz := hp.1.good.hZ
      have hv : s.reg (rMv n (s.reg (rHd n k))) =
          (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val := by rw [hidx]; exact hmv
      rw [hv]
      refine ⟨⟨hp.1.upd (i := 80 + 8 * k + 4) (free_arr (by omega) (by omega) (by omega)
        (by omega)) (by omega), fun hh => ?_, hp.2.2.1, fun j => hp.2.2.2.1 j, ?_⟩, ?_⟩
      · simp only [RMState.setReg]
        rw [Function.update_of_ne (rg_ne (by have := hh.isLt; omega) (by omega) (by
          have := hh.isLt; omega))]
        exact hp.2.1 hh
      · simp only [RMState.setReg]
        rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
        exact hp.2.2.2.2
      · simp [RMState.setReg]
  have sw := RT.switch0 (B := B) (α := Gp n)
    (P := fun W M (p : Gp n) s => SlI n B W M p k s ∧
      s.reg (rMl n k) = (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val)
    (Q := fun W M p s => SlI n B W M p (k + 1) s) (registerEnv n) (rFl n) (rMl n k) 3 ?_
    (plain_arr (by omega) (by omega)) (plain_fl n) (rg_ne (by omega) (by omega) (by omega))
    (by show 5 ≤ 12; omega) ?_ ?_ ?_
  · refine RT.seq g (RT.mono sw (fun W M p s _ hp => ⟨hp, ?_⟩) (fun _ _ _ _ _ hq => hq))
    rw [hp.2]
    exact (p.2.1 _).isLt
  · intro W M p s _ hp
    have := hp.1.1.zW
    have := hp.1.1.good.hZ
    omega
  · intro W M p s _ hp; exact hp.1.1.good.hc
  · intro W M p s _ hp; exact hp.1.1.good.hf
  · intro i hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · refine RT.decrementSlot ⟨k, hk⟩ ?_ ?_
      · intro W M p s _ hp
        have := hp.1.1.slot_k hk
        have h0 := hp.1.1.leg0 hk (by rw [← hp.1.2]; exact hp.2)
        omega
      · intro W M p s _ hp
        have hsl := hp.1.1.slot_k hk
        have h0 : (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val = 0 := by
          rw [← hp.1.2]; exact hp.2
        refine hp.1.1.set hk rfl ?_ ?_
        · simp only [RMState.setSlot, Function.update_self, newx, hsl, h0]
          omega
        · intro j hj
          simp only [RMState.setSlot]
          rw [Function.update_of_ne (fun h => hj (by rw [h]))]
    · refine RT.mono (RT.skip (P := fun W M (p : Gp n) s => SlI n B W M p (k + 1) s))
        (fun W M p s _ hp => ?_) (fun _ _ _ _ _ hq => hq)
      have hsl := hp.1.1.slot_k hk
      have h0 : (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val = 1 := by
        rw [← hp.1.2]; exact hp.2
      refine hp.1.1.set hk rfl ?_ (fun j _ => rfl)
      simp only [newx, hsl, h0]
      omega
    · refine RT.incrementSlot ⟨k, hk⟩ ?_ ?_
      · intro W M p s hs hp
        have h1 := hp.1.1.slot_k hk
        have h0 := hp.1.1.leg2 hk (by rw [← hp.1.2]; exact hp.2)
        have h2 := hs.2 ⟨k, hk⟩
        omega
      · intro W M p s _ hp
        have hsl := hp.1.1.slot_k hk
        have h0 : (p.2.1 (p.1.st.f.symm (Fin.castSucc ⟨k, hk⟩))).val = 2 := by
          rw [← hp.1.2]; exact hp.2
        refine hp.1.1.set hk rfl ?_ ?_
        · simp only [RMState.setSlot, Function.update_self, newx, hsl, h0]
          omega
        · intro j hj
          simp only [RMState.setSlot]
          rw [Function.update_of_ne (fun h => hj (by rw [h]))]

theorem slotLoop (B : ℕ) :
    RT (S := n) B (fun W M (p : Gp n) s => SlI n B W M p 0 s)
      (fun W M p s => SlI n B W M p n s) :=
  RT.loopRange (R := Rn n) (S := n) (B := B) (α := Gp n) n
    (fun k W M p s => SlI n B W M p k s) (fun k hk => slotStep B k hk)

theorem codeTab_valid (k e : ℕ) (h : 0 < codeQ e) : (codeTab k e).Valid := by
  refine ⟨h, fun s _ v s' m hact => ?_⟩
  simp only [codeTab, codeAct] at hact
  split_ifs at hact
  · injection hact with h1
    injection h1 with h2 _
    rw [← h2]
    exact Nat.mod_lt _ h

theorem legal_of_bad {N : ℕ} (hN : 0 < N) (st : St n) (mv : Fin (n + 1) → Fin 3)
    (h : bsum (bvF N st mv) (n + 1) = 0) : Legal N mv (fun h => st.lp N (st.f h)) := by
  intro i
  have h0 := (bsum_eq_zero _ _).1 h i.val i.isLt
  have h0' : bv (mv i).val (vw N (st.lp N (st.f i))).val = 0 := by
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simpa [bvF, mvN, wf, hi] using h0
  have h1 := (bv_eq_zero _ _ (by have := (mv i).isLt; omega)
    (by have := (vw N (st.lp N (st.f i))).isLt; omega)).1 h0'
  constructor
  · intro hm hx
    refine h1.1 ⟨by rw [hm]; rfl, ?_⟩
    have hx' : st.lp N (st.f i) = 0 := hx
    rw [hx']; exact vw_zero N
  · intro hm hx
    refine h1.2 ⟨by rw [hm]; rfl, ?_⟩
    have hx' : st.lp N (st.f i) = N := hx
    rw [hx']; exact vw_N N hN

theorem RepC.b3 {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    (i : ℕ) (hi : i < 3) : s.reg (rg n i) ≤ Z :=
  h.good.hb _ (smallReg_rg (by omega) (by omega) (by omega) (by omega))

theorem RepC.setS {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    (v : ℕ) (hv : v ≤ Z) : RepC n W Z e N {st with s := v} (s.setReg (rS n) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have h1 := h.scal v (s.reg (rM n)) (s.reg (rE n)) hv (h.b3 1 (by omega)) (h.b3 2 (by omega))
    (st2 := {st with s := v}) rfl h.rm.symm h.re.symm rfl rfl
  have e1 : (s.setReg (rS n) v).setReg (rM n) (s.reg (rM n)) = s.setReg (rS n) v :=
    RMState.setReg_self _ _ _ (by
      simp only [RMState.setReg]
      rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))])
  have e2 : (s.setReg (rS n) v).setReg (rE n) (s.reg (rE n)) = s.setReg (rS n) v :=
    RMState.setReg_self _ _ _ (by
      simp only [RMState.setReg]
      rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))])
  rw [e1, e2] at h1
  exact h1

theorem RepC.setM {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    (v : ℕ) (hv : v ≤ Z) : RepC n W Z e N {st with m := v} (s.setReg (rM n) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have h1 := h.scal (s.reg (rS n)) v (s.reg (rE n)) (h.b3 0 (by omega)) hv (h.b3 2 (by omega))
    (st2 := {st with m := v}) h.rs.symm rfl h.re.symm rfl rfl
  have e1 : s.setReg (rS n) (s.reg (rS n)) = s := RMState.setReg_self _ _ _ rfl
  have e2 : (s.setReg (rM n) v).setReg (rE n) (s.reg (rE n)) = s.setReg (rM n) v :=
    RMState.setReg_self _ _ _ (by
      simp only [RMState.setReg]
      rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))])
  rw [e1, e2] at h1
  exact h1

theorem RepC.setE {W Z e N : ℕ} {st : St n} {s : RMState (Rn n) n} (h : RepC n W Z e N st s)
    (v : ℕ) (hv : v ≤ Z) : RepC n W Z e N {st with e := v} (s.setReg (rE n) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have h1 := h.scal (s.reg (rS n)) (s.reg (rM n)) v (h.b3 0 (by omega)) (h.b3 1 (by omega)) hv
    (st2 := {st with e := v}) h.rs.symm h.rm.symm rfl rfl rfl
  have e1 : s.setReg (rS n) (s.reg (rS n)) = s := RMState.setReg_self _ _ _ rfl
  have e2 : s.setReg (rM n) (s.reg (rM n)) = s := RMState.setReg_self _ _ _ rfl
  rw [e1, e2] at h1
  exact h1

theorem RepC.congr {W Z e N : ℕ} {st st2 : St n} {s : RMState (Rn n) n}
    (h : RepC n W Z e N st s) (hs : st2.s = st.s) (hm : st2.m = st.m) (he : st2.e = st.e)
    (hf : st2.f = st.f) (ha : st2.α = st.α) : RepC n W Z e N st2 s := by
  refine ⟨h.good, ?_, ?_, ?_, ?_, h.re0, h.rq, h.rwd, ?_, h.hq0, h.hz1, h.hz2, h.hz3, h.hz4, h.hN⟩
  · rw [hs]; exact h.rs
  · rw [hm]; exact h.rm
  · rw [he]; exact h.re
  · rw [ha]; exact h.ral
  · intro j; rw [hf]; exact h.rhd j

theorem RT.guard {R S : ℕ} {α : Type} {B : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}
    (φ : α → Prop) (h : RT B P Q) :
    RT B (fun W M a s => P W M a s ∧ φ a) (fun W M a s => Q W M a s ∧ φ a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun W M a s hs hp => ?_⟩
  obtain ⟨s', hq, he⟩ := hc W M a s hs hp.1
  exact ⟨s', ⟨hq, hp.2⟩, he⟩

/-- The move of the anchor head. -/
def mvA (p : Gp n) : ℕ := (p.2.1 (p.1.st.f.symm (Fin.last n))).val

/-- The new anchor offset. -/
def newE (p : Gp n) : ℕ :=
  if p.1.st.α then p.1.st.e + 1 - mvA p else p.1.st.e + mvA p - 1

/-- Numeric side conditions of the scalar phase. -/
def Phi (p : Gp n) : Prop :=
  p.1.st.e + 1 ≤ p.1.Z ∧ p.1.st.m + 1 ≤ p.1.Z ∧ p.2.2 ≤ p.1.Z

/-- The scalar phase: the state registers are updated, the slots are final. -/
def FIn (n B W M : ℕ) (p : Gp n) (st3 : St n) (s : RMState (Rn n) n) : Prop :=
  RepC n W p.1.Z p.1.e (B * M) st3 s ∧ (∀ j : Fin n, s.slot j = newx p.1.st p.2.1 j) ∧
  s.reg (rDst n) = p.2.2 ∧ s.reg (rMl n n) = mvA p

theorem FIn.up3 {B W M : ℕ} {p : Gp n} {st3 st4 : St n} {s : RMState (Rn n) n}
    (h : FIn n B W M p st3 s) (r : Fin (Rn n)) (hr : r = rS n ∨ r = rM n ∨ r = rE n) (v : ℕ)
    (hR : RepC n W p.1.Z p.1.e (B * M) st4 (s.setReg r v)) : FIn n B W M p st4 (s.setReg r v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hne : r ≠ rDst n ∧ r ≠ rMl n n := by
    rcases hr with rfl | rfl | rfl <;>
    exact ⟨rg_ne (by omega) (by omega) (by omega), rg_ne (by omega) (by omega) (by omega)⟩
  refine ⟨hR, fun j => ?_, ?_, ?_⟩
  · exact h.2.1 j
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (Ne.symm hne.1)]
    exact h.2.2.1
  · simp only [RMState.setReg]
    rw [Function.update_of_ne (Ne.symm hne.2)]
    exact h.2.2.2

/-- The expression for the new anchor offset. -/
def eE (n : ℕ) : Ex (Rn n) :=
  .add (.mul (.reg (rAl n)) (.sub (.add (.reg (rE n)) (.const 1)) (.reg (rMl n n))))
    (.mul (.sub (.const 1) (.reg (rAl n))) (.sub (.add (.reg (rE n)) (.reg (rMl n n))) (.const 1)))

theorem eE_eval {W Z e N : ℕ} {p : Gp n} {s : RMState (Rn n) n} (h : RepC n W Z e N p.1.st s)
    (hm : s.reg (rMl n n) = mvA p) : Ex.eval s.reg (eE n) = newE p := by
  have h1 := h.ral
  have h2 := h.re
  cases hA : p.1.st.α
  · rw [hA] at h1
    simp only [ite_eq_right Bool.false_ne_true] at h1
    simp [eE, Ex.eval, newE, hA, h1, h2, hm]
  · rw [hA] at h1
    simp only [ite_true] at h1
    simp [eE, Ex.eval, newE, hA, h1, h2, hm]

theorem mvA_le (p : Gp n) : mvA p ≤ 2 := by
  have := (p.2.1 (p.1.st.f.symm (Fin.last n))).isLt
  unfold mvA
  omega

theorem newE_le (p : Gp n) (h : p.1.st.e + 1 ≤ p.1.Z) : newE p ≤ p.1.Z := by
  have := mvA_le p
  unfold newE
  split_ifs <;> omega

theorem finStep (B : ℕ) :
    RT (S := n) B (fun W M (p : Gp n) s => SlI n B W M p n s ∧ Phi p)
      (fun W M p s => FIn n B W M p
        ({p.1.st with s := p.2.2, m := p.1.st.m + 1, e := newE p} : St n) s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  -- the move of the anchor
  have t1 : RT (S := n) B (fun W M (p : Gp n) s => SlI n B W M p n s ∧ Phi p)
      (fun W M p s => FIn n B W M p p.1.st s ∧ Phi p) := by
    refine RT.gather (rFl n) (rHd n n) (rMl n n) (fun i => rMv n i) (n + 1) ?_
      (plain_arr (by omega) (by omega)) (plain_fl n) (plain_arr (by omega) (by omega))
      (rg_ne (by omega) (by omega) (by omega))
      (fun i hi => plain_arr (h := i) (c := 0) (by omega) (by omega)) ?_ ?_ ?_ ?_
    · intro W M p s _ hp
      have := hp.1.1.zW
      have := hp.1.1.hz2
      omega
    · intro W M p s _ hp; exact hp.1.1.good.hc
    · intro W M p s _ hp; exact hp.1.1.good.hf
    · intro W M p s _ hp
      have := hp.1.1.rhd (Fin.last n)
      have h2 := (p.1.st.f.symm (Fin.last n)).isLt
      show s.reg (rHd n n) < n + 1
      rw [show s.reg (rHd n n) = _ from this]
      exact h2
    · intro W M p s _ hp
      have hidx : s.reg (rHd n n) = (p.1.st.f.symm (Fin.last n)).val :=
        hp.1.1.rhd (Fin.last n)
      have hmv := hp.1.2.1 (p.1.st.f.symm (Fin.last n))
      have hz := hp.1.1.good.hZ
      have hlt := (p.2.1 (p.1.st.f.symm (Fin.last n))).isLt
      have hmA := mvA_le p
      have hv : s.reg (rMv n (s.reg (rHd n n))) = mvA p := by rw [hidx]; exact hmv
      rw [hv]
      refine ⟨⟨hp.1.1.upd (i := 80 + 8 * n + 4) (free_arr (by omega) (by omega) (by omega)
        (by omega)) (by omega), fun j => by simpa [RMState.setReg, j.isLt] using hp.1.2.2.2.1 j, ?_, ?_⟩, hp.2⟩
      · simp only [RMState.setReg]
        rw [Function.update_of_ne (rg_ne (by omega) (by omega) (by omega))]
        exact hp.1.2.2.2.2
      · simp [RMState.setReg]
  -- the anchor offset
  have t2 : RT (S := n) B (fun W M (p : Gp n) s => FIn n B W M p p.1.st s ∧ Phi p)
      (fun W M p s => FIn n B W M p {p.1.st with e := newE p} s ∧ Phi p) := by
    refine RT.asgG (fun p : Gp n => p.1.Z) (rE n) (eE n) ?_ ?_ (plain_lt (by omega))
      (by simp [eE, Ex.po]) ?_ ?_ ?_
    · intro r hr
      have hr' : r = rAl n ∨ r = rE n ∨ r = rMl n n := by simp [eE, Ex.regs] at hr; tauto
      rcases hr' with rfl | rfl | rfl
      · exact plain_lt (by omega)
      · exact plain_lt (by omega)
      · exact plain_arr (by omega) (by omega)
    · simp [eE, Ex.dep]
    · intro r hr
      have hr' : r = rAl n ∨ r = rE n ∨ r = rMl n n := by simp [eE, Ex.regs] at hr; tauto
      rcases hr' with rfl | rfl | rfl
      · exact smallReg_rg (i := 3) (by omega) (by omega) (by omega) (by omega)
      · exact smallReg_rg (i := 2) (by omega) (by omega) (by omega) (by omega)
      · exact smallReg_rg (i := 80 + 8 * n + 4) (by omega) (by omega) (by omega) (by omega)
    · intro W M p s _ hp
      refine ⟨hp.1.1.good, ?_, by simp [eE, Ex.dpos]⟩
      have := hp.1.1.good.hZ
      simp [eE, Ex.cle]
      omega
    · intro W M p s _ hp
      have hev := eE_eval hp.1.1 hp.1.2.2.2
      refine ⟨hp.1.up3 (rE n) (Or.inr (Or.inr rfl)) _ ?_, hp.2⟩
      rw [hev]
      exact hp.1.1.setE _ (newE_le p hp.2.1)
  -- the step counter
  have t3 : RT (S := n) B (fun W M (p : Gp n) s => FIn n B W M p {p.1.st with e := newE p} s ∧ Phi p)
      (fun W M p s => FIn n B W M p {p.1.st with e := newE p, m := p.1.st.m + 1} s ∧ Phi p) := by
    refine RT.asgG (fun p : Gp n => p.1.Z) (rM n) (.add (.reg (rM n)) (.const 1)) ?_ ?_
      (plain_lt (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
    · intro r hr
      have hr' : r = rM n := by simpa [Ex.regs] using hr
      subst hr'
      exact plain_lt (by omega)
    · simp [Ex.dep]
    · intro r hr
      have hr' : r = rM n := by simpa [Ex.regs] using hr
      subst hr'
      exact smallReg_rg (i := 1) (by omega) (by omega) (by omega) (by omega)
    · intro W M p s _ hp
      refine ⟨hp.1.1.good, ?_, by simp [Ex.dpos]⟩
      have := hp.1.1.good.hZ
      simp [Ex.cle]
      omega
    · intro W M p s _ hp
      have hm : s.reg (rM n) = p.1.st.m := hp.1.1.rm
      have hev : Ex.eval s.reg (.add (.reg (rM n)) (.const 1)) = p.1.st.m + 1 := by
        simp [Ex.eval, hm]
      refine ⟨hp.1.up3 (rM n) (Or.inr (Or.inl rfl)) _ ?_, hp.2⟩
      rw [hev]
      exact hp.1.1.setM _ hp.2.2.1
  -- the state
  have t4 : RT (S := n) B
      (fun W M (p : Gp n) s => FIn n B W M p {p.1.st with e := newE p, m := p.1.st.m + 1} s ∧ Phi p)
      (fun W M p s => FIn n B W M p
        ({p.1.st with s := p.2.2, m := p.1.st.m + 1, e := newE p} : St n) s) := by
    refine RT.asgG (fun p : Gp n => p.1.Z) (rS n) (.reg (rDst n)) ?_ ?_
      (plain_lt (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
    · intro r hr
      have hr' : r = rDst n := by simpa [Ex.regs] using hr
      subst hr'
      exact plain_lt (by omega)
    · simp [Ex.dep]
    · intro r hr
      have hr' : r = rDst n := by simpa [Ex.regs] using hr
      subst hr'
      exact smallReg_rg (i := 9) (by omega) (by omega) (by omega) (by omega)
    · intro W M p s _ hp
      exact ⟨hp.1.1.good, by simp [Ex.cle], by simp [Ex.dpos]⟩
    · intro W M p s _ hp
      have hd : s.reg (rDst n) = p.2.2 := hp.1.2.2.1
      have hev : Ex.eval s.reg (.reg (rDst n)) = p.2.2 := hd
      refine hp.1.up3 (rS n) (Or.inl rfl) _ ?_
      rw [hev]
      exact hp.1.1.setS _ hp.2.2.2
  exact RT.seq (RT.seq (RT.seq t1 t2) t3) t4

/-! ### the whole ordinary step -/

theorem RT.guard' {R S : ℕ} {α : Type} {B : ℕ} {P Q : ℕ → ℕ → α → RMState R S → Prop}
    (φ : ℕ → ℕ → α → Prop) (h : RT B P Q) :
    RT B (fun W M a s => P W M a s ∧ φ W M a) (fun W M a s => Q W M a s ∧ φ W M a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun W M a s hs hp => ?_⟩
  obtain ⟨s', hq, he⟩ := hc W M a s hs hp.1
  exact ⟨s', ⟨hq, hp.2⟩, he⟩

theorem vw_eq_zero {N x : ℕ} (h : (vw N x).val = 0) : x = 0 := by
  unfold vw at h
  split_ifs at h with h1 h2
  · exact h1
  · simp at h
  · simp at h

theorem vw_eq_two {N x : ℕ} (h : (vw N x).val = 2) : x = N ∧ x ≠ 0 := by
  unfold vw at h
  split_ifs at h with h1 h2
  · simp at h
  · exact ⟨h2, h1⟩
  · simp at h

theorem bad_of_legal {N : ℕ} (st : St n) (mv : Fin (n + 1) → Fin 3)
    (h : Legal N mv (fun h => st.lp N (st.f h))) : bsum (bvF N st mv) (n + 1) = 0 := by
  refine (bsum_eq_zero _ _).2 (fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp hi
  have hh := h ⟨i, hi⟩
  have hb : bv (mv ⟨i, hi⟩).val (vw N (st.lp N (st.f ⟨i, hi⟩))).val = 0 := by
    refine (bv_eq_zero _ _ (by have := (mv ⟨i, hi⟩).isLt; omega)
      (by have := (vw N (st.lp N (st.f ⟨i, hi⟩))).isLt; omega)).2 ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      exact hh.1 (Fin.ext (by simpa using h1)) (vw_eq_zero h2)
    · rintro ⟨h1, h2⟩
      exact hh.2 (Fin.ext (by simpa using h1)) (vw_eq_two h2).1
  simpa [bvF, mvN, wf, hi'] using hb

/-- The state after the step. -/
def stp2 (p : Gp n) : St n :=
  ⟨p.2.2, p.1.st.m + 1, p.1.st.f, fun j => newx p.1.st p.2.1 j, p.1.st.α, newE p⟩

theorem step_none_of_act {N : ℕ} {e : ℕ} (st : St n)
    (h : codeAct (n + 1) e st.s (fun h => vw N (st.lp N (st.f h))) = none) :
    st.step N (codeTab (n + 1) e) = none := by
  simp [St.step, codeTab, h]

theorem step_none_of_illegal {N : ℕ} {e : ℕ} (st : St n) (mv : Fin (n + 1) → Fin 3) (d : ℕ)
    (h : codeAct (n + 1) e st.s (fun h => vw N (st.lp N (st.f h))) = some (d, mv))
    (hl : ¬ Legal N mv (fun h => st.lp N (st.f h))) :
    st.step N (codeTab (n + 1) e) = none := by
  simp [St.step, codeTab, h, hl]

theorem step_eq_stp2 {N : ℕ} {e : ℕ} (st : St n) (mv : Fin (n + 1) → Fin 3) (d : ℕ) (z : ℕ)
    (h : codeAct (n + 1) e st.s (fun h => vw N (st.lp N (st.f h))) = some (d, mv))
    (hl : Legal N mv (fun h => st.lp N (st.f h))) :
    st.step N (codeTab (n + 1) e) = some (stp2 ((⟨st, e, z⟩ : Gh n), (mv, d))) := by
  simp [St.step, codeTab, h, hl, stp2, newE, mvA, newx]

structure Pure (n B M : ℕ) (p : Gp n) : Prop where
  leg : Legal (B * M) p.2.1 (fun h => p.1.st.lp (B * M) (p.1.st.f h))
  phi : Phi p
  act : codeAct (n + 1) p.1.e p.1.st.s (fun h => vw (B * M) (p.1.st.lp (B * M) (p.1.st.f h))) =
    some (p.2.2, p.2.1)
  inv : Inv (B * M) (codeTab (n + 1) p.1.e) p.1.st
  hm : p.1.st.m ≤ codeQ p.1.e
  hN : 10 * (codeQ p.1.e + 1) ≤ B * M
  hq : 0 < codeQ p.1.e

theorem Stg.rep {B W M : ℕ} {p : Gp n} {s : RMState (Rn n) n} (h : Stg n B W M p s) :
    Rep n W p.1.Z p.1.e (B * M) p.1.st s := h.1.1.1

theorem pureOf {B W M : ℕ} {p : Gp n} {s : RMState (Rn n) n} (h : Stg n B W M p s)
    (hm : p.1.st.m ≤ codeQ p.1.e)
    (hl : Legal (B * M) p.2.1 (fun h => p.1.st.lp (B * M) (p.1.st.f h))) : Pure n B M p := by
  have hr := h.rep
  have hI := hr.hI
  have hq := hr.hq0
  have hz4 := hr.hz4
  have hN := hr.hN
  have hact := h.2.2.2.2
  have hdst : p.2.2 < codeQ p.1.e :=
    (codeTab_valid (n + 1) p.1.e hq).2 p.1.st.s hI.hs _ _ _ hact
  have he : p.1.st.e ≤ 2 * codeQ p.1.e + 2 + p.1.st.m := hI.he
  exact ⟨hl, ⟨by omega, by omega, by omega⟩, hact, hI, hm, hN, hq⟩

theorem finRep {B W M : ℕ} {p : Gp n} {s : RMState (Rn n) n} (hP : Pure n B M p)
    (h : FIn n B W M p ({p.1.st with s := p.2.2, m := p.1.st.m + 1, e := newE p} : St n) s) :
    Rep n W p.1.Z p.1.e (B * M) (stp2 p) s ∧
      p.1.st.step (B * M) (codeTab (n + 1) p.1.e) = some (stp2 p) := by
  have hstep : p.1.st.step (B * M) (codeTab (n + 1) p.1.e) = some (stp2 p) :=
    step_eq_stp2 (e := p.1.e) p.1.st p.2.1 p.2.2 p.1.Z hP.act hP.leg
  refine ⟨(RepC.congr (st2 := stp2 p) h.1 rfl rfl rfl rfl rfl).toRep (fun j => h.2.1 j)
    (Inv.step (codeTab_valid (n + 1) p.1.e hP.hq) hP.hN hP.inv hP.hm hstep), hstep⟩

/-- The outcome of an ordinary step. -/
def Qf (n B W M : ℕ) (a : Gh n) (s : RMState (Rn n) n) : Prop :=
  (s.reg (rDef n) = 0 ∧ Rep n W a.Z a.e (B * M) a.st s ∧
      a.st.step (B * M) (codeTab (n + 1) a.e) = none) ∨
  (s.reg (rDef n) = 1 ∧ ∃ st2, a.st.step (B * M) (codeTab (n + 1) a.e) = some st2 ∧
      Rep n W a.Z a.e (B * M) st2 s)

theorem free8 (n : ℕ) : Free n 8 := by
  have : Rn n = 80 + 8 * (n + 1) := rfl
  unfold Free
  omega

theorem stepCore (B : ℕ) :
    RT (S := n) B (fun W M (p : Gp n) s => Stg n B W M p s ∧ p.1.st.m ≤ codeQ p.1.e)
      (fun W M p s => Qf n B W M p.1 s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hbad := RT.guard (fun p : Gp n => p.1.st.m ≤ codeQ p.1.e) (badLoop (n := n) B)
  have okB : RT (S := n) B (fun W M (p : Gp n) s =>
      ((Stg n B W M p s ∧ s.reg (rBad n) = bsum (bvF (B * M) p.1.st p.2.1) (n + 1)) ∧
        p.1.st.m ≤ codeQ p.1.e) ∧ Ex.eval s.reg (.reg (rBad n)) = 0)
      (fun W M p s => Qf n B W M p.1 s) := by
    have sl := RT.seq (RT.guard' (fun W M (p : Gp n) => Pure n B M p) (slotLoop (n := n) B))
      (RT.mono (RT.guard' (fun W M (p : Gp n) => Pure n B M p) (finStep (n := n) B))
        (fun W M p s _ hp => ⟨⟨hp.1, hp.2.phi⟩, hp.2⟩) (fun _ _ _ _ _ hq => hq))
    have sl2 := RT.mono (P2 := fun W M (p : Gp n) s =>
      ((Stg n B W M p s ∧ s.reg (rBad n) = bsum (bvF (B * M) p.1.st p.2.1) (n + 1)) ∧
        p.1.st.m ≤ codeQ p.1.e) ∧ Ex.eval s.reg (.reg (rBad n)) = 0) sl (fun W M p s _ hp => ?_)
      (fun W M p s _ hq => (⟨(finRep hq.2 hq.1).1, hq.2⟩ :
        Rep n W p.1.Z p.1.e (B * M) (stp2 p) s ∧ Pure n B M p))
    · have sl3 := RT.setC (n := n) (S := n) (B := B) (α := Gp n)
        (P := fun W M (p : Gp n) s => Rep n W p.1.Z p.1.e (B * M) (stp2 p) s ∧ Pure n B M p)
        (Q := fun W M p s => Qf n B W M p.1 s) (Zf := fun p => p.1.Z) (rDef n) 1
        (plain_lt (by omega)) ?_ ?_
      · exact RT.seq sl2 sl3
      · intro W M p s _ hp
        have := hp.1.good.hZ
        exact ⟨hp.1.good, by omega⟩
      · intro W M p s _ hp
        refine Or.inr ⟨by simp [RMState.setReg], stp2 p, ?_, ?_⟩
        · exact step_eq_stp2 (e := p.1.e) p.1.st p.2.1 p.2.2 p.1.Z hp.2.act hp.2.leg
        · have := hp.1.good.hZ
          exact hp.1.upd (i := 8) (free8 n) (by omega)
    · have hrep := hp.1.1.1.rep
      have h0 : s.reg (rBad n) = 0 := hp.2
      have hb : bsum (bvF (B * M) p.1.st p.2.1) (n + 1) = 0 := by rw [← hp.1.1.2]; exact h0
      have hN := hrep.hN
      have hl := legal_of_bad (by omega) p.1.st p.2.1 hb
      refine ⟨⟨hrep.toC, hp.1.1.1.2.1, hl, fun j => by simp [hrep.sl j], hp.1.1.1.2.2.2.1⟩,
        pureOf hp.1.1.1 hp.1.2 hl⟩
  have badB : RT (S := n) B (fun W M (p : Gp n) s =>
      ((Stg n B W M p s ∧ s.reg (rBad n) = bsum (bvF (B * M) p.1.st p.2.1) (n + 1)) ∧
        p.1.st.m ≤ codeQ p.1.e) ∧ 0 < Ex.eval s.reg (.reg (rBad n)))
      (fun W M p s => Qf n B W M p.1 s) := by
    refine RT.setC (n := n) (S := n) (B := B) (α := Gp n) (Zf := fun p => p.1.Z) (rDef n) 0
      (plain_lt (by omega)) ?_ ?_
    · intro W M p s _ hp
      have := hp.1.1.1.rep.good.hZ
      exact ⟨hp.1.1.1.rep.good, by omega⟩
    · intro W M p s _ hp
      refine Or.inl ⟨by simp [RMState.setReg], ?_, ?_⟩
      · have := hp.1.1.1.rep.good.hZ
        exact hp.1.1.1.rep.upd (i := 8) (free8 n) (by omega)
      · refine step_none_of_illegal p.1.st p.2.1 p.2.2 hp.1.1.1.2.2.2.2 (fun hl => ?_)
        have h1 := bad_of_legal _ _ hl
        have h2 : 0 < s.reg (rBad n) := hp.2
        rw [hp.1.1.2] at h2
        omega
  refine RT.seq hbad ?_
  refine RT.ifE0 (registerEnv n) (rFl n) (.reg (rBad n)) (regsOk_reg _ (plain_ge (by omega) (by omega)))
    (by show Ex.dep (Ex.reg (rBad n)) ≤ 12; simp [Ex.dep]) (by show 1 ≤ 12; omega)
    (plain_fl n) ?_ ?_ ?_ okB badB
  · simp only [Ex.regs, List.mem_singleton]
    exact rg_ne (n := n) (i := 29) (j := 30) (by omega) (by omega) (by omega)
  · intro W M p s hs hp
    exact ⟨hp.1.1.rep.good.hc, hs.1 _⟩
  · intro W M p s hs hp
    exact hp.1.1.rep.good.hf

/-- One ordinary step of the simulated machine on registers and slots. -/
theorem ordStep (B : ℕ) :
    RT (S := n) B (fun W M (a : Gh n) s => Rep n W a.Z a.e (B * M) a.st s ∧ a.st.m ≤ codeQ a.e)
      (fun W M a s => Qf n B W M a s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have c1 := RT.guard (fun a : Gh n => a.st.m ≤ codeQ a.e)
    (RT.seq (RT.seq (RT.seq (views (n := n) B) (headViews (n := n) B)) (hornerV (n := n) B))
      (lookupStep (n := n) B))
  have h1 : RT (S := n) B (fun W M (a : Gh n) s =>
      (LK n B W M a s ∧ a.st.m ≤ codeQ a.e) ∧ Ex.eval s.reg (.reg (rDef n)) = 0)
      (fun W M a s => Qf n B W M a s) := by
    refine RT.mono (RT.skip (P := fun W M (a : Gh n) s => Qf n B W M a s))
      (fun W M a s _ hp => ?_) (fun _ _ _ _ _ hq => hq)
    obtain ⟨⟨hlk, hm⟩, h0⟩ := hp
    rcases hlk.2 with ⟨hnone, hd⟩ | ⟨s', mv, hact, hd, hdst, hmv⟩
    · exact Or.inl ⟨hd, hlk.1.1.1, step_none_of_act a.st hnone⟩
    · have h0' : s.reg (rDef n) = 0 := h0
      omega
  have h2 : RT (S := n) B (fun W M (a : Gh n) s =>
      (LK n B W M a s ∧ a.st.m ≤ codeQ a.e) ∧ 0 < Ex.eval s.reg (.reg (rDef n)))
      (fun W M a s => Qf n B W M a s) := by
    refine RT.mono (RT.exG (stepCore (n := n) B)) (fun W M a s _ hp => ?_)
      (fun W M a s _ hq => hq.elim fun b h => h)
    obtain ⟨⟨hlk, hm⟩, h0⟩ := hp
    rcases hlk.2 with ⟨hnone, hd⟩ | ⟨s', mv, hact, hd, hdst, hmv⟩
    · have h0' : 0 < s.reg (rDef n) := h0
      omega
    · exact ⟨(mv, s'), ⟨hlk.1, hmv, hd, hdst, hact⟩, hm⟩
  refine RT.seq c1 ?_
  refine RT.ifE0 (registerEnv n) (rFl n) (.reg (rDef n)) (regsOk_reg _ (plain_lt (by omega)))
    (by show Ex.dep (Ex.reg (rDef n)) ≤ 12; simp [Ex.dep]) (by show 1 ≤ 12; omega)
    (plain_fl n) ?_ ?_ ?_ h1 h2
  · simp only [Ex.regs, List.mem_singleton]
    exact rg_ne (n := n) (i := 29) (j := 8) (by omega) (by omega) (by omega)
  · intro W M p s hs hp
    exact ⟨hp.1.1.1.1.good.hc, hs.1 _⟩
  · intro W M p s hs hp
    exact hp.1.1.1.1.good.hf


end Agafonov.Holzer.Alg
