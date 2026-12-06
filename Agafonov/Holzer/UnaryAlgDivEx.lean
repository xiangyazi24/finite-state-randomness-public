module
public import Agafonov.Holzer.UnaryAlgKit
public import Agafonov.Holzer.UnaryAlgHensRT
public import Agafonov.Holzer.UnaryAlgDivPure
@[expose] public section

/-!
# Exact division of a slot with carry, on the register machine (Theorem 17, upper bound)

The slot `j` holds `X < B^w` and the register `rHi` a number `hi` with
`X + hi * B^w = B^sh * dd * q`, `q < B^w`.  The program rotates the slot `sh` times (drops the
zero low digit, appends a digit of `hi` at the top) and then runs the Hensel pass with divisor
`dd`; the slot ends up holding `q`.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Finset

local notation "upd" => Function.update

variable {n : ℕ}

/-- The number of rotations of the division. -/
abbrev rSh (n : ℕ) : Fin (Rn n) := rg n 53
/-- The high part register of the division. -/
abbrev rHi (n : ℕ) : Fin (Rn n) := rg n 54
/-- The digit register of the division. -/
abbrev rUd (n : ℕ) : Fin (Rn n) := rg n 55
/-- The discarded digit register of the division. -/
abbrev rSk (n : ℕ) : Fin (Rn n) := rg n 56

/-- Indices of registers touched by the division. -/
def DvT (i : ℕ) : Prop := i = 24 ∨ (40 ≤ i ∧ i < 52) ∨ (54 ≤ i ∧ i ≤ 56)

/-- The ghost data of the division. -/
structure DvA (n : ℕ) where
  s0 : RMState (Rn n) n
  Z : ℕ
  w : ℕ
  sh : ℕ
  hi : ℕ
  dd : ℕ
  iv : ℕ
  q : ℕ

/-- The hypotheses on the ghost data. -/
structure DvH (n B M : ℕ) (j : Fin n) (a : DvA n) : Prop where
  hB : 2 ≤ B
  hBZ : B ≤ a.Z
  hM : M = B ^ (a.w - 1)
  hw : 0 < a.w
  hsh : a.sh ≤ a.w
  hhiZ : a.hi ≤ a.Z
  hddZ : a.dd ≤ a.Z
  hivZ : a.iv ≤ a.Z
  hwd : a.s0.reg (rWd n) = a.w
  hdv : a.s0.reg (rDv n) = a.dd
  hyi : a.s0.reg (rYi n) = a.iv
  hrhi : a.s0.reg (rHi n) = a.hi
  hrsh : a.s0.reg (rSh n) = a.sh
  hdpos : 0 < a.dd
  hX : a.s0.slot j < B ^ a.w
  hinv : a.dd * a.iv % B = 1
  hcop : Nat.Coprime a.dd B
  hdq : a.s0.slot j + a.hi * B ^ a.w = B ^ a.sh * a.dd * a.q
  hq : a.q < B ^ a.w

theorem reg_setReg_ne {s : RMState (Rn n) n} {i k : ℕ} (hi : i < 80 + 8 * (n + 1))
    (hk : k < 80 + 8 * (n + 1)) (h : i ≠ k) (v : ℕ) :
    (s.setReg (rg n i) v).reg (rg n k) = s.reg (rg n k) := by
  simp only [RMState.setReg]
  rw [Function.update_of_ne (rg_ne hk hi (Ne.symm h))]

theorem reg_setReg_self (s : RMState (Rn n) n) (r : Fin (Rn n)) (v : ℕ) :
    (s.setReg r v).reg r = v := by
  simp [RMState.setReg]

theorem reg_setSlot (s : RMState (Rn n) n) (j : Fin n) (v : ℕ) :
    (s.setSlot j v).reg = s.reg := rfl

theorem slot_setReg (s : RMState (Rn n) n) (r : Fin (Rn n)) (v : ℕ) :
    (s.setReg r v).slot = s.slot := rfl

theorem slot_setSlot (s : RMState (Rn n) n) (j : Fin n) (v : ℕ) :
    (s.setSlot j v).slot j = v := by
  simp [RMState.setSlot]

theorem Good.zle {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (h : Good n W Z ρ) : Z ≤ W := by
  have h1 := h.hZ
  have h2 := h.hW
  have : Z ≤ Z ^ 6 := Nat.le_self_pow (by norm_num) Z
  omega

theorem DvH.bm {B M : ℕ} {j : Fin n} {a : DvA n} (h : DvH n B M j a) : B * M = B ^ a.w := by
  have hw := h.hw
  have e : a.w = (a.w - 1) + 1 := by omega
  calc B * M = B * B ^ (a.w - 1) := by rw [h.hM]
    _ = B ^ ((a.w - 1) + 1) := (pow_succ' _ _).symm
    _ = B ^ a.w := by rw [← e]

/-- The invariant after `i` rotations. -/
def DvI (B : ℕ) (j : Fin n) (i W M : ℕ) (a : DvA n) (s : RMState (Rn n) n) : Prop :=
  DvH n B M j a ∧ FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧
    s.reg (rHi n) = a.hi / B ^ i ∧ s.slot j = dvSl B (a.s0.slot j) a.hi a.w i

theorem DvI.setPos {B : ℕ} {j : Fin n} {i W M : ℕ} {a : DvA n} {s : RMState (Rn n) n}
    (h : DvI B j i W M a s) (v : ℕ) : DvI B j i W M a (s.setReg (rPos n) v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2.setPos (Or.inl rfl) v, ?_, h4⟩
  rw [reg_setReg_ne (by omega) (by omega) (by omega)]
  exact h3

/-- The common context of the stages of one rotation. -/
def DvC (B : ℕ) (j : Fin n) (W M : ℕ) (a : DvA n) (i h : ℕ) (s : RMState (Rn n) n) : Prop :=
  DvH n B M j a ∧ FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧
    s.reg (rPos n) = a.sh - i ∧ i < a.sh ∧ s.reg (rHi n) = h

def dvU (B : ℕ) (a : DvA n) (i : ℕ) : ℕ := a.hi / B ^ i % B

def DvK1 (B : ℕ) (j : Fin n) (W M : ℕ) (a : DvA n) (i : ℕ) (s : RMState (Rn n) n) : Prop :=
  DvC B j W M a i (a.hi / B ^ i) s ∧ s.slot j = dvSl B (a.s0.slot j) a.hi a.w i / B

def DvK2 (B : ℕ) (j : Fin n) (W M : ℕ) (a : DvA n) (i : ℕ) (s : RMState (Rn n) n) : Prop :=
  DvK1 B j W M a i s ∧ s.reg (rUd n) = dvU B a i

def DvK3 (B : ℕ) (j : Fin n) (W M : ℕ) (a : DvA n) (i : ℕ) (s : RMState (Rn n) n) : Prop :=
  DvC B j W M a i (a.hi / B ^ (i + 1)) s ∧ s.slot j = dvSl B (a.s0.slot j) a.hi a.w i / B ∧
    s.reg (rUd n) = dvU B a i

def DvLJ (B : ℕ) (j : Fin n) (W M : ℕ) (a : DvA n) (i : ℕ) (s : RMState (Rn n) n) : Prop :=
  DvC B j W M a i (a.hi / B ^ (i + 1)) s ∧ s.reg (rUd n) ≤ dvU B a i ∧
    s.slot j = dvSl B (a.s0.slot j) a.hi a.w i / B + (dvU B a i - s.reg (rUd n)) * M

def DvQm (B : ℕ) (j : Fin n) (W M : ℕ) (a : DvA n) (i : ℕ) (s : RMState (Rn n) n) : Prop :=
  DvC B j W M a i (a.hi / B ^ (i + 1)) s ∧ 0 < s.reg (rUd n) ∧ s.reg (rUd n) ≤ dvU B a i ∧
    s.slot j = dvSl B (a.s0.slot j) a.hi a.w i / B + (dvU B a i - s.reg (rUd n) + 1) * M

theorem dvU_lt {B : ℕ} (hB : 2 ≤ B) (a : DvA n) (i : ℕ) : dvU B a i < B :=
  Nat.mod_lt _ (by omega)

/-- The pop step. -/
theorem dv_pop (B : ℕ) (j : Fin n) :
    RT (α := DvA n × ℕ) B (fun W M p s => DvI B j p.2 W M p.1 s ∧
      s.reg (rPos n) = p.1.sh - p.2 ∧ p.2 < p.1.sh)
      (fun W M p s => DvK1 B j W M p.1 p.2 s) := by
  refine RT.popLowDigit j (rSk n) ?_ ?_
  · intro W M p s _ hp
    obtain ⟨⟨hH, hf, _, _⟩, _⟩ := hp
    have h1 := Nat.mod_lt (s.slot j) (by have := hH.hB; omega : 0 < B)
    have h2 := hf.good.zle
    have h3 := hH.hBZ
    omega
  · intro W M p s _ hp
    obtain ⟨⟨hH, hf, h3, h4⟩, h5, h6⟩ := hp
    have hv : s.slot j % B ≤ p.1.Z := by
      have h1 := Nat.mod_lt (s.slot j) (by have := hH.hB; omega : 0 < B)
      have h3 := hH.hBZ
      omega
    refine ⟨⟨hH, ?_, ?_, h6, ?_⟩, ?_⟩
    · exact (hf.setSlot rfl _).setReg (i := 56) (rn_lt n (by norm_num)) (by omega) (by omega)
        (Or.inr (Or.inr ⟨by omega, by omega⟩)) hv
    · rw [reg_setReg_ne (by omega) (by omega) (by omega), reg_setSlot]; exact h5
    · rw [reg_setReg_ne (by omega) (by omega) (by omega), reg_setSlot]; exact h3
    · show (s.setSlot j (s.slot j / B)).slot j = _
      rw [slot_setSlot, h4]

/-- An index outside the position register and the pass scratch stays clear of both. -/
theorem dv_nplr {i : ℕ} (hi : i < 80 + 8 * (n + 1)) (h : i ≠ 24) (h2 : i < 40 ∨ 52 ≤ i) :
    rg n i ≠ rPos n ∧ ∀ k : Fin 12, rg n i ≠ Lr n k :=
  hnp_idx hi h (by omega)

/-- The digit assignment. -/
theorem dv_ud (B : ℕ) (j : Fin n) :
    RT (α := DvA n × ℕ) B (fun W M p s => DvK1 B j W M p.1 p.2 s)
      (fun W M p s => DvK2 B j W M p.1 p.2 s) := by
  refine RT.asgG (fun p => p.1.Z) (rUd n) (.mod (.reg (rHi n)) (.const B)) ?_ (by simp [Ex.dep])
    (plain_ge (by omega) (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
  · intro r hr
    simp [Ex.regs] at hr
    subst hr
    exact plain_ge (by omega) (by omega)
  · intro r hr
    simp [Ex.regs] at hr
    subst hr
    exact smallReg_rg (i := 54) (by omega) (by omega) (by omega) (by omega)
  · intro W M p s _ hp
    obtain ⟨⟨hH, hf, _⟩, _⟩ := hp
    refine ⟨hf.good, ?_, ?_⟩
    · simp [Ex.cle]; exact hH.hBZ
    · simp [Ex.dpos, Ex.eval]; have := hH.hB; omega
  · intro W M p s _ hp
    obtain ⟨⟨hH, hf, h3, h4, h5⟩, h6⟩ := hp
    have hv : Ex.eval s.reg (.mod (.reg (rHi n)) (.const B)) = dvU B p.1 p.2 := by
      simp only [Ex.eval, dvU, h5]
    have hlt := dvU_lt hH.hB p.1 p.2
    refine ⟨⟨⟨hH, ?_, ?_, h4, ?_⟩, ?_⟩, ?_⟩
    · exact hf.setReg (i := 55) (rn_lt n (by norm_num)) (by omega) (by omega)
        (Or.inr (Or.inr ⟨by omega, by omega⟩)) (by rw [hv]; have := hH.hBZ; omega)
    · rw [reg_setReg_ne (by omega) (by omega) (by omega)]; exact h3
    · rw [reg_setReg_ne (by omega) (by omega) (by omega)]; exact h5
    · exact h6
    · rw [reg_setReg_self, hv]

/-- The shift of the high part. -/
theorem dv_hi (B : ℕ) (j : Fin n) :
    RT (α := DvA n × ℕ) B (fun W M p s => DvK2 B j W M p.1 p.2 s)
      (fun W M p s => DvK3 B j W M p.1 p.2 s) := by
  refine RT.asgG (fun p => p.1.Z) (rHi n) (.div (.reg (rHi n)) (.const B)) ?_ (by simp [Ex.dep])
    (plain_ge (by omega) (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
  · intro r hr
    simp [Ex.regs] at hr
    subst hr
    exact plain_ge (by omega) (by omega)
  · intro r hr
    simp [Ex.regs] at hr
    subst hr
    exact smallReg_rg (i := 54) (by omega) (by omega) (by omega) (by omega)
  · intro W M p s _ hp
    obtain ⟨⟨⟨hH, hf, _⟩, _⟩, _⟩ := hp
    refine ⟨hf.good, ?_, ?_⟩
    · simp [Ex.cle]; exact hH.hBZ
    · simp [Ex.dpos, Ex.eval]; have := hH.hB; omega
  · intro W M p s _ hp
    obtain ⟨⟨⟨hH, hf, h3, h4, h5⟩, h6⟩, h7⟩ := hp
    have hv : Ex.eval s.reg (.div (.reg (rHi n)) (.const B)) = p.1.hi / B ^ (p.2 + 1) := by
      simp only [Ex.eval, h5, Nat.div_div_eq_div_mul, pow_succ]
    have hle : p.1.hi / B ^ (p.2 + 1) ≤ p.1.Z :=
      le_trans (Nat.div_le_self _ _) hH.hhiZ
    refine ⟨⟨hH, ?_, ?_, h4, ?_⟩, h6, ?_⟩
    · exact hf.setReg (i := 54) (rn_lt n (by norm_num)) (by omega) (by omega)
        (Or.inr (Or.inr ⟨by omega, by omega⟩)) (by rw [hv]; exact hle)
    · rw [reg_setReg_ne (by omega) (by omega) (by omega)]; exact h3
    · rw [reg_setReg_self, hv]
    · rw [reg_setReg_ne (by omega) (by omega) (by omega)]; exact h7

theorem dv_slot_eq {B M : ℕ} {j : Fin n} {a : DvA n} (h : DvH n B M j a) {i : ℕ}
    (hi : i < a.sh) :
    dvSl B (a.s0.slot j) a.hi a.w i / B + dvU B a i * M =
      dvSl B (a.s0.slot j) a.hi a.w (i + 1) := by
  have := dv_slot_step (hi := a.hi) h.hB hi h.hsh (dv_dvd h.hsh h.hdq)
  simpa [dvU, h.hM] using this

/-- Push one digit. -/
theorem dv_push (B : ℕ) (j : Fin n) :
    RT (α := (DvA n × ℕ) × ℕ) B
      (fun W M p s => DvLJ B j W M p.1.1 p.1.2 s ∧ 0 < s.reg (rUd n) ∧ s.reg (rUd n) = p.2)
      (fun W M p s => DvQm B j W M p.1.1 p.1.2 s ∧ s.reg (rUd n) = p.2) := by
  refine RT.pushTopOne j ?_ ?_
  · intro W M p s _ hp
    obtain ⟨⟨hC, hu, hsl⟩, hpos, _⟩ := hp
    obtain ⟨hH, hf, h3, h4, h5⟩ := hC
    have e := dv_slot_eq hH h4
    have hlt := dv_sl_lt (hi := p.1.1.hi) (i := p.1.2 + 1) hH.hB (by have := hH.hsh; omega) hH.hX
    have hbm := hH.bm
    have e2 : (dvU B p.1.1 p.1.2 - s.reg (rUd n) + 1) * M ≤ dvU B p.1.1 p.1.2 * M :=
      Nat.mul_le_mul_right _ (by omega)
    have e3 : (dvU B p.1.1 p.1.2 - s.reg (rUd n) + 1) * M =
        (dvU B p.1.1 p.1.2 - s.reg (rUd n)) * M + M := by ring
    rw [hsl]
    omega
  · intro W M p s _ hp
    obtain ⟨⟨hC, hu, hsl⟩, hpos, hm⟩ := hp
    obtain ⟨hH, hf, h3, h4, h5⟩ := hC
    have e3 : (dvU B p.1.1 p.1.2 - s.reg (rUd n) + 1) * M =
        (dvU B p.1.1 p.1.2 - s.reg (rUd n)) * M + M := by ring
    refine ⟨⟨⟨hH, hf.setSlot rfl _, h3, h4, h5⟩, hpos, hu, ?_⟩, hm⟩
    show (s.setSlot j (s.slot j + M)).slot j + 0 = _
    rw [slot_setSlot, hsl]
    show _ = dvSl B (p.1.1.s0.slot j) p.1.1.hi p.1.1.w p.1.2 / B +
      (dvU B p.1.1 p.1.2 - s.reg (rUd n) + 1) * M
    omega

/-- Count a digit down. -/
theorem dv_dec (B : ℕ) (j : Fin n) :
    RT (α := (DvA n × ℕ) × ℕ) B
      (fun W M p s => DvQm B j W M p.1.1 p.1.2 s ∧ s.reg (rUd n) = p.2)
      (fun W M p s => DvLJ B j W M p.1.1 p.1.2 s ∧ s.reg (rUd n) < p.2) := by
  refine RT.decrementRegister (rUd n) ?_
  intro W M p s _ hp
  obtain ⟨⟨hC, hpos, hu, hsl⟩, hm⟩ := hp
  obtain ⟨hH, hf, h3, h4, h5⟩ := hC
  have hlt := dvU_lt hH.hB p.1.1 p.1.2
  have e4 : dvU B p.1.1 p.1.2 - (s.reg (rUd n) - 1) = dvU B p.1.1 p.1.2 - s.reg (rUd n) + 1 := by
    omega
  refine ⟨⟨⟨hH, ?_, ?_, h4, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hf.setReg (i := 55) (rn_lt n (by norm_num)) (by omega) (by omega)
      (Or.inr (Or.inr ⟨by omega, by omega⟩)) (by have := hH.hBZ; omega)
  · rw [reg_setReg_ne (by omega) (by omega) (by omega)]; exact h3
  · rw [reg_setReg_ne (by omega) (by omega) (by omega)]; exact h5
  · rw [reg_setReg_self]; omega
  · rw [reg_setReg_self, slot_setReg, hsl, e4]
  · rw [reg_setReg_self]; omega

/-- The digit loop. -/
theorem dv_loop (B : ℕ) (j : Fin n) :
    RT (α := DvA n × ℕ) B (fun W M p s => DvK3 B j W M p.1 p.2 s)
      (fun W M p s => DvLJ B j W M p.1 p.2 s ∧ s.reg (rUd n) = 0) := by
  refine RT.mono (RT.whileNZ (rUd n) (fun W M p s => DvLJ B j W M p.1 p.2 s)
    (fun _ _ _ s => s.reg (rUd n)) ?_) ?_ (fun _ _ _ _ _ hq => hq)
  · refine RT.mono (RT.seq (dv_push B j) (dv_dec B j)) ?_ (fun _ _ _ _ _ hq => hq)
    intro W M p s _ hp
    exact ⟨hp.1, hp.2.1, hp.2.2⟩
  · intro W M p s _ hp
    obtain ⟨hC, hs, hu⟩ := hp
    refine ⟨hC, by rw [hu], ?_⟩
    rw [hu, Nat.sub_self, zero_mul, Nat.add_zero]
    exact hs

/-- One rotation. -/
theorem dv_body (B : ℕ) (j : Fin n) :
    RT (α := DvA n × ℕ) B
      (fun W M p s => DvI B j p.2 W M p.1 s ∧ s.reg (rPos n) = p.1.sh - p.2 ∧ p.2 < p.1.sh)
      (fun W M p s => DvI B j (p.2 + 1) W M p.1 s ∧ s.reg (rPos n) = p.1.sh - p.2) := by
  refine RT.mono (RT.seq (dv_pop B j) (RT.seq (dv_ud B j) (RT.seq (dv_hi B j) (dv_loop B j))))
    (fun _ _ _ _ _ hp => hp) ?_
  intro W M p s _ hq
  obtain ⟨⟨hC, hu, hsl⟩, hz⟩ := hq
  obtain ⟨hH, hf, h3, h4, h5⟩ := hC
  refine ⟨⟨hH, hf, h5, ?_⟩, h3⟩
  rw [hsl, hz, Nat.sub_zero]
  exact dv_slot_eq hH h4

/-- The Hensel pass after all rotations. -/
theorem dv_hens (B : ℕ) (j : Fin n) :
    RT (α := DvA n) B (fun W M a s => DvI B j a.sh W M a s ∧ s.reg (rPos n) = 0)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧ s.slot j = a.q) := by
  refine ⟨hensCmd n B true j, fun W M a s hs hp => ?_⟩
  obtain ⟨⟨hH, hf, h3, h4⟩, _⟩ := hp
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hwd : s.reg (rWd n) = a.w :=
    (hf.reg 6 (rn_lt n (by norm_num)) (by unfold DvT; omega)).trans hH.hwd
  have hdvS : s.reg (rDv n) = a.dd :=
    (hf.reg 39 (rn_lt n (by norm_num)) (by unfold DvT; omega)).trans hH.hdv
  have hyiS : s.reg (rYi n) = a.iv :=
    (hf.reg 52 (by omega) (by unfold DvT; omega)).trans hH.hyi
  have hZ := hf.good.zle
  have hZ4 := hf.good.hZ
  have hW6 := hf.good.hW
  have hx : s.slot j < B ^ a.w := by
    rw [h4]; exact dv_sl_lt hH.hB hH.hsh hH.hX
  have hcap : B * s.reg (rDv n) + B * s.reg (rYi n) + s.reg (rDv n) * B + 2 * B +
      s.reg (rDv n) + s.reg (rYi n) ≤ W := by
    rw [hdvS, hyiS]
    have hBZ := hH.hBZ
    have hddZ := hH.hddZ
    have hivZ := hH.hivZ
    have a1 : B * a.dd ≤ a.Z * a.Z := Nat.mul_le_mul hBZ hddZ
    have a2 : B * a.iv ≤ a.Z * a.Z := Nat.mul_le_mul hBZ hivZ
    have a3 : a.dd * B ≤ a.Z * a.Z := Nat.mul_le_mul hddZ hBZ
    have a5 : 4 * a.Z ≤ a.Z * a.Z := by nlinarith
    have a6 : 4 * (a.Z * a.Z) ≤ a.Z * a.Z * a.Z := by nlinarith
    have a7 : a.Z ^ 3 ≤ a.Z ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a8 : a.Z * a.Z * a.Z = a.Z ^ 3 := by ring
    omega
  obtain ⟨s', hex, _, _, hsl, hoth, hcl', hfr⟩ := hens_exec B W M true j s hf.good.hc hs.1 hH.hB
    hH.hw hwd hH.hM hx (by rw [hdvS]; exact hH.hdpos) hcap
  obtain ⟨Y, hxY, hdvdY, hYq⟩ := dv_final hH.hB hH.hsh hH.hX hH.hdpos hH.hdq
  have hu := hens_unique (B := B) (D := a.dd) (inv := a.iv) (w := a.w) (x := s.slot j) (Y := Y)
    hH.hB hH.hdpos hH.hinv hH.hcop (by rw [h4]; exact hxY) hdvdY (by rw [hYq]; exact hH.hq)
  refine ⟨s', ⟨⟨hf.good.of_frame hcl' hfr, fun i hi hn => ?_, fun j' hj' => ?_⟩, ?_⟩, hex⟩
  · have hk : ∀ k : Fin 12, rg n i ≠ Lr n k := fun k => by
      rw [Lr_def]
      have := k.isLt
      unfold DvT at hn
      exact rg_ne (by omega) (by omega) (by omega)
    rw [hfr _ hk]
    exact hf.reg i hi hn
  · rw [hoth j' hj']
    exact hf.slot j' hj'
  · rw [ite_eq_left rfl, hdvS, hyiS] at hsl
    rw [hsl, hu, hYq]

/-- Exact division of the slot `j` by `B ^ sh * dd` with carry `hi`. -/
theorem dv_exec (B : ℕ) (j : Fin n) :
    RT (α := DvA n) B (fun W M a s => DvH n B M j a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧ s.slot j = a.q) := by
  have hA : RT (α := DvA n) B
      (fun W M a s => DvH n B M j a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W M a s => DvI B j 0 W M a s ∧ s.reg (rPos n) = a.sh) := by
    refine RT.asgG (fun a => a.Z) (rPos n) (.reg (rSh n)) ?_ (by simp [Ex.dep])
      (plain_ge (by omega) (by omega)) (by simp [Ex.po]) ?_ ?_ ?_
    · intro r hr
      simp [Ex.regs] at hr
      subst hr
      exact plain_ge (by omega) (by omega)
    · intro r hr
      simp [Ex.regs] at hr
      subst hr
      exact smallReg_rg (i := 53) (by omega) (by omega) (by omega) (by omega)
    · intro W M a s _ hp
      obtain ⟨hH, rfl, hg⟩ := hp
      exact ⟨hg, by simp [Ex.cle], by simp [Ex.dpos]⟩
    · intro W M a s _ hp
      obtain ⟨hH, rfl, hg⟩ := hp
      have hv : Ex.eval a.s0.reg (.reg (rSh n)) = a.sh := hH.hrsh
      refine ⟨⟨hH, (FrameT.refl (T := DvT) (J := fun j' => j' = j) hg).setPos (Or.inl rfl) _,
        ?_, ?_⟩, ?_⟩
      · rw [reg_setReg_ne (by omega) (by omega) (by omega)]
        simpa using hH.hrhi
      · show a.s0.slot j = _
        rw [dv_sl_zero]
      · rw [reg_setReg_self, hv]
  have hB' : RT (α := DvA n) B (fun W M a s => DvI B j 0 W M a s ∧ s.reg (rPos n) = a.sh)
      (fun W M a s => DvI B j a.sh W M a s ∧ s.reg (rPos n) = 0) :=
    RT.iterN (rPos n) (fun a => a.sh) (fun i W M a s => DvI B j i W M a s)
      (fun _ _ _ _ _ v h _ => h.setPos v) (dv_body B j)
  exact RT.seq hA (RT.seq hB' (dv_hens B j))

end Agafonov.Holzer.Alg
