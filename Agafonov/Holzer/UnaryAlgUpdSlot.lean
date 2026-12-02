import Agafonov.Holzer.UnaryAlgChain
import Agafonov.Holzer.UnaryAlgDivEx
import Agafonov.Holzer.UnaryAlgAffRT

/-!
# Updating a slot by an exact affine quotient (Theorem 17, upper bound)

A slot `j` is replaced by `Y / (B^sh * dd)` where `Y = (a1 - a1') x1 + (a2 - a2') x2 + c0 - c0'
+ ν B^w` is an affine form in one or two slots plus a shift `ν` of the modulus `N = B^w`.  The
affine pass leaves the low part of `Y` in the slot and the carry in the registers `Lr 5`,
`Lr 11`; the carry together with `ν` (held in `rNP`, `rNM`) is the high part `rHi` of the
division `dv_exec`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The positive part of the modulus shift. -/
abbrev rNP (n : ℕ) : Fin (Rn n) := rg n 57
/-- The negative part of the modulus shift. -/
abbrev rNM (n : ℕ) : Fin (Rn n) := rg n 58

/-- The ghost data of a slot update. -/
structure UsA (n : ℕ) where
  s0 : RMState (Rn n) n
  Z : ℕ
  w : ℕ
  sh : ℕ
  dd : ℕ
  iv : ℕ
  q : ℕ
  nP : ℕ
  nM : ℕ
  X : ℕ
  C : ℕ
  K : ℕ

/-- The high part of the division. -/
def UsA.hi (a : UsA n) : ℕ := (a.C + a.nP) - (a.K + a.nM)

/-- The hypotheses common to both halves. -/
structure UsK (n B M : ℕ) (a : UsA n) : Prop where
  hB : 2 ≤ B
  hBZ : B ≤ a.Z
  hM : M = B ^ (a.w - 1)
  hw : 0 < a.w
  hsh : a.sh ≤ a.w
  hddZ : a.dd ≤ a.Z
  hivZ : a.iv ≤ a.Z
  hdpos : 0 < a.dd
  hinv : a.dd * a.iv % B = 1
  hcop : Nat.Coprime a.dd B
  hwd : a.s0.reg (rWd n) = a.w
  hdv : a.s0.reg (rDv n) = a.dd
  hyi : a.s0.reg (rYi n) = a.iv
  hrsh : a.s0.reg (rSh n) = a.sh
  hnP : a.s0.reg (rNP n) = a.nP
  hnM : a.s0.reg (rNM n) = a.nM
  hq : a.q < B ^ a.w
  hsd : B ^ a.sh * a.dd ≤ a.Z

/-- The hypotheses after the affine pass. -/
structure UsT (n B M : ℕ) (j : Fin n) (a : UsA n) : Prop where
  k : UsK n B M a
  hX : a.s0.slot j = a.X
  hXlt : a.X < B ^ a.w
  hC5 : a.s0.reg (Lr n 5) = a.C
  hK11 : a.s0.reg (Lr n 11) = a.K
  hCK : a.C ≤ 2 * a.K
  hKZ : a.K ≤ 6 * a.Z
  hY : (a.X : ℤ) + ((a.C : ℤ) - a.K + a.nP - a.nM) * (B : ℤ) ^ a.w =
    ((B ^ a.sh * a.dd * a.q : ℕ) : ℤ)

theorem us_hi_facts {B M : ℕ} {j : Fin n} {a : UsA n} (h : UsT n B M j a) :
    a.K + a.nM ≤ a.C + a.nP ∧ a.X + a.hi * B ^ a.w = B ^ a.sh * a.dd * a.q ∧
      a.hi < B ^ a.sh * a.dd := by
  have hB := h.k.hB
  have hP : 0 < B ^ a.w := pow_pos (by omega) _
  have hD : 0 < B ^ a.sh * a.dd := Nat.mul_pos (pow_pos (by omega) _) h.k.hdpos
  have hY := h.hY
  have hPz : (0 : ℤ) < (B : ℤ) ^ a.w := by exact_mod_cast hP
  have hYn : (0 : ℤ) ≤ ((B ^ a.sh * a.dd * a.q : ℕ) : ℤ) := Nat.cast_nonneg _
  have hX : (a.X : ℤ) < (B : ℤ) ^ a.w := by exact_mod_cast h.hXlt
  have hX0 : (0 : ℤ) ≤ a.X := Nat.cast_nonneg _
  have hnn : (0 : ℤ) ≤ (a.C : ℤ) - a.K + a.nP - a.nM := by
    by_contra hc
    have h1 : (a.C : ℤ) - a.K + a.nP - a.nM ≤ -1 := by omega
    nlinarith
  have h1 : a.K + a.nM ≤ a.C + a.nP := by omega
  have hhi : (a.hi : ℤ) = (a.C : ℤ) - a.K + a.nP - a.nM := by
    unfold UsA.hi
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h2 : a.X + a.hi * B ^ a.w = B ^ a.sh * a.dd * a.q := by
    have e : ((a.X + a.hi * B ^ a.w : ℕ) : ℤ) =
        (a.X : ℤ) + ((a.C : ℤ) - a.K + a.nP - a.nM) * (B : ℤ) ^ a.w := by
      push_cast
      rw [hhi]
    exact_mod_cast e.trans hY
  refine ⟨h1, h2, ?_⟩
  by_contra hge
  have hge := not_lt.mp hge
  have h3 : B ^ a.sh * a.dd * a.q < B ^ a.sh * a.dd * B ^ a.w :=
    Nat.mul_lt_mul_of_pos_left h.k.hq hD
  have h4 := Nat.mul_le_mul_right (B ^ a.w) hge
  nlinarith

theorem us_13 {W Z : ℕ} (h4 : 4 ≤ Z) (hW : Z ^ 6 ≤ W) : 13 * Z ≤ W := by
  have h3 : Z ^ 3 ≤ Z ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : Z ^ 3 = Z * Z * Z := by ring
  nlinarith

/-- The high part register is assigned from the carry and the shift. -/
theorem us_hi (B : ℕ) (j : Fin n) :
    RT (α := UsA n) B (fun W M a s => UsT n B M j a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧
        s.reg (rHi n) = a.hi ∧ s.slot = a.s0.slot) := by
  refine RT.assign (envR n) (rHi n)
    (.sub (.add (.reg (Lr n 5)) (.reg (rNP n))) (.add (.reg (Lr n 11)) (.reg (rNM n))))
    ?_ (by simp [Ex.dep]; show 5 ≤ 12; omega) (plain_ge (i := 54) (by omega) (by omega)).1 ?_ ?_
  · intro r hr
    simp only [Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | (rfl | rfl)
    · exact plain_Lr n 5
    · exact plain_ge (i := 57) (by omega) (by omega)
    · exact plain_Lr n 11
    · exact plain_ge (i := 58) (by omega) (by omega)
  · intro W M a s hs hp
    obtain ⟨hT, rfl, hg⟩ := hp
    have h13 := us_13 hg.hZ hg.hW
    have hnP : a.nP ≤ a.Z := by
      rw [← hT.k.hnP]
      exact hg.hb (rNP n) (smallReg_rg (i := 57) (by omega) (by omega) (by omega) (by omega))
    have hnM : a.nM ≤ a.Z := by
      rw [← hT.k.hnM]
      exact hg.hb (rNM n) (smallReg_rg (i := 58) (by omega) (by omega) (by omega) (by omega))
    have hC := hT.hC5
    have hK := hT.hK11
    have e1 := hT.k.hnP
    have e2 := hT.k.hnM
    have hcc := hT.hCK
    have hkz := hT.hKZ
    refine ⟨hg.hc, ⟨⟨hs.1 _, hs.1 _, ?_⟩, ⟨hs.1 _, hs.1 _, ?_⟩⟩⟩
    · simp only [Ex.eval]; omega
    · simp only [Ex.eval]; omega
  · intro W M a s hs hp
    obtain ⟨hT, rfl, hg⟩ := hp
    obtain ⟨h1, h2, h3⟩ := us_hi_facts hT
    have hv : Ex.eval a.s0.reg (.sub (.add (.reg (Lr n 5)) (.reg (rNP n)))
        (.add (.reg (Lr n 11)) (.reg (rNM n)))) = a.hi := by
      simp only [Ex.eval, hT.hC5, hT.hK11, hT.k.hnP, hT.k.hnM]
      rfl
    have hZ : a.hi ≤ a.Z := by
      have := hT.k.hsd
      omega
    refine ⟨?_, ?_, rfl⟩
    · rw [hv]
      exact (FrameT.refl (T := DvT) (J := fun j' => j' = j) hg).setReg (i := 54)
        (rn_lt n (by norm_num)) (by omega) (by omega) (Or.inr (Or.inr ⟨le_rfl, by norm_num⟩)) hZ
    · rw [hv]
      exact reg_setReg_self _ _ _

/-- The division ghost record. -/
def usG (a : UsA n) (s : RMState (Rn n) n) : DvA n :=
  ⟨s, a.Z, a.w, a.sh, a.hi, a.dd, a.iv, a.q⟩

/-- The assignment of the high part followed by the division. -/
theorem us_tail (B : ℕ) (j : Fin n) :
    RT (α := UsA n) B (fun W M a s => UsT n B M j a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧ s.slot j = a.q) := by
  have h := RT.chain (n := n) (B := B) (fun a : UsA n => a.s0) (fun a => a.Z)
    (fun c : DvA n => c.s0) (fun c => c.Z) (usG)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (P1 := fun W M a => UsT n B M j a) (P2 := fun W M c => DvH n B M j c)
    (Q1 := fun W M a s => s.reg (rHi n) = a.hi ∧ s.slot = a.s0.slot)
    (Q2 := fun W M c s => s.slot j = c.q) (Q := fun W M a s => s.slot j = a.q)
    (us_hi B j) (dv_exec B j) ?_ ?_
  · refine RT.mono h (fun W M a s _ hp => hp) (fun W M a s _ hq => ?_)
    exact ⟨hq.1.mono (fun i hi => by rcases hi with h | h <;> exact h)
      (fun j' hj => by rcases hj with h | h <;> exact h), hq.2⟩
  · intro W M a s hT hf hq
    obtain ⟨h1, h2, h3⟩ := us_hi_facts hT
    have hRn : Rn n = 80 + 8 * (n + 1) := rfl
    refine ⟨hT.k.hB, hT.k.hBZ, hT.k.hM, hT.k.hw, hT.k.hsh, ?_, hT.k.hddZ, hT.k.hivZ,
      ?_, ?_, ?_, hq.1, ?_, hT.k.hdpos, ?_, hT.k.hinv, hT.k.hcop, ?_, hT.k.hq⟩
    · have := hT.k.hsd
      show a.hi ≤ a.Z
      omega
    · exact (hf.reg 6 (rn_lt n (by norm_num)) (by unfold DvT; omega)).trans hT.k.hwd
    · exact (hf.reg 39 (rn_lt n (by norm_num)) (by unfold DvT; omega)).trans hT.k.hdv
    · exact (hf.reg 52 (by omega) (by unfold DvT; omega)).trans hT.k.hyi
    · exact (hf.reg 53 (by omega) (by unfold DvT; omega)).trans hT.k.hrsh
    · show s.slot j < B ^ a.w
      rw [congrFun hq.2 j, hT.hX]
      exact hT.hXlt
    · show s.slot j + a.hi * B ^ a.w = _
      rw [congrFun hq.2 j, hT.hX]
      exact h2
  · intro W M a s s2 _ _ _ h2
    exact h2

theorem kv_le {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (hg : Good n W Z ρ) : Kv n ρ ≤ 6 * Z := by
  have a1 := hg.hb (rA1P n) (smallReg_rg (i := 33) (by omega) (by omega) (by omega) (by omega))
  have a2 := hg.hb (rA1M n) (smallReg_rg (i := 34) (by omega) (by omega) (by omega) (by omega))
  have a3 := hg.hb (rA2P n) (smallReg_rg (i := 35) (by omega) (by omega) (by omega) (by omega))
  have a4 := hg.hb (rA2M n) (smallReg_rg (i := 36) (by omega) (by omega) (by omega) (by omega))
  have a5 := hg.hb (rC0P n) (smallReg_rg (i := 37) (by omega) (by omega) (by omega) (by omega))
  have a6 := hg.hb (rC0M n) (smallReg_rg (i := 38) (by omega) (by omega) (by omega) (by omega))
  unfold Kv
  omega

/-- The ghost record after the affine pass. -/
def usG1 (j : Fin n) (a : UsA n) (s : RMState (Rn n) n) : UsA n :=
  { a with s0 := s, X := s.slot j, C := s.reg (Lr n 5), K := s.reg (Lr n 11) }

/-- The facts about the affine pass that the tail needs. -/
def UsQ (B : ℕ) (j : Fin n) (a : UsA n) (F : ℤ) (s : RMState (Rn n) n) : Prop :=
  s.slot j < B ^ a.w ∧
    (s.slot j : ℤ) + ((s.reg (Lr n 5) : ℤ) - s.reg (Lr n 11)) * (B : ℤ) ^ a.w = F ∧
    s.reg (Lr n 11) = Kv n a.s0.reg ∧ s.reg (Lr n 5) ≤ 2 * s.reg (Lr n 11)

theorem us_link {B M W : ℕ} {j : Fin n} {a : UsA n} {s : RMState (Rn n) n} {F : ℤ}
    (hk : UsK n B M a)
    (hf : FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s) (hq : UsQ B j a F s)
    (hY : F + ((a.nP : ℤ) - a.nM) * (B : ℤ) ^ a.w = ((B ^ a.sh * a.dd * a.q : ℕ) : ℤ)) :
    UsT n B M j (usG1 j a s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨⟨hk.hB, hk.hBZ, hk.hM, hk.hw, hk.hsh, hk.hddZ, hk.hivZ, hk.hdpos, hk.hinv,
    hk.hcop, ?_, ?_, ?_, ?_, ?_, ?_, hk.hq, hk.hsd⟩, rfl, h1, rfl, rfl, h4, ?_, ?_⟩
  · exact (hf.reg 6 (rn_lt n (by norm_num)) (by unfold DvT; omega)).trans hk.hwd
  · exact (hf.reg 39 (rn_lt n (by norm_num)) (by unfold DvT; omega)).trans hk.hdv
  · exact (hf.reg 52 (by omega) (by unfold DvT; omega)).trans hk.hyi
  · exact (hf.reg 53 (by omega) (by unfold DvT; omega)).trans hk.hrsh
  · exact (hf.reg 57 (by omega) (by unfold DvT; omega)).trans hk.hnP
  · exact (hf.reg 58 (by omega) (by unfold DvT; omega)).trans hk.hnM
  · have := kv_le hf.good
    have r1 := hf.reg 33 (by omega) (by unfold DvT; omega)
    have r2 := hf.reg 34 (by omega) (by unfold DvT; omega)
    have r3 := hf.reg 35 (by omega) (by unfold DvT; omega)
    have r4 := hf.reg 36 (by omega) (by unfold DvT; omega)
    have r5 := hf.reg 37 (by omega) (by unfold DvT; omega)
    have r6 := hf.reg 38 (by omega) (by unfold DvT; omega)
    have e : Kv n s.reg = Kv n a.s0.reg := by
      unfold Kv
      rw [r1, r2, r3, r4, r5, r6]
    show s.reg (Lr n 11) ≤ 6 * a.Z
    omega
  · show (s.slot j : ℤ) + ((s.reg (Lr n 5) : ℤ) - s.reg (Lr n 11) + a.nP - a.nM) * (B : ℤ) ^ a.w =
      ((B ^ a.sh * a.dd * a.q : ℕ) : ℤ)
    calc (s.slot j : ℤ) + ((s.reg (Lr n 5) : ℤ) - s.reg (Lr n 11) + a.nP - a.nM) * (B : ℤ) ^ a.w
        = ((s.slot j : ℤ) + ((s.reg (Lr n 5) : ℤ) - s.reg (Lr n 11)) * (B : ℤ) ^ a.w) +
          ((a.nP : ℤ) - a.nM) * (B : ℤ) ^ a.w := by ring
      _ = F + ((a.nP : ℤ) - a.nM) * (B : ℤ) ^ a.w := by rw [h2]
      _ = _ := hY

/-- The hypotheses of a two-slot update. -/
structure UsH2 (n B M : ℕ) (j1 j2 : Fin n) (a : UsA n) : Prop where
  k : UsK n B M a
  hx1 : a.s0.slot j1 < B ^ a.w
  hx2 : a.s0.slot j2 < B ^ a.w
  hY : affF n a.s0.reg (a.s0.slot j1) (a.s0.slot j2) + ((a.nP : ℤ) - a.nM) * (B : ℤ) ^ a.w =
    ((B ^ a.sh * a.dd * a.q : ℕ) : ℤ)

/-- The hypotheses of a one-slot update. -/
structure UsH1 (n B M : ℕ) (j : Fin n) (a : UsA n) : Prop where
  k : UsK n B M a
  hx1 : a.s0.slot j < B ^ a.w
  h2P : a.s0.reg (rA2P n) = 0
  h2M : a.s0.reg (rA2M n) = 0
  hY : affF n a.s0.reg (a.s0.slot j) 0 + ((a.nP : ℤ) - a.nM) * (B : ℤ) ^ a.w =
    ((B ^ a.sh * a.dd * a.q : ℕ) : ℤ)

theorem us_frame_aff {B W : ℕ} {j : Fin n} {a : UsA n} {s s' : RMState (Rn n) n} {F : ℤ} {K : ℕ}
    (hg : Good n W a.Z s.reg) (h : AffOut n B a.w true j s s' F K) :
    FrameT n W a.Z DvT (fun j' => j' = j) s s' := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨X, C, _, _, _, _, _, hfr, hcl, hsl, _⟩ := h
  refine ⟨hg.of_frame hcl hfr, fun i hi hn => ?_, fun j' hj' => hsl j' hj'⟩
  have hk : ∀ k : Fin 12, rg n i ≠ Lr n k := fun k => by
    rw [Lr_def]
    have := k.isLt
    unfold DvT at hn
    exact rg_ne (by omega) (by omega) (by omega)
  exact hfr _ hk

/-- The two-slot affine pass. -/
theorem us_aff2 (B : ℕ) (j1 j2 : Fin n) (hj : j1 ≠ j2) :
    RT (α := UsA n) B (fun W M a s => UsH2 n B M j1 j2 a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j1) a.s0 s ∧
        UsQ B j1 a (affF n a.s0.reg (a.s0.slot j1) (a.s0.slot j2)) s) := by
  refine ⟨aff2Cmd n B true j1 j2, fun W M a s hs hp => ?_⟩
  obtain ⟨hH, rfl, hg⟩ := hp
  obtain ⟨s', hex, hout, _⟩ := aff2_exec B W M true j1 j2 hj a.s0 hg.hc hs.1 hH.k.hB hH.k.hw
    hH.k.hwd hH.k.hM hH.hx1 hH.hx2 (affCap_of_good hg hH.k.hBZ)
  have hfr := us_frame_aff (B := B) hg hout
  obtain ⟨X, C, hX, heq, h5, h11, hCK, _, _, _, hsl⟩ := hout
  refine ⟨s', ⟨hfr, ?_, ?_, ?_, ?_⟩, hex⟩
  · rw [if_pos rfl] at hsl
    rw [hsl]
    exact hX
  · rw [if_pos rfl] at hsl
    rw [hsl, h5, h11]
    exact heq
  · rw [h11]
  · rw [h5, h11]
    exact hCK

/-- The one-slot affine pass. -/
theorem us_aff1 (B : ℕ) (j : Fin n) :
    RT (α := UsA n) B (fun W M a s => UsH1 n B M j a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧
        UsQ B j a (affF n a.s0.reg (a.s0.slot j) 0) s) := by
  refine ⟨aff1Cmd n B true j, fun W M a s hs hp => ?_⟩
  obtain ⟨hH, rfl, hg⟩ := hp
  obtain ⟨s', hex, hout⟩ := aff1_exec B W M true j a.s0 hg.hc hs.1 hH.k.hB hH.k.hw
    hH.k.hwd hH.k.hM hH.hx1 (affCap_of_good hg hH.k.hBZ) hH.h2P hH.h2M
  have hfr := us_frame_aff (B := B) hg hout
  obtain ⟨X, C, hX, heq, h5, h11, hCK, _, _, _, hsl⟩ := hout
  refine ⟨s', ⟨hfr, ?_, ?_, ?_, ?_⟩, hex⟩
  · rw [if_pos rfl] at hsl
    rw [hsl]
    exact hX
  · rw [if_pos rfl] at hsl
    rw [hsl, h5, h11]
    exact heq
  · rw [h11]
  · rw [h5, h11]
    exact hCK

/-- Replace slot `j1` by the exact quotient of an affine form in the slots `j1`, `j2`. -/
theorem us_exec2 (B : ℕ) (j1 j2 : Fin n) (hj : j1 ≠ j2) :
    RT (α := UsA n) B (fun W M a s => UsH2 n B M j1 j2 a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j1) a.s0 s ∧ s.slot j1 = a.q) := by
  have h := RT.chain (n := n) (B := B) (fun a : UsA n => a.s0) (fun a => a.Z)
    (fun c : UsA n => c.s0) (fun c => c.Z) (usG1 j1)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (P1 := fun W M a => UsH2 n B M j1 j2 a) (P2 := fun W M c => UsT n B M j1 c)
    (Q1 := fun W M a s => UsQ B j1 a (affF n a.s0.reg (a.s0.slot j1) (a.s0.slot j2)) s)
    (Q2 := fun W M c s => s.slot j1 = c.q) (Q := fun W M a s => s.slot j1 = a.q)
    (us_aff2 B j1 j2 hj) (us_tail B j1) ?_ ?_
  · refine RT.mono h (fun W M a s _ hp => hp) (fun W M a s _ hq => ?_)
    exact ⟨hq.1.mono (fun i hi => by rcases hi with h | h <;> exact h)
      (fun j' hj => by rcases hj with h | h <;> exact h), hq.2⟩
  · intro W M a s hH hf hq
    exact us_link hH.k hf hq hH.hY
  · intro W M a s s2 _ _ _ h2
    exact h2

/-- Replace slot `j` by the exact quotient of an affine form in the slot `j`. -/
theorem us_exec1 (B : ℕ) (j : Fin n) :
    RT (α := UsA n) B (fun W M a s => UsH1 n B M j a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun j' => j' = j) a.s0 s ∧ s.slot j = a.q) := by
  have h := RT.chain (n := n) (B := B) (fun a : UsA n => a.s0) (fun a => a.Z)
    (fun c : UsA n => c.s0) (fun c => c.Z) (usG1 j)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (P1 := fun W M a => UsH1 n B M j a) (P2 := fun W M c => UsT n B M j c)
    (Q1 := fun W M a s => UsQ B j a (affF n a.s0.reg (a.s0.slot j) 0) s)
    (Q2 := fun W M c s => s.slot j = c.q) (Q := fun W M a s => s.slot j = a.q)
    (us_aff1 B j) (us_tail B j) ?_ ?_
  · refine RT.mono h (fun W M a s _ hp => hp) (fun W M a s _ hq => ?_)
    exact ⟨hq.1.mono (fun i hi => by rcases hi with h | h <;> exact h)
      (fun j' hj => by rcases hj with h | h <;> exact h), hq.2⟩
  · intro W M a s hH hf hq
    exact us_link hH.k hf hq hH.hY
  · intro W M a s s2 _ _ _ h2
    exact h2

end Agafonov.Holzer.Alg
