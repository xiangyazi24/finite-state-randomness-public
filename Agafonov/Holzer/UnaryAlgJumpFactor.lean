module
public import Agafonov.Holzer.UnaryAlgJumpCoeffs
@[expose] public section

/-!
# Divisor preparation for exact jumps

The divisor is used by the compressed simulation in Holzer's Theorem 17.

Repeated division removes all powers of the radix from the positive winner magnitude.
The quotient decreases at every loop iteration. A separate bounded search can use the
coprime factor to obtain the inverse required by the exact division.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The test for one more exact division by the radix. -/
abbrev rJumpFactor (n : ℕ) : Fin (Rn n) := rg n 73

/-- Scalar registers used while removing powers of the radix. -/
def JumpFactorWrites (i : ℕ) : Prop := i = 39 ∨ i = 53 ∨ i = 73

/-- The entry register file and scalar bound for removing radix factors. -/
structure JumpFactorInput (n : ℕ) where
  entry : RMState (Rn n) n
  Z : ℕ

/-- A certified positive factorization into a power of the radix and a factor not divisible by it. -/
structure JumpFactorPost (B : ℕ) (s : RMState (Rn n) n) (D : ℕ) : Prop where
  positive : 0 < s.reg (rDv n)
  factored : B ^ s.reg (rSh n) * s.reg (rDv n) = D
  reduced : s.reg (rDv n) % B ≠ 0

private def keepFactor (B : ℕ) (s : RMState (Rn n) n) : Nat :=
  1 - s.reg (rDv n) % B

private theorem factorGuard (B : ℕ) :
    RT (S := n) (α := JumpFactorInput n) B
      (fun W _ a s => s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧ 0 < B)
      (fun _ _ a s => s = a.entry.setReg (rJumpFactor n) (keepFactor B a.entry)) := by
  let e : Ex (Rn n) := .sub (.const 1) (.mod (.reg (rDv n)) (.const B))
  have hd : (registerEnv n).Plain (rJumpFactor n) := plain_ge (by omega) (by omega)
  refine RT.assign (registerEnv n) (rJumpFactor n) e ?_ (by change 5 ≤ 12; decide) hd.1 ?_ ?_
  · intro r hr
    simp [e, Ex.regs] at hr
    subst r
    exact plain_ge (by omega) (by omega)
  · rintro W M a s hs ⟨rfl, hg, hBZ, hB⟩
    exact ⟨hg.hc, (show 1 ≤ 4 by decide).trans (hg.hZ.trans hg.zle), hs.1 _, hBZ.trans hg.zle, hB⟩
  · rintro W M a s hs ⟨rfl, _, _, _⟩
    rfl

private theorem factorQuotient (B : ℕ) :
    RT (S := n) (α := JumpFactorInput n) B
      (fun W _ a s => s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧ 0 < B)
      (fun _ _ a s => s = a.entry.setReg (rDv n) (a.entry.reg (rDv n) / B)) := by
  let e : Ex (Rn n) := .div (.reg (rDv n)) (.const B)
  have hd : (registerEnv n).Plain (rDv n) := plain_ge (by omega) (by omega)
  refine RT.assign (registerEnv n) (rDv n) e ?_ (by change 4 ≤ 12; decide) hd.1 ?_ ?_
  · intro r hr
    simp [e, Ex.regs] at hr
    subst r
    exact hd
  · rintro W M a s hs ⟨rfl, hg, hBZ, hB⟩
    exact ⟨hg.hc, hs.1 _, hBZ.trans hg.zle, hB⟩
  · rintro W M a s hs ⟨rfl, _, _, _⟩
    rfl

/-- Remove radix factors by a capped while loop, preserving every slot and other register. -/
theorem jumpFactor (B : ℕ) (hB : 2 ≤ B) :
    RT (S := n) (α := JumpFactorInput n) B
      (fun W _ a s => s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧
        0 < s.reg (rDv n) ∧ s.reg (rDv n) = s.reg (rJumpMag n))
      (fun W _ a s => FrameT n W a.Z JumpFactorWrites (fun _ => False) a.entry s ∧
        JumpFactorPost B s (a.entry.reg (rJumpMag n))) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨ct, ht⟩ := factorGuard (n := n) B
  obtain ⟨cd, hd⟩ := factorQuotient (n := n) B
  let core : RMCmd (Rn n) n := .seq cd (.seq (.inc (rSh n)) ct)
  let P := fun W (_ : ℕ) (a : JumpFactorInput n) (s : RMState (Rn n) n) =>
    s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧
      0 < s.reg (rDv n) ∧ s.reg (rDv n) = s.reg (rJumpMag n)
  have hzero : RT B P
      (fun W M a s => P W M a a.entry ∧ s = a.entry.setReg (rSh n) 0) := by
    refine RT.setC (Zf := fun a : JumpFactorInput n => a.Z) (rSh n) 0 (plain_ge (by omega) (by omega)) ?_ ?_
    · intro W M a s hs hp
      exact ⟨hp.2.1, Nat.zero_le _⟩
    · intro W M a s hs hp
      have he := hp.1
      subst s
      exact ⟨hp, rfl⟩
  obtain ⟨cz, hz⟩ := hzero
  refine ⟨.seq cz (.seq ct (.whileNZ (rJumpFactor n) core)), ?_⟩
  intro W M a s hs hp
  obtain ⟨t, ⟨ha, ht0⟩, he0⟩ := hz W M a s hs hp
  let D := a.entry.reg (rJumpMag n)
  have hDZ : D ≤ a.Z := ha.2.1.hb _
    (smallReg_rg (i := 68) (by omega) (by decide) (by decide) (by decide))
  let Frame := fun x => FrameT n W a.Z JumpFactorWrites (fun _ => False) a.entry x
  have fT : Frame t := by
    rw [ht0]
    exact (FrameT.refl (T := JumpFactorWrites) (J := fun _ => False) ha.2.1).setReg
      (i := 53) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) (Nat.zero_le _)
  have hTD : t.reg (rDv n) = D := by
    rw [ht0, reg_setReg_ne (i := 53) (k := 39) (by omega) (by omega) (by decide)]
    exact ha.2.2.2.2
  have hTsh : t.reg (rSh n) = 0 := by rw [ht0, reg_setReg_self]
  have hD : 0 < D := by
    change 0 < a.entry.reg (rJumpMag n)
    rw [← ha.2.2.2.2]
    exact ha.2.2.2.1
  have hBpos : 0 < B := by omega
  have hT := rm_exec_inv he0 hs
  obtain ⟨u, hu, heU⟩ := ht W M ⟨t, a.Z⟩ t hT ⟨rfl, fT.good, ha.2.2.1, hBpos⟩
  let I (x : RMState (Rn n) n) : Prop :=
    Frame x ∧ 0 < x.reg (rDv n) ∧ B ^ x.reg (rSh n) * x.reg (rDv n) = D ∧
      x.reg (rSh n) + x.reg (rDv n) ≤ D ∧ x.reg (rJumpFactor n) = keepFactor B x
  have updateTest (x : RMState (Rn n) n) (fx : Frame x) :
      Frame (x.setReg (rJumpFactor n) (keepFactor B x)) := by
    refine fx.setReg (i := 73) (by omega) (by omega) (by omega) (Or.inr (Or.inr rfl)) ?_
    have := fx.good.hZ
    unfold keepFactor
    omega
  have testPreserves (x : RMState (Rn n) n) :
      (x.setReg (rJumpFactor n) (keepFactor B x)).reg (rDv n) = x.reg (rDv n) ∧
      (x.setReg (rJumpFactor n) (keepFactor B x)).reg (rSh n) = x.reg (rSh n) ∧
      (x.setReg (rJumpFactor n) (keepFactor B x)).reg (rJumpFactor n) =
        keepFactor B (x.setReg (rJumpFactor n) (keepFactor B x)) := by
    have h39 := reg_setReg_ne (s := x) (i := 73) (k := 39) (by omega) (by omega) (by decide) (keepFactor B x)
    have h53 := reg_setReg_ne (s := x) (i := 73) (k := 53) (by omega) (by omega) (by decide) (keepFactor B x)
    refine ⟨h39, h53, ?_⟩
    rw [reg_setReg_self]
    change keepFactor B x = 1 - (x.setReg (rJumpFactor n) (keepFactor B x)).reg (rDv n) % B
    exact congrArg (fun d => 1 - d % B) h39.symm
  have hIU : I u := by
    change u = t.setReg (rJumpFactor n) (keepFactor B t) at hu
    rw [hu]
    obtain ⟨r39, r53, r73⟩ := testPreserves t
    refine ⟨updateTest t fT, ?_, ?_, ?_, r73⟩ <;> rw [r39]
    · rw [hTD]; exact hD
    · rw [r53, hTD, hTsh, pow_zero, one_mul]
    · rw [r53, hTD, hTsh, zero_add]
  have step (x : RMState (Rn n) n) (hx : RMInv B W M x) (hi : I x)
      (hl : 0 < x.reg (rJumpFactor n)) :
      ∃ y, RMExec B W M core x y ∧ I y ∧ y.reg (rDv n) < x.reg (rDv n) := by
    obtain ⟨fx, hpos, hprod, hsum, htest⟩ := hi
    let d := x.reg (rDv n)
    let sh := x.reg (rSh n)
    let d' := d / B
    change 0 < d at hpos
    change B ^ sh * d = D at hprod
    change sh + d ≤ D at hsum
    have hz : d % B = 0 := by
      rw [htest] at hl
      change 0 < 1 - d % B at hl
      omega
    have hmul : B * d' = d := by simpa only [hz, Nat.add_zero] using Nat.div_add_mod d B
    have hlt : d' < d := Nat.div_lt_self hpos (by omega)
    have hpos' : 0 < d' := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0, mul_zero] at hmul
      exact (Nat.ne_of_gt hpos) hmul.symm
    have hddZ : d' ≤ a.Z := by omega
    have hshZ : sh + 1 ≤ a.Z := by omega
    obtain ⟨x', hx', he⟩ := hd W M ⟨x, a.Z⟩ x hx ⟨rfl, fx.good, ha.2.2.1, hBpos⟩
    change x' = x.setReg (rDv n) d' at hx'
    let x'' := x'.setReg (rSh n) (x'.reg (rSh n) + 1)
    have hxSh : x'.reg (rSh n) = sh := by
      rw [hx']
      exact reg_setReg_ne (i := 39) (k := 53) (by omega) (by omega) (by decide) _
    have hx''d : x''.reg (rDv n) = d' := by
      change (x'.setReg (rSh n) _).reg (rDv n) = _
      rw [reg_setReg_ne (i := 53) (k := 39) (by omega) (by omega) (by decide), hx', reg_setReg_self]
    have hx''sh : x''.reg (rSh n) = sh + 1 := by
      change (x'.setReg (rSh n) _).reg (rSh n) = _
      rw [reg_setReg_self, hxSh]
    have he' : RMExec B W M (.inc (rSh n)) x' x'' := RMExec.inc (by
      rw [hxSh]
      exact lt_of_lt_of_le (by omega : sh < a.Z) fx.good.zle)
    have fx' : Frame x' := by
      rw [hx']
      exact fx.setReg (i := 39) (by omega) (by omega) (by omega) (Or.inl rfl) hddZ
    have fx'' : Frame x'' := by
      change Frame (x'.setReg (rSh n) (x'.reg (rSh n) + 1))
      rw [hxSh]
      exact fx'.setReg (i := 53) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) hshZ
    obtain ⟨y, hy, hyE⟩ := ht W M ⟨x'', a.Z⟩ x'' (rm_exec_inv he' (rm_exec_inv he hx))
      ⟨rfl, fx''.good, ha.2.2.1, hBpos⟩
    refine ⟨y, RMExec.seq he (RMExec.seq he' hyE), ?_, ?_⟩
    all_goals
      change y = x''.setReg (rJumpFactor n) (keepFactor B x'') at hy
      rw [hy]
    · obtain ⟨r39, r53, r73⟩ := testPreserves x''
      refine ⟨updateTest x'' fx'', ?_, ?_, ?_, r73⟩
      · rw [r39, hx''d]; exact hpos'
      · rw [r39, r53, hx''d, hx''sh, pow_succ, mul_assoc, hmul]
        exact hprod
      · rw [r39, r53, hx''d, hx''sh]
        omega
    · rw [(testPreserves x'').1, hx''d]
      exact hlt
  have run (v : ℕ) : ∀ x, x.reg (rDv n) = v → RMInv B W M x → I x →
      ∃ y, RMExec B W M (.whileNZ (rJumpFactor n) core) x y ∧
        Frame y ∧ JumpFactorPost B y D := by
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro x hv hx hi
      by_cases hz : x.reg (rJumpFactor n) = 0
      · obtain ⟨fx, hpos, hprod, _, htest⟩ := hi
        refine ⟨x, RMExec.whileNZ_done hz, fx, ⟨hpos, hprod, ?_⟩⟩
        intro hm
        rw [htest, keepFactor, hm] at hz
        omega
      · have hn : 0 < x.reg (rJumpFactor n) := Nat.pos_of_ne_zero hz
        obtain ⟨x', he, hi', hlt⟩ := step x hx hi hn
        obtain ⟨y, he', hy⟩ := ih (x'.reg (rDv n)) (hlt.trans_eq hv) x' rfl (rm_exec_inv he hx) hi'
        exact ⟨y, RMExec.whileNZ_step hn he he', hy⟩
  obtain ⟨y, he, hy⟩ := run (u.reg (rDv n)) u rfl (rm_exec_inv heU hT) hIU
  exact ⟨y, hy, RMExec.seq he0 (RMExec.seq heU he)⟩


end Agafonov.Holzer.Alg
