import Agafonov.Holzer.UnaryAlgJumpFactor
import Agafonov.Holzer.UnaryAlgJumpSlots

/-!
# Inverse search for the reduced jump divisor

The inverse is used by the compressed simulation in Holzer's Theorem 17.

The reduced divisor is coprime to the prime radix. A scalar search increments the candidate
until multiplication gives one modulo the radix. An inverse below the radix bounds the search.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The scalar test for a candidate inverse. -/
abbrev rJumpInverse (n : ℕ) : Fin (Rn n) := rg n 74

/-- Scalar registers modified by the inverse search. -/
def JumpInverseWrites (i : ℕ) : Prop := i = 52 ∨ i = 74

private def inverseExpr (n B : ℕ) : Ex (Rn n) :=
  Ex.neq (.mod (.mul (.reg (rDv n)) (.reg (rYi n))) (.const B)) (.const 1)

private theorem inverseEval {B : ℕ} (s : RMState (Rn n) n) :
    (inverseExpr n B).eval s.reg = 0 ↔ s.reg (rDv n) * s.reg (rYi n) % B = 1 := by
  exact Ex.eval_neq s.reg (.mod (.mul (.reg (rDv n)) (.reg (rYi n))) (.const B)) (.const 1)

private theorem inverseReads {n B : ℕ} {r : Fin (Rn n)}
    (hr : r ∈ (inverseExpr n B).regs) : r = rDv n ∨ r = rYi n := by
  simp [inverseExpr, Ex.neq, Ex.regs] at hr
  tauto

private theorem inverseTest (B : ℕ) :
    RT (S := n) (α := JumpFactorInput n) B
      (fun W _ a s => s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧ 0 < B)
      (fun _ _ a s => s = a.entry.setReg (rJumpInverse n) ((inverseExpr n B).eval a.entry.reg)) := by
  refine RT.asgG (fun (a : JumpFactorInput n) => a.Z) (rJumpInverse n) (inverseExpr n B) ?_
    (by change 6 ≤ 12; decide) (plain_ge (by omega) (by omega)) (by change 3 ≤ 6; decide) ?_ ?_ ?_
  · intro r hr
    rcases inverseReads hr with rfl | rfl <;> exact plain_ge (by omega) (by omega)
  · intro r hr
    rcases inverseReads hr with rfl | rfl <;>
      exact smallReg_rg (by omega) (by omega) (by omega) (by omega)
  · rintro W M a s hs ⟨rfl, hg, hBZ, hB⟩
    have h1 : 1 ≤ a.Z := by have := hg.hZ; omega
    refine ⟨hg, ?_, ?_⟩
    · exact ⟨⟨⟨⟨trivial, trivial⟩, hBZ⟩, h1⟩, h1, ⟨trivial, trivial⟩, hBZ⟩
    · exact ⟨⟨⟨⟨trivial, trivial⟩, trivial, hB⟩, trivial⟩,
        trivial, ⟨trivial, trivial⟩, trivial, hB⟩
  · rintro W M a s hs ⟨rfl, _, _, _⟩
    rfl

/-- Find an inverse modulo the radix without modifying the divisor or the slot positions. -/
theorem jumpFindInverse (B : ℕ) (hB : 2 ≤ B) :
    RT (S := n) (α := JumpFactorInput n) B
      (fun W _ a s => s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧ Nat.Coprime (s.reg (rDv n)) B)
      (fun W _ a s => FrameT n W a.Z JumpInverseWrites (fun _ => False) a.entry s ∧
        s.reg (rDv n) * s.reg (rYi n) % B = 1) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hBp : 0 < B := by omega
  obtain ⟨ct, ht⟩ := inverseTest (n := n) B
  let core : RMCmd (Rn n) n := .seq (.inc (rYi n)) ct
  let P := fun W (_ : ℕ) (a : JumpFactorInput n) (s : RMState (Rn n) n) =>
    s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧ Nat.Coprime (s.reg (rDv n)) B
  have hzero : RT B P (fun W M a s => P W M a a.entry ∧ s = a.entry.setReg (rYi n) 0) := by
    refine RT.setC (Zf := fun a : JumpFactorInput n => a.Z) (rYi n) 0 (plain_ge (by omega) (by omega)) ?_ ?_
    · intro W M a s hs hp
      exact ⟨hp.2.1, Nat.zero_le _⟩
    · intro W M a s hs hp
      have he := hp.1
      subst s
      exact ⟨hp, rfl⟩
  obtain ⟨cz, hz⟩ := hzero
  refine ⟨.seq cz (.seq ct (.whileNZ (rJumpInverse n) core)), ?_⟩
  intro W M a s hs hp
  obtain ⟨t, ⟨hp', ht0⟩, he0⟩ := hz W M a s hs hp
  let d := a.entry.reg (rDv n)
  obtain ⟨iv, hiv⟩ := Aff.exists_inv hB hp'.2.2.2
  let lim := iv % B
  have hlim : lim < B := Nat.mod_lt _ hBp
  have hlim_inv : d * lim % B = 1 := by
    have hm : d * lim % B = d * iv % B := (Nat.mod_modEq iv B).mul_left d
    exact hm.trans hiv
  let Frame := fun x => FrameT n W a.Z JumpInverseWrites (fun _ => False) a.entry x
  have fT : Frame t := by
    rw [ht0]
    exact (FrameT.refl (T := JumpInverseWrites) (J := fun _ => False) hp'.2.1).setReg
      (i := 52) (by omega) (by omega) (by omega) (Or.inl rfl) (Nat.zero_le _)
  have hTY : t.reg (rYi n) = 0 := by rw [ht0, reg_setReg_self]
  let I (x : RMState (Rn n) n) : Prop :=
    Frame x ∧ x.reg (rYi n) ≤ lim ∧ x.reg (rJumpInverse n) = (inverseExpr n B).eval x.reg
  have testUpdate (x : RMState (Rn n) n) (fx : Frame x) (hx : x.reg (rYi n) ≤ lim) :
      I (x.setReg (rJumpInverse n) ((inverseExpr n B).eval x.reg)) := by
    let v := (inverseExpr n B).eval x.reg
    have h1 := Nat.mod_lt (x.reg (rDv n) * x.reg (rYi n)) hBp
    have hZ : v ≤ a.Z := by
      have := fx.good.hZ
      have := hp'.2.2.1
      change (x.reg (rDv n) * x.reg (rYi n) % B - 1) +
        (1 - x.reg (rDv n) * x.reg (rYi n) % B) ≤ a.Z
      omega
    have h52 := reg_setReg_ne (s := x) (i := 74) (k := 52) (by omega) (by omega) (by decide) v
    have h39 := reg_setReg_ne (s := x) (i := 74) (k := 39) (by omega) (by omega) (by decide) v
    refine ⟨fx.setReg (i := 74) (by omega) (by omega) (by omega) (Or.inr rfl) hZ, ?_, ?_⟩
    · rw [h52]; exact hx
    · rw [reg_setReg_self]
      change Ex.eval x.reg (inverseExpr n B) =
        Ex.eval (x.setReg (rJumpInverse n) v).reg (inverseExpr n B)
      apply Ex.eval_congr
      intro r hr
      rcases inverseReads hr with rfl | rfl
      · exact h39.symm
      · exact h52.symm
  have hT := rm_exec_inv he0 hs
  obtain ⟨u, hu, heU⟩ := ht W M ⟨t, a.Z⟩ t hT ⟨rfl, fT.good, hp'.2.2.1, hBp⟩
  have hU : I u := by
    rw [hu]
    exact testUpdate t fT (by omega)
  have run (v : ℕ) : ∀ x, lim - x.reg (rYi n) = v → RMInv B W M x → I x →
      ∃ y, RMExec B W M (.whileNZ (rJumpInverse n) core) x y ∧ Frame y ∧
        y.reg (rDv n) * y.reg (rYi n) % B = 1 := by
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro x hm hx ⟨fx, hi, htst⟩
      by_cases hz : x.reg (rJumpInverse n) = 0
      · exact ⟨x, RMExec.whileNZ_done hz, fx, (inverseEval x).mp (htst.symm.trans hz)⟩
      · have h39 := fx.reg 39 (by omega) (by unfold JumpInverseWrites; omega)
        have hlt : x.reg (rYi n) < lim := by
          by_contra hn
          have he : x.reg (rYi n) = lim := by omega
          apply hz
          rw [htst]
          apply (inverseEval x).mpr
          rw [h39, he]
          exact hlim_inv
        let t := x.setReg (rYi n) (x.reg (rYi n) + 1)
        have body : RMExec B W M (.inc (rYi n)) x t := RMExec.inc (by
          have hBW := hp'.2.2.1.trans fx.good.zle
          omega)
        have hTZ : x.reg (rYi n) + 1 ≤ a.Z := by
          have hBZ := hp'.2.2.1
          omega
        have fT : Frame t :=
          fx.setReg (i := 52) (by omega) (by omega) (by omega) (Or.inl rfl) hTZ
        have hTY : t.reg (rYi n) = x.reg (rYi n) + 1 := reg_setReg_self _ _ _
        have hTl : t.reg (rYi n) ≤ lim := by omega
        have ht' := rm_exec_inv body hx
        obtain ⟨u, hu, he⟩ := ht W M ⟨t, a.Z⟩ t ht' ⟨rfl, fT.good, hp'.2.2.1, hBp⟩
        have hU : I u := by rw [hu]; exact testUpdate t fT hTl
        have hUY : u.reg (rYi n) = t.reg (rYi n) := by
          rw [hu]
          exact reg_setReg_ne (i := 74) (k := 52) (by omega) (by omega) (by decide) _
        obtain ⟨y, hey, hy⟩ := ih (lim - u.reg (rYi n)) (by omega) u rfl (rm_exec_inv he ht') hU
        exact ⟨y, RMExec.whileNZ_step (Nat.pos_of_ne_zero hz) (RMExec.seq body he) hey, hy⟩
  obtain ⟨y, he, hy⟩ := run _ u rfl (rm_exec_inv heU hT) hU
  exact ⟨y, hy, RMExec.seq he0 (RMExec.seq heU he)⟩

/-- Assemble positive factorization and inverse search at a prime radix. -/
theorem jumpPrepareDivisor (B : ℕ) (hB : B.Prime) :
    RT (S := n) (α := JumpFactorInput n) B
      (fun W _ a s => s = a.entry ∧ Good n W a.Z s.reg ∧ B ≤ a.Z ∧
        0 < s.reg (rDv n) ∧ s.reg (rDv n) = s.reg (rJumpMag n))
      (fun W _ a s => FrameT n W a.Z (fun i => JumpFactorWrites i ∨ JumpInverseWrites i)
          (fun _ => False) a.entry s ∧ JumpDivisor B s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨cf, hf⟩ := jumpFactor (n := n) B hB.two_le
  obtain ⟨ci, hi⟩ := jumpFindInverse (n := n) B hB.two_le
  refine ⟨.seq cf ci, ?_⟩
  intro W M a s hs hp
  obtain ⟨t, ⟨ft, ht⟩, het⟩ := hf W M a s hs hp
  have hcop : Nat.Coprime (t.reg (rDv n)) B := by
    apply Nat.Coprime.symm
    exact hB.coprime_iff_not_dvd.mpr (fun h => ht.reduced (Nat.mod_eq_zero_of_dvd h))
  obtain ⟨u, ⟨fu, hu⟩, heu⟩ := hi W M ⟨t, a.Z⟩ t (rm_exec_inv het hs) ⟨rfl, ft.good, hp.2.2.1, hcop⟩
  have hD := fu.reg 39 (by omega) (by unfold JumpInverseWrites; omega)
  have hS := fu.reg 53 (by omega) (by unfold JumpInverseWrites; omega)
  have hMag := (fu.reg 68 (by omega) (by unfold JumpInverseWrites; omega)).trans
    (ft.reg 68 (by omega) (by unfold JumpFactorWrites; omega))
  refine ⟨u, ⟨(ft.trans fu).mono (fun _ h => h) (fun _ h => h.elim id id), ?_⟩, RMExec.seq het heu⟩
  refine ⟨?_, ?_, hu, ?_⟩
  · rw [hD]; exact ht.positive
  · rw [hD, hS, hMag]; exact ht.factored
  · rw [hD]; exact hcop

#print axioms jumpFindInverse
#print axioms jumpPrepareDivisor

end Agafonov.Holzer.Alg
