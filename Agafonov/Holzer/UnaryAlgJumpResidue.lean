import Agafonov.Holzer.UnaryAlgJumpCoeffs
import Agafonov.Holzer.UnaryAlgModPass

/-!
# Marker-distance residues at a jump (Holzer, Theorem 17)

The residue pass reads a source slot throughout one radix rotation. It computes the residues
of the slot and the right endmarker without changing that slot or storing either full position.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- Residue of the chosen physical source slot. -/
abbrev rJumpSlotMod (n : ℕ) : Fin (Rn n) := rg n 71

/-- Residue of the right endmarker. -/
abbrev rJumpEndMod (n : ℕ) : Fin (Rn n) := rg n 72

/-- Nonnegative subtraction of residues modulo a positive magnitude. -/
def jumpSubMod (d x y : ℕ) : ℕ := (x % d + d - y % d) % d

/-- Modular subtraction can use small residues when the original difference is nonnegative. -/
theorem jumpSubMod_eq {d x y : ℕ} (hd : 0 < d) (hy : y ≤ x) :
    jumpSubMod d x y = (x - y) % d := by
  have hlt := Nat.mod_lt y hd
  have he : y % d + (x % d + d - y % d) = x % d + d := by omega
  have h1 : y % d + (x % d + d - y % d) ≡ x [MOD d] := by
    change (y % d + (x % d + d - y % d)) % d = x % d
    rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero]
    simp only [Nat.mod_mod]
  have h2 : y % d + (x - y) ≡ x [MOD d] := by
    have he' : y + (x - y) = x := by omega
    have h := (Nat.mod_modEq y d).add (Nat.ModEq.refl (x - y))
    rw [he'] at h
    exact h
  exact Nat.ModEq.add_left_cancel' _ (h1.trans h2.symm)

/-- The residue pass and its result extraction change only pass scratch and the residue registers. -/
def JumpResidueWrites (i : ℕ) : Prop := (40 ≤ i ∧ i < 52) ∨ i = 71 ∨ i = 72

/-- Input to the read-only residue pass. -/
structure JumpResidueInput (n : ℕ) where
  entry : RMState (Rn n) n
  Z : ℕ

/-- Conditions for the residue pass at the actual tape width. -/
structure JumpResiduePre (B W M : ℕ) (j : Fin n) (a : JumpResidueInput n) : Prop where
  base : 2 ≤ B
  base_bound : B ≤ a.Z
  width : 0 < W
  width_reg : a.entry.reg (rWd n) = W
  modulus : M = B ^ (W - 1)
  slot : a.entry.slot j < B ^ W
  divisor : 0 < a.entry.reg (rDv n)

/-- Decoding the packed residue pass result into two independent small registers. -/
theorem jumpSlotResidues (B : ℕ) (j : Fin n) :
    RT (S := n) B
      (fun W M (a : JumpResidueInput n) s => s = a.entry ∧ Good n W a.Z s.reg ∧ JumpResiduePre B W M j a)
      (fun W _ a s => FrameT n W a.Z JumpResidueWrites (fun _ => False) a.entry s ∧
        s.reg (rJumpSlotMod n) = a.entry.slot j % a.entry.reg (rDv n) ∧
        s.reg (rJumpEndMod n) = B ^ W % a.entry.reg (rDv n)) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  let E := envR n
  let fromCarry : Ex (Rn n) := .reg (Lr n 5)
  let fromDivisor : Ex (Rn n) := .reg (rDv n)
  have hrC := regsOk_reg E (plain_Lr n 5)
  have hrD := regsOk_reg E (plain_ge (n := n) (i := 39) (by omega) (by omega))
  let decode (remainder : Bool) : Ex (Rn n) :=
    if remainder then .mod fromCarry fromDivisor else .div fromCarry fromDivisor
  have assignResidue (remainder : Bool) (d : Fin (Rn n)) (hd : E.Plain d) :
      RT (S := n) (α := RMState (Rn n) n) B
        (fun W _ a s => s = a ∧ Ex.Clean E 0 s.reg ∧ 0 < s.reg (rDv n))
        (fun _ _ a s => s = a.setReg d ((decode remainder).eval a.reg)) := by
    refine RT.assign E d (decode remainder) ?_ ?_ hd.1 ?_ ?_
    · cases remainder <;>
        exact fun r hr => (List.mem_append.mp hr).elim (hrC r) (hrD r)
    · cases remainder <;> change 4 ≤ 12 <;> decide
    · rintro W M a s hs ⟨rfl, hc, hpos⟩
      refine ⟨hc, ?_⟩
      cases remainder <;> exact ⟨hs.1 _, hs.1 _, hpos⟩
    · rintro W M a s hs ⟨rfl, _, _⟩
      rfl
  obtain ⟨cx, hx⟩ := assignResidue false (rJumpSlotMod n) (plain_ge (by omega) (by omega))
  obtain ⟨cN, hN⟩ := assignResidue true (rJumpEndMod n) (plain_ge (by omega) (by omega))
  refine ⟨.seq (modCmd n B j) (.seq cx cN), ?_⟩
  rintro W M a s hs ⟨rfl, hg, hp⟩
  let D := a.entry.reg (rDv n)
  have hDZ : D ≤ a.Z := hg.hb _ (smallReg_rg (i := 39) (by omega) (by decide) (by decide) (by decide))
  have hD : 0 < D := hp.divisor
  have hcap : D * D + B * D + D + B ≤ W := by
    have hDD := Nat.mul_le_mul hDZ hDZ
    have hBZ := hp.base_bound
    have hBD := Nat.mul_le_mul hBZ hDZ
    have hZ := hg.hZ
    have hpow : a.Z ^ 3 ≤ W := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)).trans hg.hW
    have hsq : a.Z ≤ a.Z ^ 2 := Nat.le_self_pow (by decide) _
    have hcubic : 4 * a.Z ^ 2 ≤ a.Z ^ 3 := calc
      _ ≤ a.Z * a.Z ^ 2 := Nat.mul_le_mul_right _ hZ
      _ = _ := by ring
    rw [pow_two] at hsq hcubic
    omega
  obtain ⟨t, he, hval, hslot, hclean, hframe⟩ :=
    mod_exec B W M j a.entry hg.hc hs.1 hp.base hp.width hp.width_reg hp.modulus hp.slot hD hcap
  have frame : FrameT n W a.Z JumpResidueWrites (fun _ => False) a.entry t := by
    have hsmall (r : Fin (Rn n)) (hr : SmallReg n r) : t.reg r ≤ a.Z := by
      rw [hframe r hr.2.2]
      exact hg.hb r hr
    refine ⟨⟨hclean, hg.hZ, hg.hW, hsmall, ?_⟩, ?_, fun i _ => congrFun hslot i⟩
    · rw [hframe _ (rFl_ne_Lr n)]
      exact hg.hf
    · intro i hi hn
      apply hframe
      intro k hk
      have hlt := k.isLt
      have he : i = 40 + k.val := rg_inj hi (by omega) hk
      exact hn (Or.inl (by omega))
  have hdiv : t.reg (rDv n) = D := frame.reg 39 (by omega) (by unfold JumpResidueWrites; omega)
  have hpacked : t.reg (Lr n 5) = (a.entry.slot j % D) * D + B ^ W % D := hval
  have hslotmod : t.reg (Lr n 5) / t.reg (rDv n) = a.entry.slot j % D := by
    rw [hdiv, hpacked, Nat.mul_comm (a.entry.slot j % D) D, Nat.mul_add_div hD,
      Nat.div_eq_of_lt (Nat.mod_lt _ hD), Nat.add_zero]
  have hendmod : t.reg (Lr n 5) % t.reg (rDv n) = B ^ W % D := by
    rw [hdiv, hpacked, Nat.mul_comm (a.entry.slot j % D) D, Nat.mul_add_mod, Nat.mod_mod]
  have ht := rm_exec_inv he hs
  obtain ⟨u, hu, hex⟩ := hx W M t t ht ⟨rfl, hclean, by rw [hdiv]; exact hD⟩
  have hu' : u = t.setReg (rJumpSlotMod n) (a.entry.slot j % D) := by
    rw [hu]
    exact congrArg (t.setReg (rJumpSlotMod n)) hslotmod
  have fU : FrameT n W a.Z JumpResidueWrites (fun _ => False) a.entry u := by
    rw [hu']
    exact frame.setReg (i := 71) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl))
      ((Nat.mod_lt _ hD).le.trans hDZ)
  have huD : u.reg (rDv n) = D := fU.reg 39 (by omega) (by unfold JumpResidueWrites; omega)
  have hu5 : u.reg (Lr n 5) = t.reg (Lr n 5) := by
    rw [hu']
    exact reg_setReg_ne (i := 71) (k := 45) (by omega) (by omega) (by decide) _
  obtain ⟨v, hv, hev⟩ := hN W M u u (rm_exec_inv hex ht)
    ⟨rfl, fU.good.hc, by rw [huD]; exact hD⟩
  have hv' : v = u.setReg (rJumpEndMod n) (B ^ W % D) := by
    rw [hv]
    change u.setReg (rJumpEndMod n) (u.reg (Lr n 5) % u.reg (rDv n)) = _
    rw [hu5, huD]
    have h := hendmod
    rw [hdiv] at h
    rw [h]
  refine ⟨v, ⟨?_, ?_, ?_⟩, RMExec.seq he (RMExec.seq hex hev)⟩
  · rw [hv']
    exact fU.setReg (i := 72) (by omega) (by omega) (by omega) (Or.inr (Or.inr rfl))
      ((Nat.mod_lt _ hD).le.trans hDZ)
  · rw [hv', reg_setReg_ne (i := 72) (k := 71) (by omega) (by omega) (by decide), hu', reg_setReg_self]
  · rw [hv', reg_setReg_self]

#print axioms jumpSubMod_eq
#print axioms jumpSlotResidues

end Agafonov.Holzer.Alg
