module
public import Agafonov.Holzer.UnaryAlgJumpExecute
public import Agafonov.Holzer.UnaryAlgCheckpointRun
public import Agafonov.Holzer.UnaryAlgCheckpointWinner
public import Agafonov.Holzer.UnaryAlgOrbit
@[expose] public section

/-!
# The far checkpoint at a prime radix (Holzer, Theorem 17)

Once every head is far from both markers, the orbit block computes the drifts.
A stationary orbit stops the simulation. Otherwise the current winner determines
an exact jump and the newly anchored state continues to the ordinary step.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

private theorem farScale {B W M e Z : ℕ} (h : LoopBounds n B W M e Z) :
    5 * (codeQ e + 1) ^ 2 ≤ Z := by
  have he := h.2.1.pos
  have hq := codeQ_le_code e
  have hp : codeQ e + 1 ≤ 2 * e := by omega
  have hC : 5 ≤ initScale n B := by
    change 5 ≤ B + 3 ^ (n + 1) + n + 100
    exact (by decide : 5 ≤ 100).trans (Nat.le_add_left 100 _)
  have hs : 20 ≤ (initScale n B) ^ 2 :=
    (show 20 ≤ (5 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_left hC 2)
  calc
    5 * (codeQ e + 1) ^ 2 ≤ 5 * (2 * e) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)
    _ = 20 * e ^ 2 := by ring
    _ ≤ (initScale n B) ^ 2 * e ^ 2 := Nat.mul_le_mul_right _ hs
    _ = Z := by rw [h.2.2.2, mul_pow]

private theorem farFlag (B : ℕ) (i v : ℕ) (hfree : Free n i) (hv : v ≤ 1) :
    RT (S := n) (α := Gh n) B
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s)
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧ s.reg (rg n i) = v) := by
  refine RT.setC (Zf := fun a : Gh n => a.Z) (rg n i) v hfree.plain ?_ ?_
  · intro W M a s hs h
    exact ⟨h.good, hv.trans (by have := h.good.hZ; omega)⟩
  · intro W M a s hs h
    exact ⟨h.upd hfree (hv.trans (by have := h.good.hZ; omega)), reg_setReg_self _ _ _⟩

/-- Construct the full far branch from the orbit, winner and exact slot jump commands. -/
theorem farCheckpoint (B : ℕ) (hB : B.Prime) (hn : 0 < n) : FarSpec n B := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨orbit, ho⟩ := orbitReg_of_rep (n := n) B
  obtain ⟨winner, hw⟩ := winSelect_of_rep (n := n) B hB.two_le
  obtain ⟨jump, hj⟩ := farJumpReg (n := n) B hB hn
  have hfo : Free n 31 := by unfold Free; omega
  obtain ⟨clearDef, hd⟩ := farFlag (n := n) B 8 0 (free8 n) (by decide)
  have outReset : RT (α := Gh n) B
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧ s.reg (rDef n) = 0)
      (fun _ _ _ s => s.reg (rDef n) = 0 ∧ s.reg (rAccept n) = 0) := by
    refine RT.setC (Zf := fun a : Gh n => a.Z) (rAccept n) 0 hfo.plain ?_ ?_
    · intro W M a s hs h
      exact ⟨h.1.good, Nat.zero_le _⟩
    · intro W M a s hs h
      exact ⟨(reg_setReg_ne (i := 31) (k := 8) (by omega) (by omega) (by decide) _).trans h.2,
        reg_setReg_self _ _ _⟩
  obtain ⟨clearOut, ha⟩ := outReset
  obtain ⟨setDef, hs⟩ := farFlag (n := n) B 8 1 (free8 n) (by decide)
  refine ⟨.seq orbit (.seq winner (.ifZ (rWinNone n) (.seq jump setDef) (.seq clearDef clearOut))), ?_⟩
  rintro W M a s hinv ⟨hb, hrep, hphase, he, hnear⟩
  let t := codeTab (n + 1) a.e
  have hv : t.Valid := codeTab_valid _ _ hrep.hq0
  have hfar := far_of_not_near hrep.hI hrep.hN he hnear
  have hl := lookback_of_inv hv hrep.hI hphase hfar
  obtain ⟨s₁, ⟨hrep₁, hd₁⟩, he₁⟩ := ho W M a s hinv ⟨hrep, hl⟩
  have hi₁ := rm_exec_inv he₁ hinv
  obtain ⟨s₂, ⟨hrep₂, hd₂, hout⟩, he₂⟩ := hw W M a s₁ hi₁ ⟨hb, hrep₁, he, hnear, hd₁⟩
  have hi₂ := rm_exec_inv he₂ hi₁
  rcases hout with ⟨hflag, hnone⟩ | ⟨hflag, w, hhead, hloc, hwin⟩
  · obtain ⟨u, ⟨hu, hkeep⟩, hdu⟩ := hd W M a s₂ hi₂ hrep₂
    obtain ⟨v, ⟨hdef, hbit⟩, hav⟩ := ha W M a u (rm_exec_inv hdu hi₂) ⟨hu, hkeep⟩
    have hnflag : 0 < s₂.reg (rWinNone n) := by rw [hflag]; exact Nat.zero_lt_one
    exact ⟨v, Or.inl ⟨hdef, hbit, CheckpointOutcome.stuck he hnear hnone⟩,
      RMExec.seq he₁ (RMExec.seq he₂ (RMExec.ifZ_nz hnflag (RMExec.seq hdu hav)))⟩
  · let a' : FarJumpInput n := ⟨s₂, a, w⟩
    have hp : FarJumpPre B W M a' := ⟨hrep₂, hb.1, hb.radix_le, farScale hb, hphase, he, hnear,
      hwin, hhead, hloc, hd₂⟩
    obtain ⟨u, hr, he₃⟩ := hj W M a' s₂ hi₂ ⟨rfl, hp⟩
    let st := a.st.jump (B * M) t w
    obtain ⟨v, ⟨hrepv, hdef⟩, hev⟩ := hs W M ⟨st, a.e, a.Z⟩ u (rm_exec_inv he₃ hi₂) hr
    exact ⟨v, Or.inr ⟨hdef, st, CheckpointOutcome.jump he hnear w hwin, hrepv⟩,
      RMExec.seq he₁ (RMExec.seq he₂ (RMExec.ifZ_z hflag (RMExec.seq he₃ hev)))⟩


end Agafonov.Holzer.Alg
