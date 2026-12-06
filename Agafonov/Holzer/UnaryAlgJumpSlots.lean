module
public import Agafonov.Holzer.UnaryAlgJumpCoeffs
@[expose] public section

/-!
# In-place execution of exact slot jumps (Holzer, Theorem 17)

The coefficient block changes only scalar inputs to the affine pass. The division block then
writes its destination slot and leaves every other source slot available to later updates.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The winner divisor decomposition and the inverse required by the Hensel pass. -/
structure JumpDivisor (B : ℕ) (s : RMState (Rn n) n) : Prop where
  positive : 0 < s.reg (rDv n)
  product : B ^ s.reg (rSh n) * s.reg (rDv n) = s.reg (rJumpMag n)
  inverse : s.reg (rDv n) * s.reg (rYi n) % B = 1
  coprime : Nat.Coprime (s.reg (rDv n)) B

/-- Ghost data of a single exact slot update. -/
structure JumpSlotInput (n : ℕ) where
  coeff : JumpCoeffInput n
  target : ℕ

/-- The numerator staged for an exact slot update. -/
def JumpSlotInput.parts (a : JumpSlotInput n) (h : Fin (n + 1)) (l : JumpLayout) : JumpParts ℕ :=
  let ρ := a.coeff.entry.reg
  jumpParts l (ρ (rJumpMag n)) (ρ (rE n)) (ρ (rJumpOffset n))
    (jumpPositive ρ h) (jumpNegative ρ h)

/-- Conditions for the quotient update, on the original slot positions. -/
structure JumpSlotPre (B W M : ℕ) (h : Fin (n + 1)) (l : JumpLayout) (j : Fin n)
    (source : Option (Fin n)) (a : JumpSlotInput n) : Prop where
  base_bound : B ≤ a.coeff.Z
  modulus : M = B ^ (W - 1)
  width : a.coeff.entry.reg (rWd n) = W
  coeff_bound : JumpCoeffCap h a.coeff
  divisor : JumpDivisor B a.coeff.entry
  first : a.coeff.entry.slot j < B ^ W
  second : ∀ i ∈ source, a.coeff.entry.slot i < B ^ W
  target : a.target < B ^ W
  numerator : (a.parts h l).eval (B ^ W) (a.coeff.entry.slot j)
    (source.elim 0 a.coeff.entry.slot) = ((a.coeff.entry.reg (rJumpMag n) * a.target : ℕ) : ℤ)
  single : source = none → (a.parts h l).secondPlus = 0 ∧ (a.parts h l).secondMinus = 0

/-- Scalar registers modified while replacing a slot by its exact jump target. -/
def JumpSlotWrites (i : ℕ) : Prop := JumpCoeffWrites i ∨ DvT i

private def jumpDivision (W : ℕ) (a : JumpSlotInput n) (s : RMState (Rn n) n) : UsA n where
  s0 := s
  Z := a.coeff.Z
  w := W
  sh := s.reg (rSh n)
  dd := s.reg (rDv n)
  iv := s.reg (rYi n)
  q := a.target
  nP := s.reg (rNP n)
  nM := s.reg (rNM n)
  X := 0
  C := 0
  K := 0

private theorem jumpDivision_spec {B W M : ℕ} (hB : 2 ≤ B) {h : Fin (n + 1)}
    {l : JumpLayout} {j : Fin n} {source : Option (Fin n)} {a : JumpSlotInput n}
    (hp : JumpSlotPre B W M h l j source a)
    {s : RMState (Rn n) n}
    (hf : FrameT n W a.coeff.Z JumpCoeffWrites (fun _ => False) a.coeff.entry s) :
    UsK n B M (jumpDivision W a s) ∧ B ^ s.reg (rSh n) * s.reg (rDv n) = a.coeff.entry.reg (rJumpMag n) := by
  have hkeep (i : ℕ) (hi : i < 80) (hI : ¬ JumpCoeffWrites i) :=
    hf.reg i (rn_lt n hi) hI
  have hDv := hkeep 39 (by decide) (by unfold JumpCoeffWrites; omega)
  have hSh := hkeep 53 (by decide) (by unfold JumpCoeffWrites; omega)
  have hYi := hkeep 52 (by decide) (by unfold JumpCoeffWrites; omega)
  have hprod : B ^ s.reg (rSh n) * s.reg (rDv n) = a.coeff.entry.reg (rJumpMag n) := by
    rw [hSh, hDv]
    exact hp.divisor.product
  refine ⟨⟨hB, hp.base_bound, hp.modulus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl,
    hp.target, ?_⟩, hprod⟩
  · have hZ : 0 < a.coeff.Z := by have := hf.good.hZ; omega
    exact lt_of_lt_of_le hZ hf.good.zle
  · exact (hf.good.hb _ (smallReg_rg (i := 53) (by omega) (by decide) (by decide) (by decide))).trans
      hf.good.zle
  · exact hf.good.hb _ (smallReg_rg (i := 39) (by omega) (by decide) (by decide) (by decide))
  · exact hf.good.hb _ (smallReg_rg (i := 52) (by omega) (by decide) (by decide) (by decide))
  · show 0 < s.reg (rDv n)
    rw [hDv]
    exact hp.divisor.positive
  · show s.reg (rDv n) * s.reg (rYi n) % B = 1
    rw [hDv, hYi]
    exact hp.divisor.inverse
  · show Nat.Coprime (s.reg (rDv n)) B
    rw [hDv]
    exact hp.divisor.coprime
  · exact (hkeep 6 (by decide) (by unfold JumpCoeffWrites; omega)).trans hp.width
  · rw [show B ^ (jumpDivision W a s).sh * (jumpDivision W a s).dd =
        a.coeff.entry.reg (rJumpMag n) from hprod]
    change a.coeff.entry.reg (rJumpMag n) ≤ a.coeff.Z
    have hsq : a.coeff.scale ≤ a.coeff.scale ^ 2 :=
      Nat.le_self_pow (by omega : (2 : ℕ) ≠ 0) a.coeff.scale
    have hsz : a.coeff.scale ^ 2 ≤ a.coeff.Z := by have := hp.coeff_bound.fits; omega
    exact hp.coeff_bound.magnitude.trans (hsq.trans hsz)

private def jumpSlotDivPre (B M : ℕ) (j : Fin n) (source : Option (Fin n)) (a : UsA n) : Prop :=
  match source with
  | none => UsH1 n B M j a
  | some i => UsH2 n B M j i a

/-- Execute a single staged numerator by the exact one-slot or two-slot division block. -/
theorem jumpSlot (B : ℕ) (hB : 2 ≤ B) (h : Fin (n + 1)) (l : JumpLayout) (j : Fin n)
    (source : Option (Fin n)) (hne : j ∉ source) :
    RT B
      (fun W M (a : JumpSlotInput n) s => s = a.coeff.entry ∧ Good n W a.coeff.Z s.reg ∧
        JumpSlotPre B W M h l j source a)
      (fun W _ a s => FrameT n W a.coeff.Z JumpSlotWrites (fun i => i = j) a.coeff.entry s ∧
        s.slot j = a.target) := by
  obtain ⟨cc, hc⟩ := jumpCoefficients B h l
  have div : RT (α := UsA n) B
      (fun W M a s => jumpSlotDivPre B M j source a ∧ s = a.s0 ∧ Good n W a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z DvT (fun i => i = j) a.s0 s ∧ s.slot j = a.q) := by
    cases source with
    | none => exact us_exec1 B j
    | some i =>
      have hi : i ≠ j := by simpa using hne
      exact us_exec2 B j i hi.symm
  obtain ⟨cd, hd⟩ := div
  refine ⟨.seq cc cd, ?_⟩
  rintro W M a s hs ⟨rfl, hg, hp⟩
  obtain ⟨s', ⟨hf, hparts⟩, he⟩ := hc W M a.coeff a.coeff.entry hs ⟨rfl, hg, hp.coeff_bound⟩
  obtain ⟨hK, hprod⟩ := jumpDivision_spec hB hp hf
  let b := jumpDivision W a s'
  have hslots : s'.slot = a.coeff.entry.slot := funext fun i => hf.slot i (by simp)
  have hfirst : s'.slot j < B ^ W := by simpa only [hslots] using hp.first
  have hnum :
      affF n s'.reg (s'.slot j) (source.elim 0 s'.slot) +
        ((s'.reg (rNP n) : ℤ) - s'.reg (rNM n)) * (B : ℤ) ^ W =
          ((B ^ b.sh * b.dd * b.q : ℕ) : ℤ) := by
    have heval := JumpParts.inRegs_eval (c := a.parts h l) hparts (B ^ W)
      (s'.slot j) (source.elim 0 s'.slot)
    rw [Nat.cast_pow] at heval
    rw [heval, hslots]
    change (a.parts h l).eval (B ^ W) (a.coeff.entry.slot j) (source.elim 0 a.coeff.entry.slot) =
      ((B ^ s'.reg (rSh n) * s'.reg (rDv n) * a.target : ℕ) : ℤ)
    rw [hprod]
    exact hp.numerator
  have hdiv : jumpSlotDivPre B M j source b := by
    cases source with
    | none =>
      change UsH1 n B M j b
      obtain ⟨hP, hM⟩ := hp.single rfl
      have heP : s'.reg (rA2P n) = (a.parts h l).secondPlus := hparts 2
      have heM : s'.reg (rA2M n) = (a.parts h l).secondMinus := hparts 3
      exact ⟨hK, hfirst, heP.trans hP, heM.trans hM, hnum⟩
    | some i =>
      change UsH2 n B M j i b
      have hi := hp.second i (by simp)
      have hsecond : b.s0.slot i < B ^ b.w := by
        change s'.slot i < B ^ W
        rwa [hslots]
      exact ⟨hK, hfirst, hsecond, hnum⟩
  obtain ⟨s'', ⟨hfd, hq⟩, hed⟩ := hd W M b s' (rm_exec_inv he hs) ⟨hdiv, rfl, hf.good⟩
  refine ⟨s'', ⟨(hf.trans hfd).mono (fun _ h => h) (fun _ h => h.elim False.elim id), hq⟩,
    RMExec.seq he hed⟩


end Agafonov.Holzer.Alg
