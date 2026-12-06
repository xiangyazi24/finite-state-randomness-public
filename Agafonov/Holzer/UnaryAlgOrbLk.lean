module
public import Agafonov.Holzer.UnaryAlgOrd
public import Agafonov.Holzer.UnaryAlgChain
@[expose] public section

/-!
# Table lookup as a framed block (Theorem 17, orbit)

`lookReg` runs the lookup program on the registers alone: from the state register `rS` and the
view index `rV` it sets the defined flag, the destination and the moves of all heads.  The
frame lists the registers it may overwrite.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The ghost data of a lookup. -/
structure LkA (n : ℕ) where
  s0 : RMState (Rn n) n
  Z : ℕ

/-- The registers overwritten by a lookup. -/
def LkT (i : ℕ) : Prop :=
  i = 8 ∨ i = 9 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ (80 ≤ i ∧ (i - 80) % 8 = 0)

/-- The side conditions of a lookup. -/
def LkP (n Z : ℕ) (ρ : Fin (Rn n) → ℕ) : Prop :=
  0 < ρ (rQ n) ∧ 3 ^ (n + 1) ≤ Z ∧ 1 + 2 * (n + 1) ≤ Z ∧ 2 ^ ρ (rQ n) ≤ Z

theorem lookReg (B : ℕ) :
    RT (S := n) (α := LkA n) B
      (fun W _ a s => s = a.s0 ∧ Good n W a.Z s.reg ∧ LkP n a.Z s.reg)
      (fun W _ a s => FrameT n W a.Z LkT (fun _ => False) a.s0 s ∧
        s.reg = lkF (a.s0.reg, a.Z)) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hc := lookup_chain n B (S := n) (γ := LkA n) (fun a => (a.s0.reg, a.Z))
    (fun W _ a sl => (sl = a.s0.slot ∧ Good n W a.Z a.s0.reg) ∧ LkP n a.Z a.s0.reg)
  refine RT.mono hc (fun W M a s _ hp => ?_) (fun W M a s _ hq => ?_)
  · obtain ⟨rfl, hg, hl⟩ := hp
    have hb : ∀ i : ℕ, i < Rn n → i ≠ 6 → i ≠ 24 → ¬ (40 ≤ i ∧ i < 52) → a.s0.reg (rg n i) ≤ a.Z :=
      fun i hi hWd hPos hScratch => hg.hb _ (smallReg_rg hi hWd hPos hScratch)
    obtain ⟨hq, h1, h2, h3⟩ := hl
    exact ⟨rfl, hg.hc, hg.hZ, hq, hb 0 (by omega) (by omega) (by omega) (by omega),
      hb 7 (by omega) (by omega) (by omega) (by omega), hb 5 (by omega) (by omega) (by omega) (by omega),
      hb 4 (by omega) (by omega) (by omega) (by omega), h1, h2, h3, hg.hW, ⟨rfl, hg⟩, ⟨hq, h1, h2, h3⟩⟩
  · obtain ⟨hreg, hlk⟩ := hq
    obtain ⟨⟨hsl, hg⟩, hl⟩ := hlk.hX
    obtain ⟨hq, h1, h2, h3⟩ := hl
    have hbd : Bd n a.Z a.s0.reg := ⟨hg.hc, hg.hb⟩
    have hbd' := lkF_bd (a.s0.reg, a.Z) hg.hZ hbd h3
    have hfr : ∀ i, i < Rn n → ¬ LkT i → s.reg (rg n i) = a.s0.reg (rg n i) := by
      intro i hi h
      unfold LkT at h
      rw [hreg]
      exact lkF_frame (a.s0.reg, a.Z) hi (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    have hgood : Good n W a.Z s.reg := by
      rw [hreg]
      refine ⟨hbd'.1, hg.hZ, hg.hW, hbd'.2, ?_⟩
      have := hfr 29 (by omega) (by unfold LkT; omega)
      rw [hreg] at this
      rw [this]; exact hg.hf
    exact ⟨⟨hgood, hfr, fun j _ => by rw [hsl]⟩, hreg⟩

end Agafonov.Holzer.Alg
