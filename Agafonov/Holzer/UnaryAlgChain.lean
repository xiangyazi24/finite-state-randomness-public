module
public import Agafonov.Holzer.UnaryAlgKit
@[expose] public section

/-!
# Chaining stages with their own ghost records (Theorem 17, register layer)

A stage is an `RT` program whose ghost record `c` contains the state `st c` it starts in:
`P W M c ∧ s = st c ∧ Good` before, `FrameT … (st c) s ∧ Q` after.  `RT.chain` runs two stages in
sequence; the second ghost record is built from the first one and the intermediate state.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

theorem FrameT.trans {W Z : ℕ} {T1 T2 : ℕ → Prop} {J1 J2 : Fin n → Prop}
    {s0 s1 s2 : RMState (Rn n) n} (h1 : FrameT n W Z T1 J1 s0 s1) (h2 : FrameT n W Z T2 J2 s1 s2) :
    FrameT n W Z (fun i => T1 i ∨ T2 i) (fun j => J1 j ∨ J2 j) s0 s2 :=
  ⟨h2.good,
    fun i hi hn => (h2.reg i hi (fun h => hn (Or.inr h))).trans (h1.reg i hi (fun h => hn (Or.inl h))),
    fun j hj => (h2.slot j (fun h => hj (Or.inr h))).trans (h1.slot j (fun h => hj (Or.inl h)))⟩

/-- Two stages in sequence. -/
theorem RT.chain {γ₁ γ₂ : Type} {B : ℕ} (st1 : γ₁ → RMState (Rn n) n) (Z1 : γ₁ → ℕ)
    (st2 : γ₂ → RMState (Rn n) n) (Z2 : γ₂ → ℕ) (g : γ₁ → RMState (Rn n) n → γ₂)
    (hg : ∀ c s, st2 (g c s) = s) (hZ : ∀ c s, Z2 (g c s) = Z1 c)
    {T1 T2 : ℕ → Prop} {J1 J2 : Fin n → Prop}
    {P1 : ℕ → ℕ → γ₁ → Prop} {P2 : ℕ → ℕ → γ₂ → Prop}
    {Q1 : ℕ → ℕ → γ₁ → RMState (Rn n) n → Prop} {Q2 : ℕ → ℕ → γ₂ → RMState (Rn n) n → Prop}
    {Q : ℕ → ℕ → γ₁ → RMState (Rn n) n → Prop}
    (h1 : RT B (fun W M c s => P1 W M c ∧ s = st1 c ∧ Good n W (Z1 c) s.reg)
      (fun W M c s => FrameT n W (Z1 c) T1 J1 (st1 c) s ∧ Q1 W M c s))
    (h2 : RT B (fun W M c s => P2 W M c ∧ s = st2 c ∧ Good n W (Z2 c) s.reg)
      (fun W M c s => FrameT n W (Z2 c) T2 J2 (st2 c) s ∧ Q2 W M c s))
    (hl : ∀ W M c s, P1 W M c → FrameT n W (Z1 c) T1 J1 (st1 c) s → Q1 W M c s →
      P2 W M (g c s))
    (hQ : ∀ W M c s s2, P1 W M c → FrameT n W (Z1 c) T1 J1 (st1 c) s → Q1 W M c s →
      Q2 W M (g c s) s2 → Q W M c s2) :
    RT B (fun W M c s => P1 W M c ∧ s = st1 c ∧ Good n W (Z1 c) s.reg)
      (fun W M c s => FrameT n W (Z1 c) (fun i => T1 i ∨ T2 i) (fun j => J1 j ∨ J2 j) (st1 c) s ∧
        Q W M c s) := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨.seq c1 c2, fun W M c s hs hp => ?_⟩
  obtain ⟨s1, ⟨hf1, hq1⟩, he1⟩ := hc1 W M c s hs hp
  have hi1 := rm_exec_inv he1 hs
  obtain ⟨s2, ⟨hf2, hq2⟩, he2⟩ := hc2 W M (g c s1) s1 hi1
    ⟨hl W M c s1 hp.1 hf1 hq1, (hg c s1).symm, by rw [hZ]; exact hf1.good⟩
  rw [hZ, hg] at hf2
  exact ⟨s2, ⟨hf1.trans hf2, hQ W M c s1 s2 hp.1 hf1 hq1 hq2⟩, RMExec.seq he1 he2⟩

end Agafonov.Holzer.Alg
