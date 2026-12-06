module
public import Agafonov.Holzer.UnaryRMAsg
public import Agafonov.Holzer.UnaryRMHoare
@[expose] public section

/-!
# Existential register programs (Theorem 17, register layer)

`RT B P Q` is a Hoare triple with a ghost variable `a`: some command `c` (chosen once, before
the ghost variable, the caps `W`, `M` and the state) executes from every capped state satisfying
`P W M a` to a state satisfying `Q W M a`.  Quantifying the caps inside makes the program
independent of them.  The combinators below build such programs compositionally, so the final
programs never have to be written out explicitly.
-/

namespace Agafonov.Holzer

variable {R S : ℕ} {α : Type}

/-- Some command takes every capped `P W M a`-state to some `Q W M a`-state. -/
def RT (B : ℕ) (P Q : ℕ → ℕ → α → RMState R S → Prop) : Prop :=
  ∃ c : RMCmd R S, ∀ W M a s, RMInv B W M s → P W M a s →
    ∃ s', Q W M a s' ∧ RMExec B W M c s s'

namespace RT

variable {B : ℕ} {P P2 Q Q2 T : ℕ → ℕ → α → RMState R S → Prop}

theorem mono (h : RT B P Q) (hP : ∀ W M a s, RMInv B W M s → P2 W M a s → P W M a s)
    (hQ : ∀ W M a s, RMInv B W M s → Q W M a s → Q2 W M a s) : RT B P2 Q2 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun W M a s hs hp => ?_⟩
  obtain ⟨s', hq, he⟩ := hc W M a s hs (hP W M a s hs hp)
  exact ⟨s', hQ W M a s' (rm_exec_inv he hs) hq, he⟩

theorem skip : RT B P P :=
  ⟨.skip, fun _ _ _ s _ hp => ⟨s, hp, RMExec.skip s⟩⟩

theorem seq (h1 : RT B P Q) (h2 : RT B Q T) : RT B P T := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨.seq c1 c2, fun W M a s hs hp => ?_⟩
  obtain ⟨s1, hq1, he1⟩ := hc1 W M a s hs hp
  obtain ⟨s2, hq2, he2⟩ := hc2 W M a s1 (rm_exec_inv he1 hs) hq1
  exact ⟨s2, hq2, RMExec.seq he1 he2⟩

/-- A single command with a state function. -/
theorem ofFun (c : RMCmd R S) (f : ℕ → ℕ → α → RMState R S → RMState R S)
    (hexec : ∀ W M a s, RMInv B W M s → P W M a s → RMExec B W M c s (f W M a s))
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a (f W M a s)) : RT B P Q :=
  ⟨c, fun W M a s hs hp => ⟨f W M a s, hQ W M a s hs hp, hexec W M a s hs hp⟩⟩

/-- A register-only run with a function describing the result. -/
theorem ofRun (c : RMCmd R S) (f : ℕ → ℕ → α → (Fin R → ℕ) → (Fin R → ℕ))
    (h : ∀ W M a s, RMInv B W M s → P W M a s → registerRun B W M c s.reg (f W M a s.reg))
    (hQ : ∀ W M a s, RMInv B W M s → P W M a s → Q W M a ⟨f W M a s.reg, s.slot⟩) :
    RT B P Q :=
  ofFun c (fun W M a s => ⟨f W M a s.reg, s.slot⟩)
    (fun W M a s hs hp => h W M a s hs hp s.slot) hQ

theorem ifZ (r : Fin R) (h1 : RT B (fun W M a s => P W M a s ∧ s.reg r = 0) Q)
    (h2 : RT B (fun W M a s => P W M a s ∧ 0 < s.reg r) Q) : RT B P Q := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨.ifZ r c1 c2, fun W M a s hs hp => ?_⟩
  by_cases hz : s.reg r = 0
  · obtain ⟨s', hq, he⟩ := hc1 W M a s hs ⟨hp, hz⟩
    exact ⟨s', hq, RMExec.ifZ_z hz he⟩
  · obtain ⟨s', hq, he⟩ := hc2 W M a s hs ⟨hp, Nat.pos_of_ne_zero hz⟩
    exact ⟨s', hq, RMExec.ifZ_nz (Nat.pos_of_ne_zero hz) he⟩

theorem ifSlot (j : Fin S) (h0 : RT B (fun W M a s => P W M a s ∧ s.slot j = 0) Q)
    (hN : RT B (fun W M a s => P W M a s ∧ s.slot j = B * M) Q)
    (hm : RT B (fun W M a s => P W M a s ∧ s.slot j ≠ 0 ∧ s.slot j ≠ B * M) Q) :
    RT B P Q := by
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨cN, hcN⟩ := hN
  obtain ⟨cm, hcm⟩ := hm
  refine ⟨.ifSlot j c0 cN cm, fun W M a s hs hp => ?_⟩
  by_cases h1 : s.slot j = 0
  · obtain ⟨s', hq, he⟩ := hc0 W M a s hs ⟨hp, h1⟩
    exact ⟨s', hq, RMExec.ifSlot_0 h1 he⟩
  · by_cases h2 : s.slot j = B * M
    · obtain ⟨s', hq, he⟩ := hcN W M a s hs ⟨hp, h2⟩
      exact ⟨s', hq, RMExec.ifSlot_N h2 he⟩
    · obtain ⟨s', hq, he⟩ := hcm W M a s hs ⟨hp, h1, h2⟩
      exact ⟨s', hq, RMExec.ifSlot_m h1 h2 he⟩

/-- The while rule; the measure is tracked by a ghost number. -/
theorem whileNZ (r : Fin R) (I : ℕ → ℕ → α → RMState R S → Prop)
    (μ : ℕ → ℕ → α → RMState R S → ℕ)
    (body : RT (α := α × ℕ) B
      (fun W M p s => I W M p.1 s ∧ 0 < s.reg r ∧ μ W M p.1 s = p.2)
      (fun W M p s' => I W M p.1 s' ∧ μ W M p.1 s' < p.2)) :
    RT B I (fun W M a s' => I W M a s' ∧ s'.reg r = 0) := by
  obtain ⟨c, hc⟩ := body
  refine ⟨.whileNZ r c, fun W M a s hs hI => ?_⟩
  have key : ∀ m : ℕ, ∀ s : RMState R S, RMInv B W M s → I W M a s → μ W M a s = m →
      ∃ s', (I W M a s' ∧ s'.reg r = 0) ∧ RMExec B W M (.whileNZ r c) s s' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hs hI hm
      by_cases hz : s.reg r = 0
      · exact ⟨s, ⟨hI, hz⟩, RMExec.whileNZ_done hz⟩
      · obtain ⟨s1, ⟨hI1, hlt⟩, he⟩ := hc W M (a, m) s hs ⟨hI, Nat.pos_of_ne_zero hz, hm⟩
        obtain ⟨s2, hq, he2⟩ := ih (μ W M a s1) hlt s1 (rm_exec_inv he hs) hI1 rfl
        exact ⟨s2, hq, RMExec.whileNZ_step (Nat.pos_of_ne_zero hz) he he2⟩
  exact key _ s hs hI rfl

end RT

/-- `RMExec` is deterministic. -/
theorem RMExec.det {B W M : ℕ} (hBM : 0 < B * M) {c : RMCmd R S} {s s1 s2 : RMState R S}
    (h1 : RMExec B W M c s s1) (h2 : RMExec B W M c s s2) : s1 = s2 := by
  induction h1 generalizing s2 with
  | skip s => cases h2; rfl
  | seq _ _ ih1 ih2 =>
    cases h2 with
    | seq h1' h2' => exact ih2 (by rw [ih1 h1']; exact h2')
  | inc _ => cases h2; rfl
  | dec _ _ => cases h2; rfl
  | ifZ_z hz _ ih =>
    cases h2 with
    | ifZ_z _ h' => exact ih h'
    | ifZ_nz hp _ => omega
  | ifZ_nz hp _ ih =>
    cases h2 with
    | ifZ_z hz _ => omega
    | ifZ_nz _ h' => exact ih h'
  | whileNZ_done hz =>
    cases h2 with
    | whileNZ_done _ => rfl
    | whileNZ_step hp _ _ => omega
  | whileNZ_step hp _ _ ih1 ih2 =>
    cases h2 with
    | whileNZ_done hz => omega
    | whileNZ_step _ h1' h2' => exact ih2 (by rw [ih1 h1']; exact h2')
  | slotInc _ => cases h2; rfl
  | slotDec _ => cases h2; rfl
  | slotClr _ _ => cases h2; rfl
  | slotFill _ _ => cases h2; rfl
  | ifSlot_0 h0 _ ih =>
    cases h2 with
    | ifSlot_0 _ h' => exact ih h'
    | ifSlot_N hN _ => omega
    | ifSlot_m hm _ _ => exact absurd h0 hm
  | ifSlot_N hN _ ih =>
    cases h2 with
    | ifSlot_0 h0 _ => omega
    | ifSlot_N _ h' => exact ih h'
    | ifSlot_m _ hm _ => exact absurd hN hm
  | ifSlot_m h0 hN _ ih =>
    cases h2 with
    | ifSlot_0 h0' _ => exact absurd h0' h0
    | ifSlot_N hN' _ => exact absurd hN' hN
    | ifSlot_m _ _ h' => exact ih h'
  | popLow _ => cases h2; rfl
  | pushTop1 _ => cases h2; rfl

end Agafonov.Holzer
