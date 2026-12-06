module
public import Agafonov.Holzer.UnaryAlgFinSpec
public import Agafonov.Holzer.UnaryAlgLoopTotal
public import Agafonov.Holzer.UnaryAlgRep
@[expose] public section

/-!
# The register loop for a halting decoded table

For Holzer's Theorem 17, a uniform implementation of one simulation round
can be iterated with `whileNZ`. The guard is `rDef`, and the output is
`rAccept`. Termination uses the remaining simulated time to a blocking
configuration, which can have either final bit.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

/-- The numeric conditions for simulating an inner code in Holzer's
Theorem 17. The cutoff bounds the represented code at the supplied width. -/
def LoopBounds (n B W M e Z : ℕ) : Prop :=
  M = B ^ (W - 1) ∧ Odd e ∧ initCutoff n B e ≤ W ∧ Z = (initScale n B * e) ^ 2

/-- The contract for one register round in the simulation of Holzer's
Theorem 17. Continuing outcomes update the represented state and leave the
guard equal to one. Terminal outcomes clear the guard and set the output bit. -/
def RoundBlockSpec (n B : ℕ) : Prop :=
  RT (α := Gh n) B
    (fun W M a s => LoopBounds n B W M a.e a.Z ∧
      Rep n W a.Z a.e (B * M) a.st s ∧ s.reg (rDef n) = 1)
    (fun W M a s => ∃ r, RoundOutcome (B * M) (codeTab (n + 1) a.e) a.st r ∧
      match r with
      | .cont st => Rep n W a.Z a.e (B * M) st s ∧ s.reg (rDef n) = 1
      | .acc => s.reg (rDef n) = 0 ∧ s.reg (rAccept n) = 1
      | .rej => s.reg (rDef n) = 0 ∧ s.reg (rAccept n) = 0)

/-- The uniform round command can run inside a single `whileNZ` on every
represented, reachable state of a table that halts on the current tape
(Holzer, 2002, Theorem 17). -/
theorem whileNZ_of_round {n B : ℕ} (hRound : RoundBlockSpec n B) :
    ∃ c : RMCmd (Rn n) n, ∀ W M (a : Gh n) (s : RMState (Rn n) n) j,
      RMInv B W M s → LoopBounds n B W M a.e a.Z →
      Rep n W a.Z a.e (B * M) a.st s → s.reg (rDef n) = 1 →
      Reach (B * M) (codeTab (n + 1) a.e) a.st j →
      (AccTab (B * M) (codeTab (n + 1) a.e) ∨ BlocksNon (B * M) (codeTab (n + 1) a.e)) →
      ∃ s', RMExec B W M (.whileNZ (rDef n) c) s s' ∧
        s'.reg (rDef n) = 0 ∧ MainLoopExit n B M a.e s' := by
  obtain ⟨c, hc⟩ := hRound
  refine ⟨c, ?_⟩
  intro W M a s j hs hBounds hRep hRun hReach hTotal
  let t := codeTab (n + 1) a.e
  have hv : t.Valid := valid_of_tabOk (codeTab_ok_of_pos (n + 1) a.e hRep.hq0)
  obtain ⟨τ, cb, hblock, hstop⟩ :
      ∃ τ cb, runS (B * M) t (0, fun _ => 1) τ = some cb ∧ stepS (B * M) t cb = none := by
    rcases hTotal with ⟨τ, cb, hr, hstop, _⟩ | ⟨τ, cb, hr, hstop, _⟩
    · exact ⟨τ, cb, hr, hstop⟩
    · exact ⟨τ, cb, hr, hstop⟩
  have run (d : ℕ) : ∀ (st : St n) (x : RMState (Rn n) n) (i : ℕ),
      τ - i = d → RMInv B W M x → Rep n W a.Z a.e (B * M) st x →
      x.reg (rDef n) = 1 → Reach (B * M) t st i →
      ∃ y, RMExec B W M (.whileNZ (rDef n) c) x y ∧ y.reg (rDef n) = 0 ∧
        y.reg (rAccept n) = (if t.fin cb.1 then 0 else 1) := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro st x i hi hx hrep hguard hr
      have hpos : 0 < x.reg (rDef n) := by rw [hguard]; omega
      obtain ⟨y, ⟨r, hrd, hflags⟩, he⟩ := hc W M ⟨st, a.e, a.Z⟩ x hx ⟨hBounds, hrep, hguard⟩
      rcases rd_descent_of_halt hv hrep.hN hblock hstop hrep.hI hr hrd with hterm | hcont
      · subst r
        have hbits : y.reg (rDef n) = 0 ∧
            y.reg (rAccept n) = (if t.fin cb.1 then 0 else 1) := by
          by_cases hf : t.fin cb.1 = true <;> simpa [hf] using hflags
        exact ⟨y, RMExec.whileNZ_step hpos he (RMExec.whileNZ_done hbits.1), hbits.1, hbits.2⟩
      · obtain ⟨st', i', rfl, _, hr', hlt, hle⟩ := hcont
        have hsmall : τ - i' < d := by omega
        obtain ⟨z, he', hz, hbit⟩ := ih (τ - i') hsmall st' y i' rfl
          (rm_exec_inv he hx) hflags.1 hflags.2 hr'
        exact ⟨z, RMExec.whileNZ_step hpos he he', hz, hbit⟩
  obtain ⟨s', he, hz, hbit⟩ := run (τ - j) a.st s j rfl hs hRep hRun hReach
  refine ⟨s', he, hz, ?_⟩
  change s'.reg (rAccept n) ≤ 1 ∧ (s'.reg (rAccept n) = 1 ↔ BlocksNon (B * M) t)
  rw [hbit]
  by_cases hf : t.fin cb.1 = true
  · rw [ite_eq_left hf]
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · exact fun h => (Nat.zero_ne_one h).elim
    · intro h
      exact (accTab_not_blocks (B * M) t ⟨⟨τ, cb, hblock, hstop, hf⟩, h⟩).elim
  · rw [ite_eq_right hf]
    have hfalse : t.fin cb.1 = false := by
      cases hval : t.fin cb.1 with
      | false => rfl
      | true => exact (hf hval).elim
    exact ⟨le_rfl, ⟨fun _ => ⟨τ, cb, hblock, hstop, hfalse⟩, fun _ => rfl⟩⟩

/-- Initialize the loop guard and run the `whileNZ` of Holzer's Theorem 17.
The two input parameters are the decoded code and the small-register bound.
The represented code can be any code satisfying the representation and
halting premises. -/
theorem run_total_loop_of_round {n B : ℕ} (hRound : RoundBlockSpec n B) :
    RT (α := ℕ × ℕ) B
      (fun W M a s => LoopBounds n B W M a.1 a.2 ∧ Rep n W a.2 a.1 (B * M) (initSt n) s ∧
        (AccTab (B * M) (codeTab (n + 1) a.1) ∨ BlocksNon (B * M) (codeTab (n + 1) a.1)))
      (fun _ M a s => MainLoopExit n B M a.1 s) := by
  have hFree : Free n 8 := by unfold Free Rn; omega
  have hInit : RT (α := ℕ × ℕ) B
      (fun W M a s => LoopBounds n B W M a.1 a.2 ∧ Rep n W a.2 a.1 (B * M) (initSt n) s ∧
        (AccTab (B * M) (codeTab (n + 1) a.1) ∨ BlocksNon (B * M) (codeTab (n + 1) a.1)))
      (fun W M a s => (LoopBounds n B W M a.1 a.2 ∧ Rep n W a.2 a.1 (B * M) (initSt n) s ∧
        (AccTab (B * M) (codeTab (n + 1) a.1) ∨ BlocksNon (B * M) (codeTab (n + 1) a.1))) ∧
        s.reg (rDef n) = 1) := by
    refine RT.setC (Zf := Prod.snd) (rDef n) 1 hFree.plain ?_ ?_
    · intro W M a s _ h
      exact ⟨h.2.1.good, (show 1 ≤ 4 by omega).trans h.2.1.zle⟩
    · intro W M a s _ h
      refine ⟨⟨h.1, h.2.1.upd hFree ((show 1 ≤ 4 by omega).trans h.2.1.zle), h.2.2⟩, ?_⟩
      simp only [RMState.setReg, Function.update_self]
  obtain ⟨c, hc⟩ := whileNZ_of_round hRound
  refine RT.seq hInit ⟨.whileNZ (rDef n) c, ?_⟩
  intro W M a s hs h
  obtain ⟨s', he, _, hExit⟩ := hc W M ⟨initSt n, a.1, a.2⟩ s 0 hs
    h.1.1 h.1.2.1 h.2 (initSt_reach (B * M) (codeTab (n + 1) a.1)) h.1.2.2
  exact ⟨s', hExit, he⟩


end Agafonov.Holzer.Alg
