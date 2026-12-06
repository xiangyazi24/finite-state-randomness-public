module
public import Agafonov.Holzer.UnaryAlgHens
@[expose] public section

/-!
# The Hensel division pass on the register machine (Theorem 17)

`hensCmd n B wr j`: stage the divisor `rDv`, its inverse mod `B` in `rYi`, the width `rWd`, and the
carry `0`, then run the Hensel digit pass on slot `j`.  `hens_exec` is the slot-level specification.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Finset Aff

local notation "upd" => Function.update

variable {n : ℕ}

/-- The divisor register. -/
abbrev rDv (n : ℕ) : Fin (Rn n) := rg n 39
/-- Its inverse modulo the radix. -/
abbrev rYi (n : ℕ) : Fin (Rn n) := rg n 52

theorem plain_rDv (n : ℕ) : (registerEnv n).Plain (rDv n) := envR_plain (by omega) (Or.inr (by omega))
theorem plain_rYi (n : ℕ) : (registerEnv n).Plain (rYi n) := envR_plain (by omega) (Or.inr (by omega))

theorem ne_Lr_rDv (n : ℕ) (i : Fin 12) : rDv n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rYi (n : ℕ) (i : Fin 12) : rYi n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)

/-- Staging of the Hensel pass. -/
def setHs (n : ℕ) : List (Fin (Rn n) × Ex (Rn n)) :=
  [(Lr n 0, .reg (rWd n)), (Lr n 7, .reg (rDv n)), (Lr n 8, .reg (rYi n)), (Lr n 5, .const 0)]

theorem asgGood_setHs (n : ℕ) : AsgGood (registerEnv n) (setHs n) := by
  intro p hp
  simp only [setHs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  refine ⟨?_, ?_, (plain_Lr n _).1, (plain_Lr n _).2.1, (plain_Lr n _).2.2⟩ <;>
  simp [Env.RegsOk, Ex.regs, Ex.dep, plain_rWd, plain_rDv, plain_rYi, envR_D]

theorem setHs_eval (n : ℕ) (ρ : Fin (Rn n) → ℕ) :
    asgRun (setHs n) ρ (Lr n 0) = ρ (rWd n) ∧ asgRun (setHs n) ρ (Lr n 7) = ρ (rDv n) ∧
    asgRun (setHs n) ρ (Lr n 8) = ρ (rYi n) ∧ asgRun (setHs n) ρ (Lr n 5) = 0 ∧
    ∀ r, (∀ i, r ≠ Lr n i) → asgRun (setHs n) ρ r = ρ r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro r hr
       simp [setHs, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval, hr 0, hr 5,
         hr 7, hr 8])
    | simp (disch := omega) [setHs, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval,
        rg_eq_Lr]

theorem setHs_ok (W : ℕ) (ρ : Fin (Rn n) → ℕ) (hreg : ∀ i, ρ i ≤ W) :
    asgOk W (setHs n) ρ := by
  have h1 := hreg (rWd n)
  have h2 := hreg (rDv n)
  have h3 := hreg (rYi n)
  refine asgOk_frame W _ ρ ?_ ?_ ?_
  · intro p hp
    simp only [setHs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro p hp r hr i
    simp only [setHs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Ex.regs] at hr
    · subst hr; exact ne_Lr_rWd n i
    · subst hr; exact ne_Lr_rDv n i
    · subst hr; exact ne_Lr_rYi n i
  · intro p hp
    simp only [setHs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Ex.ok] <;> assumption

/-- The command of a Hensel pass on slot `j`. -/
def hensCmd (n B : ℕ) (wr : Bool) (j : Fin n) : RMCmd (Rn n) n :=
  .seq (asgCmd (registerEnv n) (setHs n))
    (pass1 j (Lr n 0) (Lr n 1) (Lr n 3) (asgCmd (registerEnv n) (henselDigitAssignments (Lr n) B wr)))

theorem hens_exec (B W M : ℕ) (wr : Bool) (j : Fin n) (s : RMState (Rn n) n) {w : ℕ}
    (hcl : Ex.Clean (registerEnv n) 0 s.reg) (hreg : ∀ i, s.reg i ≤ W) (hB : 2 ≤ B) (hw : 0 < w)
    (hwd : s.reg (rWd n) = w) (hM : M = B ^ (w - 1)) (hx : s.slot j < B ^ w)
    (hD0 : 0 < s.reg (rDv n))
    (hcap : B * s.reg (rDv n) + B * s.reg (rYi n) + s.reg (rDv n) * B + 2 * B +
      s.reg (rDv n) + s.reg (rYi n) ≤ W) :
    ∃ s', RMExec B W M (hensCmd n B wr j) s s' ∧
      s'.reg (Lr n 5) =
        henC B (s.reg (rDv n)) (s.reg (rYi n)) (fun l => dg B (s.slot j) l) w ∧
      s'.reg (Lr n 5) < s.reg (rDv n) ∧
      s'.slot j = (if wr then ∑ l ∈ range w,
        henq B (s.reg (rDv n)) (s.reg (rYi n)) (fun l => dg B (s.slot j) l) l * B ^ l
        else s.slot j) ∧
      (∀ j', j' ≠ j → s'.slot j' = s.slot j') ∧ Ex.Clean (registerEnv n) 0 s'.reg ∧
      (∀ r, (∀ i, r ≠ Lr n i) → s'.reg r = s.reg r) := by
  obtain ⟨e0, e7, e8, e5, ef⟩ := setHs_eval n s.reg
  have hok := setHs_ok W s.reg hreg
  have m1 := asg_run (B := B) (W := W) (M := M) (S := n) (registerEnv n) (setHs n) s.reg
    (asgGood_setHs n) hcl hok
  have hcl0 : Ex.Clean (registerEnv n) 0 (asgRun (setHs n) s.reg) :=
    clean_of_register_frame (plain_Lr n) hcl ef
  obtain ⟨ρf, hIf, hC, hc0, hfr, hex⟩ := hPass1_exec (S := n) (M := M) (W := W)
    (registerEnv n) (Lr n) (plain_Lr n) (by rw [envR_D]; omega) B (s.reg (rDv n)) (s.reg (rYi n)) wr hB
    hcap (x := s.slot j) j hw hM hx (asgRun (setHs n) s.reg)
    ⟨hcl0, by rw [e5]; exact hD0, e7, e8⟩ e5 (by rw [e0, hwd]) s.slot rfl
  refine ⟨⟨ρf, upd s.slot j _⟩, RMExec.seq (m1 s.slot) hex, hC, hIf.2.1, ?_, ?_, hIf.1, ?_⟩
  · show upd s.slot j _ j = _
    rw [Function.update_self]
  · intro j' hj'
    show upd s.slot j _ j' = _
    rw [Function.update_of_ne hj']
  · intro r hr
    have hn : r ∉ ({Lr n 3, Lr n 5, Lr n 6} : Finset (Fin (Rn n))) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact hr 3 h
      · exact hr 5 h
      · exact hr 6 h
    show ρf r = s.reg r
    rw [hfr r hn (hr 0) (hr 1), ef r hr]

end Agafonov.Holzer.Alg
