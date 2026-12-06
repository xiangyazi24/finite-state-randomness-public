module
public import Agafonov.Holzer.UnaryAlgStepA
public import Agafonov.Holzer.UnaryGafRegExec
@[expose] public section

/-!
# Signed affine passes on slots as register programs (Theorem 17, register layer)

`RT.aff2` and `RT.aff1` run an affine pass on one or two slots.  The coefficients are staged in
the registers `rA1P .. rC0M` (positive and negative parts); the pass leaves the low part `X`
of `F = (p1 - m1) x1 + (p2 - m2) x2 + (c0P - c0M)` in slot `j1` (write mode) and the carry in
the scratch registers `Lr n 5`, `Lr n 11` with `X + (C - K) * B ^ w = F`.
-/


namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Finset Aff

local notation "upd" => Function.update

abbrev rA1P (n : ℕ) : Fin (Rn n) := rg n 33
abbrev rA1M (n : ℕ) : Fin (Rn n) := rg n 34
abbrev rA2P (n : ℕ) : Fin (Rn n) := rg n 35
abbrev rA2M (n : ℕ) : Fin (Rn n) := rg n 36
abbrev rC0P (n : ℕ) : Fin (Rn n) := rg n 37
abbrev rC0M (n : ℕ) : Fin (Rn n) := rg n 38

theorem Lr_eq_rg (n : ℕ) (i : Fin 12) (k : ℕ) (hk : k < 80 + 8 * (n + 1)) :
    Lr n i = rg n k ↔ 40 + i.val = k := by
  have hi := i.isLt
  rw [Lr_def]
  exact rg_eq_iff (by omega) hk

theorem rg_eq_Lr (n : ℕ) (i : Fin 12) (k : ℕ) (hk : k < 80 + 8 * (n + 1)) :
    rg n k = Lr n i ↔ k = 40 + i.val := by
  rw [eq_comm, Lr_eq_rg n i k hk]
  omega

theorem plain_rWd (n : ℕ) : (registerEnv n).Plain (rWd n) := envR_plain (by omega) (Or.inl (by omega))
theorem plain_rA1P (n : ℕ) : (registerEnv n).Plain (rA1P n) := envR_plain (by omega) (Or.inr (by omega))
theorem plain_rA1M (n : ℕ) : (registerEnv n).Plain (rA1M n) := envR_plain (by omega) (Or.inr (by omega))
theorem plain_rA2P (n : ℕ) : (registerEnv n).Plain (rA2P n) := envR_plain (by omega) (Or.inr (by omega))
theorem plain_rA2M (n : ℕ) : (registerEnv n).Plain (rA2M n) := envR_plain (by omega) (Or.inr (by omega))
theorem plain_rC0P (n : ℕ) : (registerEnv n).Plain (rC0P n) := envR_plain (by omega) (Or.inr (by omega))
theorem plain_rC0M (n : ℕ) : (registerEnv n).Plain (rC0M n) := envR_plain (by omega) (Or.inr (by omega))

theorem ne_Lr_rWd (n : ℕ) (i : Fin 12) : rWd n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rA1P (n : ℕ) (i : Fin 12) : rA1P n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rA1M (n : ℕ) (i : Fin 12) : rA1M n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rA2P (n : ℕ) (i : Fin 12) : rA2P n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rA2M (n : ℕ) (i : Fin 12) : rA2M n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rC0P (n : ℕ) (i : Fin 12) : rC0P n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)
theorem ne_Lr_rC0M (n : ℕ) (i : Fin 12) : rC0M n ≠ Lr n i := by
  have hi := i.isLt
  rw [Lr_def]; exact rg_ne (by omega) (by omega) (by omega)

theorem ne_pos_rWd (n : ℕ) : rWd n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)
theorem ne_pos_rA1P (n : ℕ) : rA1P n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)
theorem ne_pos_rA1M (n : ℕ) : rA1M n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)
theorem ne_pos_rA2P (n : ℕ) : rA2P n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)
theorem ne_pos_rA2M (n : ℕ) : rA2M n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)
theorem ne_pos_rC0P (n : ℕ) : rC0P n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)
theorem ne_pos_rC0M (n : ℕ) : rC0M n ≠ rPos n := rg_ne (by omega) (by omega) (by omega)

theorem envR_D (n : ℕ) : (registerEnv n).D = 12 := rfl

/-- The sum of the staged coefficients, the constant `K` of the pass. -/
def Ksum2 (n : ℕ) : Ex (Rn n) :=
  .add (.add (.add (.add (.add (.reg (rA1P n)) (.reg (rA1M n))) (.reg (rA2P n)))
    (.reg (rA2M n))) (.reg (rC0P n))) (.reg (rC0M n))

/-- Set up the scratch registers of a two-slot pass. -/
def setL2 (n : ℕ) : List (Fin (Rn n) × Ex (Rn n)) :=
  [(Lr n 0, .reg (rWd n)), (Lr n 2, .const 0), (Lr n 7, .reg (rA1P n)),
    (Lr n 8, .reg (rA1M n)), (Lr n 9, .reg (rA2P n)), (Lr n 10, .reg (rA2M n)),
    (Lr n 11, Ksum2 n), (Lr n 5, .reg (Lr n 11)),
    (Lr n 5, .add (.reg (Lr n 5)) (.reg (rC0P n))),
    (Lr n 5, .sub (.reg (Lr n 5)) (.reg (rC0M n)))]

theorem asgGood_setL2 (n : ℕ) : AsgGood (registerEnv n) (setL2 n) := by
  intro p hp
  simp only [setL2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨?_, ?_, (plain_Lr n _).1, (plain_Lr n _).2.1, (plain_Lr n _).2.2⟩ <;>
  simp [Env.RegsOk, Ex.regs, Ex.dep, Ksum2, plain_rWd, plain_rA1P, plain_rA1M, plain_rA2P,
    plain_rA2M, plain_rC0P, plain_rC0M, plain_Lr, envR_D]

theorem setL2_eval (n : ℕ) (ρ : Fin (Rn n) → ℕ) :
    asgRun (setL2 n) ρ (Lr n 0) = ρ (rWd n) ∧ asgRun (setL2 n) ρ (Lr n 2) = 0 ∧
    asgRun (setL2 n) ρ (Lr n 7) = ρ (rA1P n) ∧ asgRun (setL2 n) ρ (Lr n 8) = ρ (rA1M n) ∧
    asgRun (setL2 n) ρ (Lr n 9) = ρ (rA2P n) ∧ asgRun (setL2 n) ρ (Lr n 10) = ρ (rA2M n) ∧
    asgRun (setL2 n) ρ (Lr n 11) = ρ (rA1P n) + ρ (rA1M n) + ρ (rA2P n) + ρ (rA2M n) +
      ρ (rC0P n) + ρ (rC0M n) ∧
    asgRun (setL2 n) ρ (Lr n 5) = ρ (rA1P n) + ρ (rA1M n) + ρ (rA2P n) + ρ (rA2M n) +
      ρ (rC0P n) + ρ (rC0M n) + ρ (rC0P n) - ρ (rC0M n) ∧
    ∀ r, (∀ i, r ≠ Lr n i) → asgRun (setL2 n) ρ r = ρ r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro r hr
       simp [setL2, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval, hr 0, hr 2, hr 5,
         hr 7, hr 8, hr 9, hr 10, hr 11])
    | simp (disch := omega) [setL2, asgRun_cons, asgRun_nil, Function.update_apply, Ex.eval, Ksum2,
        rg_eq_Lr]

end Agafonov.Holzer.Alg
