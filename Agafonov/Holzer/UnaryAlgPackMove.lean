module
public import Agafonov.Holzer.UnaryAlgFieldPack
@[expose] public section

/-!
# Packing the move fields of a search transition

In the code for Holzer's Theorem 17 each head occupies two bits. A fixed
sequence of assignments combines all the decoded move registers, starting
with the most significant head. The other registers and slots are preserved.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n : ℕ}

def moveFieldE (n i : ℕ) : Ex (Rn n) :=
  .add (.reg (rMv n i)) (.mul (.const 4) (.reg (packDigit n)))

def writeMoves (n i : ℕ) : ℕ → RMCmd (Rn n) n
  | 0 => clearRegister (packDigit n)
  | m + 1 => .seq (writeMoves n (i + 1) m)
      (assign (registerEnv n) (packDigit n) (moveFieldE n i))

private theorem packed_move_run {B W M : ℕ} (ρ : Fin (Rn n) → ℕ)
    (hc : Ex.Clean (registerEnv n) 0 ρ) (hW : 4 ≤ W) (hdig : ∀ j, j ≤ n → ρ (rMv n j) < 4)
    (hcap : 2 ^ ((n + 1) * 2) ≤ W) (i m : ℕ) (hm : i + m ≤ n + 1) :
    registerRun B W M (writeMoves n i m) ρ
      (Function.update ρ (packDigit n) (fieldPack 2 m (fun j => ρ (rMv n (i + j))))) := by
  induction m generalizing i with
  | zero => exact clrR_run _ _
  | succ m ih =>
    let u := fieldPack 2 m (fun j => ρ (rMv n ((i + 1) + j)))
    let σ := Function.update ρ (packDigit n) u
    have hrun : registerRun B W M (writeMoves n (i + 1) m) ρ σ := ih _ (by omega)
    have hne : rMv n i ≠ packDigit n := rg_ne (by omega) (by omega) (by omega)
    have hmv : σ (rMv n i) = ρ (rMv n i) := Function.update_of_ne hne _ _
    have hout : σ (packDigit n) = u := Function.update_self ..
    have hrec : fieldPack 2 (m + 1) (fun j => ρ (rMv n (i + j))) = ρ (rMv n i) + 4 * u := by
      simp only [fieldPack, Nat.add_zero, Nat.reducePow, u, Nat.add_assoc, Nat.add_comm 1]
    have hbound := fieldPack_lt 2 (m + 1) (fun j => ρ (rMv n (i + j)))
      (fun j hj => hdig _ (by omega))
    rw [hrec] at hbound
    have htop : 2 ^ ((m + 1) * 2) ≤ W :=
      (Nat.pow_le_pow_right (by decide) (by omega : (m + 1) * 2 ≤ (n + 1) * 2)).trans hcap
    have hp : (registerEnv n).Plain (packDigit n) := plain_ge (by omega) (by omega)
    have hr : (registerEnv n).RegsOk (moveFieldE n i) := by
      intro r h
      simp only [moveFieldE, Ex.regs, List.mem_append, List.mem_singleton,
        List.not_mem_nil, false_or] at h
      rcases h with rfl | rfl
      · exact plain_arr (c := 0) (by omega) (by omega)
      · exact hp
    have hsafe : Ex.ok W σ (moveFieldE n i) := by
      change σ (rMv n i) ≤ W ∧ (4 ≤ W ∧ σ (packDigit n) ≤ W ∧ 4 * σ (packDigit n) ≤ W) ∧
        σ (rMv n i) + 4 * σ (packDigit n) ≤ W
      rw [hmv, hout]
      omega
    have ha := assign_run (B := B) (M := M) (S := n) (registerEnv n) (packDigit n) (moveFieldE n i)
      σ hr hsafe (clean_updP hc hp u) (by change 5 ≤ 12; omega) hp.1
    have hv : Ex.eval σ (moveFieldE n i) = ρ (rMv n i) + 4 * u := by
      change σ (rMv n i) + 4 * σ (packDigit n) = _
      rw [hmv, hout]
    rw [hv] at ha
    simpa only [writeMoves, σ, Function.update_idem, hrec] using registerRun.seq hrun ha

/-- The command writes the base-four move field for all heads. -/
theorem writeMoves_run {B W M : ℕ} (ρ : Fin (Rn n) → ℕ) (hc : Ex.Clean (registerEnv n) 0 ρ)
    (hcap : 2 ^ ((n + 1) * 2) ≤ W) (m : Fin (n + 1) → Fin 3)
    (hread : ∀ j : Fin (n + 1), ρ (rMv n j.val) = (m j).val) :
    registerRun B W M (writeMoves n 0 (n + 1)) ρ (Function.update ρ (packDigit n) (movePack m)) := by
  have hW : 4 ≤ W := (show 2 ^ 2 ≤ 2 ^ ((n + 1) * 2) from
    Nat.pow_le_pow_right (by decide) (by omega)).trans hcap
  have hsmall (j : ℕ) (hj : j ≤ n) : ρ (rMv n j) < 4 := by
    rw [hread ⟨j, by omega⟩]
    exact Nat.lt_trans (m ⟨j, by omega⟩).isLt (by decide)
  have h := packed_move_run (B := B) (M := M) ρ hc hW hsmall hcap 0 (n + 1) (by omega)
  have hfields (f g : ℕ → ℕ) (k : ℕ) (heq : ∀ i, i < k → f i = g i) :
      fieldPack 2 k f = fieldPack 2 k g := by
    induction k generalizing f g with
    | zero => rfl
    | succ k ih =>
      simp only [fieldPack, heq 0 (by omega), ih _ _ (fun i hi => heq (i + 1) (by omega))]
  have heq : fieldPack 2 (n + 1) (fun j => ρ (rMv n (0 + j))) = movePack m := by
    apply hfields
    intro i hi
    simpa only [Nat.zero_add, dite_eq_left hi] using hread ⟨i, hi⟩
  rw [heq] at h
  exact h


end Agafonov.Holzer.Alg
