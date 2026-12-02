import Agafonov.Holzer.UnaryAlgLook

/-!
# Packed width register for the unary hierarchy

The width decoder uses the same packing layout as the register simulation
in Holzer's Theorem 17. Its only live register holds the radix exponent.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

/-- The compiler entry after reading the width, with all simulated slots at one. -/
def widthSeed (n d : ℕ) : RMState (Rn n) n :=
  ⟨Function.update (fun _ => 0) (rWd n) d, fun _ => 1⟩

/-- Read the packed width coordinate. -/
theorem widthSeed_reg (n d : ℕ) : (widthSeed n d).reg (rWd n) = d := by
  simp [widthSeed]

/-- Writing the width preserves the rest of the seed. -/
theorem widthSeed_update (n d a : ℕ) :
    (widthSeed n d).setReg (rWd n) a = widthSeed n a := by
  simp [widthSeed, RMState.setReg, Function.update_idem]

/-- The width bounds the whole seed register file. -/
theorem widthSeed_cap (n d : ℕ) (i : Fin (Rn n)) : (widthSeed n d).reg i ≤ d := by
  by_cases hi : i = rWd n <;> simp [widthSeed, hi]

/-- The constant part of the simulation's small-register bound. -/
def initScale (n B : ℕ) : ℕ := B + 3 ^ (n + 1) + n + 100

/-- The width threshold for a given odd table code. -/
def initCutoff (n B e : ℕ) : ℕ := initScale n B ^ 12 * e ^ 12

private theorem scale_lower (n B : ℕ) : n + 100 ≤ initScale n B := by
  unfold initScale
  generalize (3 : ℕ) ^ (n + 1) = p
  omega

/-- Every eligible code requires at least two radix digits. -/
theorem initCutoff_ge {n B e : ℕ} (he : Odd e) : 2 ≤ initCutoff n B e := by
  have hs : 2 ≤ initScale n B := (show 2 ≤ n + 100 by omega).trans (scale_lower n B)
  have h := Nat.pow_le_pow_left hs 12
  exact le_trans (by norm_num : 2 ≤ 2 ^ 12)
    (h.trans (Nat.le_mul_of_pos_right _ (pow_pos he.pos _)))

/-- An admissible width can store every head index. -/
theorem initCutoff_heads {n B e : ℕ} (he : Odd e) : n ≤ initCutoff n B e := by
  have hp : initScale n B ^ 1 ≤ initScale n B ^ 12 :=
    Nat.pow_le_pow_right ((show 0 < n + 100 by omega).trans_le (scale_lower n B)) (by omega)
  rw [pow_one] at hp
  have hn : n ≤ initScale n B := (show n ≤ n + 100 by omega).trans (scale_lower n B)
  exact hn.trans (hp.trans (Nat.le_mul_of_pos_right _ (pow_pos he.pos _)))

#print axioms initCutoff_ge
#print axioms initCutoff_heads
#print axioms widthSeed_reg
#print axioms widthSeed_update
#print axioms widthSeed_cap

end Agafonov.Holzer.Alg
