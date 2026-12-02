import Agafonov.Holzer.UnaryAlgFinSpec
import Agafonov.Holzer.UnaryAlgAff

/-!
# Entry bounds for the unary simulation

Holzer's Theorem 17 separates the exponent of the input radix from the
smaller table-dependent register bound. A width register must remain
available at the full compiler cap.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

/-- The width register exceeds the small-register bound on a tape of the corresponding radix
power. -/
theorem width_exceeds_small_bound {n B W Z w : ℕ} {ρ : Fin (Rn n) → ℕ}
    (hB : 1 < B) (hcap : B ^ W ≤ B ^ w) (hwidth : ρ (rWd n) = w) :
    ¬ (Good n W Z ρ ∧ ρ (rWd n) ≤ Z) := by
  rintro ⟨h, hb⟩
  have hw : w ≤ Z := hwidth ▸ hb
  have hW := (Nat.pow_le_pow_iff_right hB).mp hcap
  have hZ := h.hZ
  have hpow : Z * Z ≤ Z ^ 6 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hdouble : Z + Z ≤ Z * Z := by
    simpa only [Nat.two_mul] using Nat.mul_le_mul_right Z (show 2 ≤ Z by omega)
  have := h.hW
  omega

private theorem zeroBlocks (n N e : ℕ) (hq : codeQ e = 0) : BlocksNon N (codeTab (n + 1) e) := by
  refine ⟨0, (0, fun _ => 1), rfl, ?_, ?_⟩
  · simp [Sim.stepS, codeTab, codeAct, hq]
  · simp [codeTab, hq]

/-- The accepting branch of the contract on any zero-state code is realized
by a constant flag assignment, at every admissible width. -/
theorem mainLoop_zero_count (n B : ℕ) :
    RT (α := ℕ) B
      (fun W M e s => MainLoopEntry n B W M e s ∧ codeQ e = 0)
      (fun _ M e s => MainLoopExit n B M e s) := by
  refine ⟨setC (rAccept n) 1, ?_⟩
  intro W M e s _ ⟨he, hcode⟩
  have hW := (initCutoff_ge he.1).trans he.2.2.1
  refine ⟨s.setReg (rAccept n) 1, ?_, ?_⟩
  · refine ⟨by simp [RMState.setReg], ?_⟩
    constructor
    · intro _
      exact zeroBlocks n _ e hcode
    · intro _
      simp [RMState.setReg]
  · cases s with
    | mk reg slot =>
      exact setC_run (B := B) (W := W) (M := M) (S := n) (rAccept n) 1 reg (by omega) slot

/-- The odd code one is an instance of the zero-state branch. -/
theorem mainLoop_zero_state (n B : ℕ) :
    RT (α := ℕ) B
      (fun W M e s => MainLoopEntry n B W M e s ∧ e = 1)
      (fun _ M e s => MainLoopExit n B M e s) := by
  refine RT.mono (mainLoop_zero_count n B) ?_ (fun _ _ _ _ _ hp => hp)
  rintro W M e s _ ⟨he, rfl⟩
  exact ⟨he, by simp [codeQ, ones]⟩

/-- Every odd code has an admissible width at which the entries fit the compiler cap. -/
theorem mainLoop_entry_exists (n B e : ℕ) (hB : 2 ≤ B) (he : Odd e) :
    ∃ W M, RMInv B W M (startRM n W e) ∧ MainLoopEntry n B W M e (startRM n W e) := by
  let j := initCutoff n B e
  let W := e * 2 ^ j
  let M := B ^ (W - 1)
  have hw : initCutoff n B e ≤ W :=
    (show j < 2 ^ j from Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ he.pos)
  have hW := (initCutoff_ge he).trans hw
  have hn := (initCutoff_heads (n := n) (B := B) he).trans hw
  have heW : e ≤ W := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  have hq := (codeQ_le_code e).trans heW
  have hcap : ∀ k ≤ n + 1, ∀ r : Fin (Rn n),
      seedHeads n k (Function.update (headerRegs n W e (codeQ e) 0 0) (rE n) 1) r ≤ W := by
    intro k
    induction k with
    | zero =>
      intro _ r
      simp only [seedHeads, Function.update_apply, headerRegs]
      split_ifs <;> omega
    | succ k ih =>
      intro hk r
      rw [seedHeads, Function.update_apply]
      split_ifs
      · omega
      · exact ih (by omega) r
  refine ⟨W, M, ⟨hcap (n + 1) le_rfl, fun _ => ?_⟩, he, ⟨j, rfl⟩, hw, rfl, rfl⟩
  change 1 ≤ B * B ^ (W - 1)
  have hb : 0 < B := by omega
  exact Nat.succ_le_of_lt (Nat.mul_pos hb (pow_pos hb _))

#print axioms width_exceeds_small_bound
#print axioms mainLoop_zero_count
#print axioms mainLoop_zero_state
#print axioms mainLoop_entry_exists

end Agafonov.Holzer.Alg
