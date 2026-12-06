module
public import Agafonov.Holzer.UnaryAlgAffRT
@[expose] public section

/-!
# Sign of a shifted affine form (Theorem 17, winner selection)

A read-only affine pass gives the quotient of a signed form by the slot radix power in
biased form. Its carry decides the sign even after adding an integral multiple of that
power. Registers 62 and 63 hold the nonnegative parts of the modulus shift. Register 64
holds the comparison result. The pass preserves both shift registers. It may overwrite the pass scratch registers 40
through 51.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- Positive part of the shift by the slot radix power. -/
abbrev rWinShiftPos (n : ℕ) : Fin (Rn n) := rg n 62

/-- Negative part of the shift by the slot radix power. -/
abbrev rWinShiftNeg (n : ℕ) : Fin (Rn n) := rg n 63

/-- The comparison register, positive for a strictly negative shifted form. -/
abbrev rWinTest (n : ℕ) : Fin (Rn n) := rg n 64

/-- The sign test on the biased carry. -/
private def winCarry (n : ℕ) : Ex (Rn n) :=
  .sub (.add (.reg (Lr n 11)) (.reg (rWinShiftNeg n)))
    (.add (.reg (Lr n 5)) (.reg (rWinShiftPos n)))

private theorem winCarry_plain (n : ℕ) : (registerEnv n).RegsOk (winCarry n) := by
  intro r hr
  simp only [winCarry, Ex.regs, List.mem_append, List.mem_singleton] at hr
  rcases hr with (rfl | rfl) | (rfl | rfl)
  · exact plain_Lr n _
  · exact plain_ge (by omega) (by omega)
  · exact plain_Lr n _
  · exact plain_ge (by omega) (by omega)

/-- Input sizes and staged coefficients for the read-only sign pass. -/
structure WinSignPre (B W M w : ℕ) (j : Fin n) (k : Option (Fin n))
    (s : RMState (Rn n) n) : Prop where
  clean : Ex.Clean (registerEnv n) 0 s.reg
  base : 2 ≤ B
  width : 0 < w
  widthReg : s.reg (rWd n) = w
  modulus : M = B ^ (w - 1)
  first : s.slot j < B ^ w
  second : ∀ i ∈ k, s.slot i < B ^ w
  single : k = none → s.reg (rA2P n) = 0 ∧ s.reg (rA2M n) = 0
  capacity : AffCap n B W s.reg
  shiftPos : s.reg (rWinShiftPos n) ≤ Kv n s.reg
  shiftNeg : s.reg (rWinShiftNeg n) ≤ Kv n s.reg

/-- The shifted affine form read by the sign pass. -/
def winSignForm (B w : ℕ) (j : Fin n) (k : Option (Fin n))
    (s : RMState (Rn n) n) : ℤ :=
  affF n s.reg (s.slot j) (k.elim 0 s.slot) +
    ((s.reg (rWinShiftPos n) : ℤ) - s.reg (rWinShiftNeg n)) * (B : ℤ) ^ w

/-- A read-only pass with the same result type for one slot and for two distinct slots. -/
private theorem winPass (B : ℕ) (j : Fin n) (k : Option (Fin n)) (hne : j ∉ k) :
    RT B (fun W M (a : ℕ × RMState (Rn n) n) s =>
      s = a.2 ∧ WinSignPre B W M a.1 j k s)
      (fun _ _ a s =>
        AffOut n B a.1 false j a.2 s
          (affF n a.2.reg (a.2.slot j) (k.elim 0 a.2.slot)) (Kv n a.2.reg)) := by
  cases k with
  | none =>
    refine ⟨aff1Cmd n B false j, ?_⟩
    rintro W M ⟨w, s₀⟩ s hs ⟨rfl, h⟩
    obtain ⟨hP, hM⟩ := h.single rfl
    obtain ⟨s', he, ho⟩ := aff1_exec B W M false j s h.clean hs.1 h.base h.width
      h.widthReg h.modulus h.first h.capacity hP hM
    exact ⟨s', ho, he⟩
  | some i =>
    refine ⟨aff2Cmd n B false j i, ?_⟩
    rintro W M ⟨w, s₀⟩ s hs ⟨rfl, h⟩
    have hji : j ≠ i := by simpa [eq_comm] using hne
    obtain ⟨s', he, ho, _⟩ := aff2_exec B W M false j i hji s h.clean hs.1 h.base h.width
      h.widthReg h.modulus h.first (h.second i (by simp)) h.capacity
    exact ⟨s', ho, he⟩

/-- The carry and modulus shift give a strict sign test, preserving every slot and every
register outside the affine scratch block and the comparison output. -/
theorem winSign (B : ℕ) (j : Fin n) (k : Option (Fin n)) (hne : j ∉ k) :
    RT B (fun W M (a : ℕ × RMState (Rn n) n) s =>
      s = a.2 ∧ WinSignPre B W M a.1 j k s)
      (fun _ _ a s =>
        (0 < s.reg (rWinTest n) ↔ winSignForm B a.1 j k a.2 < 0) ∧
        Ex.Clean (registerEnv n) 0 s.reg ∧ s.slot = a.2.slot ∧
        ∀ r, r ≠ rWinTest n → (∀ i, r ≠ Lr n i) → s.reg r = a.2.reg r) := by
  let mid := fun W M (a : ℕ × RMState (Rn n) n) s =>
    WinSignPre B W M a.1 j k a.2 ∧
    AffOut n B a.1 false j a.2 s
      (affF n a.2.reg (a.2.slot j) (k.elim 0 a.2.slot)) (Kv n a.2.reg)
  have hm : RT B (fun W M (a : ℕ × RMState (Rn n) n) s =>
      s = a.2 ∧ WinSignPre B W M a.1 j k s) mid := by
    obtain ⟨c, hc⟩ := winPass B j k hne
    refine ⟨c, fun W M a s hs hp => ?_⟩
    obtain ⟨s', ho, he⟩ := hc W M a s hs hp
    exact ⟨s', ⟨hp.1 ▸ hp.2, ho⟩, he⟩
  refine RT.seq hm ?_
  have hp : (registerEnv n).Plain (rWinTest n) := plain_ge (by omega) (by omega)
  have hP : ∀ i, rWinShiftPos n ≠ Lr n i := fun i =>
    (rg_eq_Lr n i 62 (by omega)).not.mpr (by have := i.isLt; omega)
  have hM : ∀ i, rWinShiftNeg n ≠ Lr n i := fun i =>
    (rg_eq_Lr n i 63 (by omega)).not.mpr (by have := i.isLt; omega)
  refine RT.assign (registerEnv n) (rWinTest n) (winCarry n) (winCarry_plain n)
    (by simp [winCarry, Ex.dep, envR_D]) hp.1 ?_ ?_
  · intro W M a s _ ha
    obtain ⟨h, X, C, _, _, hc, hk, hcK, hf, hcl, _, _⟩ := ha
    refine ⟨hcl, ?_⟩
    have hcW := h.capacity
    unfold AffCap at hcW
    have hb := Nat.mul_le_mul_left (Kv n a.2.reg) h.base
    have hP' := hf _ hP
    have hM' := hf _ hM
    have hsp := h.shiftPos
    have hsm := h.shiftNeg
    simp only [winCarry, Ex.ok, Ex.eval, hc, hk, hP', hM']
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · intro W M a s _ ha
    obtain ⟨h, X, C, hx, heq, hc, hk, _, hf, hcl, hs, hj⟩ := ha
    refine ⟨?_, clean_updP hcl hp _, ?_, fun r hr hL => ?_⟩
    · simp only [RMState.setReg, Function.update_self, winCarry, Ex.eval, hc, hk, hf _ hP, hf _ hM]
      unfold winSignForm
      rw [← heq]
      have hB : 0 < B := lt_of_lt_of_le (by omega : 0 < 2) h.base
      have hN : (0 : ℤ) < (B : ℤ) ^ a.1 := pow_pos (by exact_mod_cast hB) _
      have hx' : (X : ℤ) < (B : ℤ) ^ a.1 := by exact_mod_cast hx
      have hx0 : (0 : ℤ) ≤ X := Int.natCast_nonneg _
      have hs' : ∀ x y : ℤ, X + x * (B : ℤ) ^ a.1 + y * (B : ℤ) ^ a.1 < 0 ↔ x + y < 0 := by
        intro x y
        rw [add_assoc, ← add_mul]
        constructor
        · intro hlt
          by_contra hn
          exact (not_lt_of_ge (add_nonneg hx0 (mul_nonneg (by omega) hN.le))) hlt
        · intro hlt
          have hm := mul_le_mul_of_nonneg_right (show x + y ≤ -1 by omega) hN.le
          rw [neg_one_mul] at hm
          omega
      rw [hs']
      omega
    · funext i
      by_cases e : i = j
      · subst i
        exact hj
      · exact hs i e
    · exact (Function.update_of_ne hr _ _).trans (hf r hL)

end Agafonov.Holzer.Alg
