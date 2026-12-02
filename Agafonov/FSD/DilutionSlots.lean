import Agafonov.FSD.StatementsDLLM

/-!
# Data and padding slots of rational dilution

Dai, Lathrop, Lutz and Mayordomo (2004), Construction 6.4.
-/

namespace Agafonov.FSD

/-- Within an output block the slot is its offset, and the quotient is the block index. -/
theorem diluteBlocks_slot (a b : ℕ) (S : Sequence) (q i : ℕ) (hi : i < b) :
    diluteBlocks a b S (b * q + i) = if i < a then S (a * q + i) else false := by
  have hb : 0 < b := by omega
  have hm : (b * q + i) % b = i := by
    simpa [Nat.add_comm (b * q) i] using
      (Nat.add_mul_mod_self_left i b q).trans (Nat.mod_eq_of_lt hi)
  have hd : (b * q + i) / b = q := by
    rw [Nat.add_comm (b * q) i, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hi, zero_add]
  simp only [diluteBlocks, hm, hd]

/-- The reduced rational representation has the slot semantics of Construction 6.4. -/
theorem dilutionSlots_holds : dilutionSlotsStatement := by
  intro r S q i _ _ hi
  exact diluteBlocks_slot r.num.natAbs r.den S q i hi

end Agafonov.FSD

#print axioms Agafonov.FSD.diluteBlocks_slot
#print axioms Agafonov.FSD.dilutionSlots_holds
