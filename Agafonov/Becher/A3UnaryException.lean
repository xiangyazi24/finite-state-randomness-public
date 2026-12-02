import Agafonov.Becher.A3AlphabetStatements
import Agafonov.Becher.Bch33BlockMachine

/-!
# Unary compression and the scope of Theorem 2

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Theorem 2 and Definition 5. A one-letter input can be
compressed by emitting one letter per block of arbitrary size.
-/

namespace Agafonov.Becher.A3

open Filter
open scoped ENNReal

private theorem unary_block_output (k : ℕ) (x : ℕ → Fin 1) (t : ℕ) :
    (blockOut k (fun _ => [0]) (input1 x) t).length = t / k := by
  unfold blockOut
  simp

private theorem unary_ratio_bound (x : ℕ → Fin 1) (k : ℕ) (hk : 0 < k) :
    rho x ≤ (k : ℝ≥0∞)⁻¹ := by
  let code : (Fin 1 → Fin k → Fin 1) → List (Fin 1) := fun _ => [0]
  have hacc :=
    blockTransducer_accepts k (le_refl 1) hk Nat.one_pos code
      (fun _ => List.cons_ne_nil _ _) (input1 x)
  have hone : OneToOne (blockTransducer k (le_refl 1) hk Nat.one_pos code) :=
    fun _ _ _ _ _ => Subsingleton.elim _ _
  refine (rho_le_ratio _ hone x hacc).trans ?_
  rw [blockTransducer_ratio]
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  apply Eventually.of_forall
  intro t
  by_cases ht : t = 0
  · simp [ht]
  rw [if_neg ht, show (blockOut k code (input1 x) t).length = t / k from
    unary_block_output k x t]
  have ht' : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  apply (ENNReal.div_le_iff ht' (ENNReal.natCast_ne_top t)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hk')
    (Or.inl (ENNReal.natCast_ne_top k))).mpr
  exact_mod_cast Nat.div_mul_le_self t k

/-- The unary plain ratio vanishes, so Definition 5 excludes every unary pair. -/
theorem unary_rho_eq_zero (x : ℕ → Fin 1) : rho x = 0 := by
  apply le_antisymm _ bot_le
  have hlim : Tendsto (fun k : ℕ => (k : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro k
  by_cases hk : k = 0
  · simp [hk]
  exact unary_ratio_bound x k (Nat.pos_of_ne_zero hk)

/-- Theorem 2 fails if its universal alphabet quantifier includes one letter. -/
theorem not_nonemptyAlphabetIndependentPair : ¬ nonemptyAlphabetIndependentPairStatement := by
  intro h
  obtain ⟨x, _, _, _, _, _, hxy⟩ := h 1 Nat.one_pos
  exact hxy.2.2.1 (unary_rho_eq_zero x)

#print axioms unary_rho_eq_zero
#print axioms not_nonemptyAlphabetIndependentPair

end Agafonov.Becher.A3
