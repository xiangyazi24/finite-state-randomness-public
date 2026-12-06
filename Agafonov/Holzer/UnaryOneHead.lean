module
public import Agafonov.Holzer.UnaryPow2
public import Agafonov.Holzer.OneHead
public import Mathlib.Computability.MyhillNerode
@[expose] public section

/-!
# One head is strictly weaker than two on a unary alphabet

Holzer (2002), Theorem 17, case k = 1. The unary language of lengths `2^r - 1`
is not regular, so no one-head machine recognizes it, while two deterministic
heads do.
-/

namespace Agafonov.Holzer

private def pow2Word (r : ℕ) : List (Fin 1) := List.replicate (2 ^ (r + 1) - 1) 0

theorem pow2Lang_not_regular :
    ¬ Language.IsRegular (show Language (Fin 1) from pow2Lang) := by
  intro h
  have hfin := h.finite_range_leftQuotient
  have hne : ∀ r s : ℕ, r < s →
      (show Language (Fin 1) from pow2Lang).leftQuotient (pow2Word r) ≠
        (show Language (Fin 1) from pow2Lang).leftQuotient (pow2Word s) := by
    intro r s hrs heq
    have hy : List.replicate (2 ^ (r + 1)) (0 : Fin 1) ∈
        (show Language (Fin 1) from pow2Lang).leftQuotient (pow2Word r) := by
      change IsPow2 ((pow2Word r ++ List.replicate (2 ^ (r + 1)) 0).length + 1)
      refine ⟨r + 2, ?_⟩
      simp only [pow2Word, List.length_append, List.length_replicate]
      have h1 : 0 < 2 ^ (r + 1) := by positivity
      have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ]; omega
      omega
    rw [heq] at hy
    have hy' : IsPow2 ((pow2Word s ++ List.replicate (2 ^ (r + 1)) 0).length + 1) := hy
    obtain ⟨t, ht⟩ := hy'
    simp only [pow2Word, List.length_append, List.length_replicate] at ht
    have h1 : 0 < 2 ^ (r + 1) := by positivity
    have h3 : 0 < 2 ^ s := by positivity
    have h4 : 2 ^ (r + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; omega
    have h6 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_succ, pow_succ]; omega
    by_cases hts : t ≤ s + 1
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hts
      omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show s + 2 ≤ t by omega)
      omega
  have hinj : Function.Injective (fun r : ℕ =>
      (show Language (Fin 1) from pow2Lang).leftQuotient (pow2Word r)) := by
    intro r s hrs
    by_contra hrs'
    rcases lt_or_gt_of_ne hrs' with hlt | hlt
    · exact hne r s hlt hrs
    · exact hne s r hlt hrs.symm
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (Set.range_subset_iff.mpr fun r => ⟨_, rfl⟩))

theorem pow2Lang_not_mem : pow2Lang ∉ HolzerUniformClass (Fin 1) 1 true false := by
  intro h
  have hreg := (HolzerTheoremFiveRegularStatement_holds (Fin 1) inferInstance ⟨0⟩).1 true false
  rw [hreg] at h
  exact pow2Lang_not_regular h

/-- Theorem 17 for one head: some unary language is accepted by two deterministic
two-way heads and not by one. -/
theorem holzerUnaryHierarchy_one :
    ∃ L : Set (List (Fin 1)), L ∈ HolzerUniformClass (Fin 1) (1 + 1) true false ∧
      L ∉ HolzerUniformClass (Fin 1) 1 true false :=
  ⟨pow2Lang, pow2Lang_mem, pow2Lang_not_mem⟩

end Agafonov.Holzer
