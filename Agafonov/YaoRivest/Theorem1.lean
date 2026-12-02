import Agafonov.MultiheadLanguage.ProgramMachine
import Agafonov.YaoRivest.Theorem1Lower
import Agafonov.YaoRivest.Theorem1Program

/-!
# Theorem 1 of Yao and Rivest

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978), Theorem 1 and the
hierarchy consequence on p. 339. The upper bound is the deterministic machine compiled from
the stage program of `exists_program_langPal`; the lower bound is `lower_bound_heads`.
-/

namespace Agafonov.MultiheadLanguage

open Agafonov.YaoRivest

/-- Sufficiency: `L_b` is recognized by a deterministic `k`-head machine without sensing
when `b ≤ C(k, 2)`. -/
theorem langPal_mem_RD (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) (h : b ≤ k.choose 2) :
    langPal b ∈ RD Sigma3 k false := by
  obtain ⟨P, hP⟩ := exists_program_langPal k b hk hb h
  have hl : language false (progMachine P) = langPal b := by
    ext w
    exact (mem_language_progMachine_iff P w).trans (hP w)
  rw [← hl]
  exact progMachine_mem_RD P

/-- Yao and Rivest, Theorem 1: the number of fields recognizable with `k` heads is exactly
`C(k, 2)`. -/
theorem headCountStatement_holds : headCountStatement :=
  fun k b hk hb =>
    ⟨langPal_mem_RD k b hk hb, fun h => lower_bound_heads k b hb h⟩

/-- Yao and Rivest, consequence of Theorem 1: `k + 1` heads are strictly better than `k`. -/
theorem headHierarchyStatement_holds : headHierarchyStatement := by
  intro k hk
  have hpos : 1 ≤ (k + 1).choose 2 := Nat.choose_pos (by omega)
  refine ⟨langPal_mem_RD (k + 1) _ (by omega) hpos le_rfl, fun h => ?_⟩
  have hle := lower_bound_heads k _ hpos h
  have hsucc : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
  rw [Nat.choose_one_right] at hsucc
  omega

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.headCountStatement_holds
#print axioms Agafonov.MultiheadLanguage.headHierarchyStatement_holds
