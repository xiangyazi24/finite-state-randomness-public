module
public import Agafonov.Closing.Holzer2.UnaryNfaEdgeArithmetic
@[expose] public section

/-!
# The numerical predecessor query for unary reachability counting

Monien, *Two-way multihead automata over a one-letter alphabet*,
Lemma 1. A marked reachable vertex supplies the next-layer witness
by equalling the target or having an edge to it.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- The numerical test on (input length, machine code, vertex, target). -/
def unaryNfaClassifierIndicator (k : ℕ) (a : Fin 4 → ℕ) : ℕ :=
  if a 2 = a 3 then 1 else if unaryNfaEdgeIndicator k a = 1 then 1 else 0

/-- Equality and the numerical edge test give a register program
for the predecessor query used in the counting pass. -/
theorem regComp_unaryNfaClassifierIndicator (k : ℕ) :
    RegComp 4 (unaryNfaClassifierIndicator k) :=
  RegComp.ite (RegComp.indEq (RegComp.coord 4 2) (RegComp.coord 4 3))
    (RegComp.const 4 1)
    (RegComp.indEq (regComp_unaryNfaEdgeIndicator k) (RegComp.const 4 1))

/-- The numerical query agrees with the Boolean next-layer query
at all valid decoded vertices. -/
theorem unaryNfaClassifierIndicator_iff (k n code : ℕ)
    (v target : UnaryNfaVertex k (unaryNfaDecode k code).1 n) :
    unaryNfaClassifierIndicator k ![n, code, v.val, target.val] = 1 ↔
      (decide (v = target) || unaryNfaEdge (unaryNfaDecode k code).2 n v target) = true := by
  change (if v.val = target.val then 1
      else if unaryNfaEdgeIndicator k ![n, code, v.val, target.val] = 1 then 1 else 0) = 1 ↔ _
  by_cases h : v = target
  · subst target
    simp
  · have hval : v.val ≠ target.val := fun he => h (Fin.ext he)
    rw [ite_eq_right hval, decide_eq_false h, Bool.false_or]
    have he := unaryNfaEdgeIndicator_iff k n code v target
    by_cases hedge : unaryNfaEdgeIndicator k ![n, code, v.val, target.val] = 1
    · simp [hedge, he.mp hedge]
    · have hn : ¬ unaryNfaEdge (unaryNfaDecode k code).2 n v target = true :=
        fun htrue => hedge (he.mpr htrue)
      simp [hedge, hn]

/-- The register-call convention reads a true classifier as a
nonzero result. -/
theorem unaryNfaClassifierIndicator_nonzero_iff (k n code : ℕ)
    (v target : UnaryNfaVertex k (unaryNfaDecode k code).1 n) :
    unaryNfaClassifierIndicator k ![n, code, v.val, target.val] ≠ 0 ↔
      (decide (v = target) || unaryNfaEdge (unaryNfaDecode k code).2 n v target) = true := by
  refine Iff.trans ?_ (unaryNfaClassifierIndicator_iff k n code v target)
  unfold unaryNfaClassifierIndicator
  split_ifs <;> simp


end Agafonov.Closing.Holzer2
