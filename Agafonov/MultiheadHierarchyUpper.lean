import Agafonov.MultiheadHierarchyFullSelection
import Agafonov.MultiheadGamblerAlphabet
import Agafonov.MultiheadGamblerReindex
import Agafonov.MultiheadPredimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The upper bound for the multi-head hierarchy stream

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
Theorem 5.1, items 6.2--6.3.

The full-selection hierarchy stream is the repaired prime transform.
Transporting the repaired machine to the binary alphabet and then to
finite control sets transfers its strong growth to the hierarchy stream.
-/

namespace Agafonov

open Filter

/-- The repaired machine's finite-prefix 1-gale is its explicit
closed-form growth function (Theorem 5.1, item 6.3). -/
theorem repaired_gale_prefix {h : ℕ}
    (A : MultiheadRepairedMachine.Schedule h) (S : ℕ → ZMod 2)
    (ε : ℝ) (n : ℕ) :
    A.machine.gale 1 (1 - 1 / (A.period : ℝ) + ε)
        (prefixList (A.transform S) n) = A.gale S ε n := by
  unfold MultiheadGambler.gale MultiheadGambler.finiteCapital
    MultiheadRepairedMachine.Schedule.gale MultiheadGambler.capital
  simp only [prefix_length]
  rw [A.machine.finiteNormalizedCapital_prefix]
  have hcardNat : Fintype.card (ZMod 2) = 2 := by
    simp [ZMod.card]
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by
    exact_mod_cast hcardNat
  rw [hcard]
  have hinit : A.machine.initialCapital = 1 := rfl
  rw [hinit]
  have hexp :
      (1 - 1 / (A.period : ℝ) + ε - 1) * (n : ℝ) =
        (ε - 1 / (A.period : ℝ)) * (n : ℝ) := by
    ring
  rw [hexp]

/-- The phase/parity machine strongly succeeds at every exponent above its
period bound (Theorems 5.1 and 6.1). -/
theorem repairedStream_strongSuccessParameter {h : ℕ}
    (A : MultiheadRepairedMachine.Schedule h) (S : ℕ → ZMod 2) {ε : ℝ} (hε : 0 < ε) :
    1 - 1 / (A.period : ℝ) + ε ∈
      Multihead.strongSuccessParameters (h + 1) {zmodFinTwo ∘ A.transform S} := by
  let Y := zmodFinTwo ∘ A.transform S
  let s : ℝ := 1 - 1 / (A.period : ℝ) + ε
  let H := A.machine.reindexAlphabet zmodFinTwo
  obtain ⟨t, q, ht, hq, Gfin, hG⟩ := MultiheadGambler.exists_finControls H
  have hk : h = (h + 1) - 1 := by omega
  let G' : MultiheadGambler (Fin 2) (Fin t) (Fin q) ((h + 1) - 1) :=
    Gfin.castTrailing hk
  have hseq :
      (fun n : ℕ => G'.gale 1 s (prefixList Y n)) = A.gale S ε := by
    funext n
    change (Gfin.castTrailing hk).gale 1 s (prefixList Y n) = A.gale S ε n
    calc
      _ = Gfin.gale 1 s (prefixList Y n) :=
        MultiheadGambler.castTrailing_gale Gfin hk 1 s _
      _ = H.gale 1 s (prefixList Y n) := hG 1 s _
      _ = A.gale S ε n :=
        (MultiheadGambler.reindexAlphabet_gale_prefix
          A.machine zmodFinTwo (A.transform S) 1 s n).trans
          (repaired_gale_prefix A S ε n)
  have hstrong : Multihead.StrongSuccess (G'.gale 1 s) Y := by
    change Tendsto (fun n : ℕ => G'.gale 1 s (prefixList Y n)) atTop atTop
    rw [hseq]
    exact A.gale_tendsto_atTop S hε
  have hp : (0 : ℝ) < (A.period : ℝ) := by exact_mod_cast A.period_pos
  have hp1 : (1 : ℝ) ≤ (A.period : ℝ) := by exact_mod_cast A.period_pos
  have hrecip : (1 : ℝ) / (A.period : ℝ) ≤ 1 := (div_le_one hp).2 hp1
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    linarith
  refine ⟨by omega, hs_nonneg, t, q, ht, hq, G', 1, zero_le_one, ?_⟩
  intro x hx
  have hxy : x = Y := hx
  subst x
  exact hstrong

/-- The strong predimension of a phase/parity stream is bounded by its
period (Theorems 5.1 and 6.1). -/
theorem repairedStream_upper {h : ℕ}
    (A : MultiheadRepairedMachine.Schedule h) (S : ℕ → ZMod 2) :
    Multihead.DimH (h + 1) {zmodFinTwo ∘ A.transform S} ≤ 1 - 1 / (A.period : ℝ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact Multihead.DimH_le_of_mem (repairedStream_strongSuccessParameter A S hε)

/-- Every positive epsilon above the prime-construction exponent is
a strong-success parameter for the binary hierarchy stream
(Theorem 5.1, item 6.3). -/
theorem hierarchyStream_strongSuccessParameter
    (h : ℕ) (R : ℕ → Bool) {ε : ℝ} (hε : 0 < ε) :
    1 - 1 / (MultiheadRepairedMachine.prime h : ℝ) + ε ∈
      Multihead.strongSuccessParameters (h + 1) {hierarchyStream h R} := by
  rw [hierarchyStream_eq_repaired]
  exact repairedStream_strongSuccessParameter _ _ hε

/-- The strong dimension of the binary hierarchy stream is bounded
by the repaired prime exponent (Theorem 5.1, item 6.3). -/
theorem hierarchyStream_upper (h : ℕ) (R : ℕ → Bool) :
    Multihead.DimH (h + 1) {hierarchyStream h R} ≤
      1 - 1 / (MultiheadRepairedMachine.prime h : ℝ) := by
  rw [hierarchyStream_eq_repaired]
  exact repairedStream_upper _ _

/-- The repaired prime period is greater than one, so the upper
dimension bound is strictly below one (Theorem 5.1, item 6.3). -/
theorem hierarchyStream_upper_lt_one (h : ℕ) (R : ℕ → Bool) :
    Multihead.DimH (h + 1) {hierarchyStream h R} < 1 := by
  have hp : (0 : ℝ) < (MultiheadRepairedMachine.prime h : ℝ) := by
    exact_mod_cast (MultiheadRepairedMachine.prime_prime h).pos
  have hinv :
      (0 : ℝ) < 1 / (MultiheadRepairedMachine.prime h : ℝ) :=
    one_div_pos.mpr hp
  calc
    Multihead.DimH (h + 1) {hierarchyStream h R} ≤
        1 - 1 / (MultiheadRepairedMachine.prime h : ℝ) :=
      hierarchyStream_upper h R
    _ < 1 := by linarith

end Agafonov

#print axioms Agafonov.repaired_gale_prefix
#print axioms Agafonov.repairedStream_strongSuccessParameter
#print axioms Agafonov.repairedStream_upper
#print axioms Agafonov.hierarchyStream_strongSuccessParameter
#print axioms Agafonov.hierarchyStream_upper
#print axioms Agafonov.hierarchyStream_upper_lt_one
