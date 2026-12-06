module
public import Agafonov.MultiheadSequenceMap
public import Agafonov.MultiheadRepairedGrowth
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fin.Basic
@[expose] public section

/-!
# Shared definitions for the multi-head hierarchy theorem

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 5.1.
This module fixes the objects the lower and upper halves of the hierarchy argument share:
the prime schedule with `h` trailing rates and the next prime as period, the identification of
the Boolean alphabet with `Fin 2`, the binary stream `hierarchyStream h R` obtained from a
Boolean source `R` by the full-selection copy map, the block start `blockStart`, and the
capital recurrence `CapitalRec` that the lower bound consumes.
-/

namespace Agafonov

open MultiheadSequenceMap

/-- The Boolean alphabet as `Fin 2`: `false ↦ 0`, `true ↦ 1`. -/
def boolFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> simp
  right_inv i := by fin_cases i <;> simp

/-- The Boolean alphabet as `ZMod 2`, with the bit encoding of the sequence map. -/
def boolZmodTwo : Bool ≃ ZMod 2 where
  toFun := bitEncode
  invFun := bitDecode
  left_inv := bitDecode_encode
  right_inv := bitEncode_decode

/-- The identification `ZMod 2 ≃ Fin 2` through the Boolean alphabet. -/
def zmodFinTwo : ZMod 2 ≃ Fin 2 := boolZmodTwo.symm.trans boolFinTwo

/-- The prime schedule: `h` trailing rates `p_1, …, p_h` and the period `p_(h+1)`. -/
noncomputable def hierarchyPrimeSchedule (h : ℕ) : PrimeSchedule h where
  schedule := MultiheadRepairedMachine.primeSchedule h
  period_prime := MultiheadRepairedMachine.prime_prime h
  rate_prime := fun i => MultiheadRepairedMachine.prime_prime i.val
  rate_strictMono := fun _ _ hij => MultiheadRepairedMachine.prime_strictMono hij

/-- The parity transform for a selected set of prime directions, read in the binary
alphabet (Theorems 5.1 and 6.1). -/
noncomputable abbrev selectedHierarchyStream (h : ℕ) (J : Finset (Fin h))
    (R : ℕ → Bool) : ℕ → Fin 2 :=
  boolFinTwo ∘ F (hierarchyPrimeSchedule h).schedule J R

/-- The binary stream built from a Boolean source by copying along every rate. -/
noncomputable def hierarchyStream (h : ℕ) (R : ℕ → Bool) : ℕ → Fin 2 :=
  boolFinTwo ∘ F (hierarchyPrimeSchedule h).schedule Finset.univ R

/-- The start of the final block `[b, n+1)` for slope parameter `g`: `⌊g n⌋ + 1`. -/
noncomputable def blockStart (g : ℚ) (n : ℕ) : ℕ :=
  ⌊(g : ℝ) * (n : ℝ)⌋₊ + 1

/-- The capital recurrence along block endpoints: for `n ≥ n0`, the capital at time `n+1` is at
most the capital at `⌊γ n⌋ + 1` times `2 ^ (η L)`, where `L = n - ⌊γ n⌋`. -/
def CapitalRec (gamma eta : ℝ) (n0 : ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ n, n0 ≤ n →
    D (n + 1) ≤ D (⌊gamma * (n : ℝ)⌋₊ + 1) *
      (2 : ℝ) ^ (eta * ((n : ℝ) - (⌊gamma * (n : ℝ)⌋₊ : ℝ)))

end Agafonov
