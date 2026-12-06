module
public import Agafonov.MultiheadHierarchyCommon
public import Agafonov.MultiheadPredimension
@[expose] public section

/-!
# Fixed-head finite union instability

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 6.1.
The two binary streams come from one Boolean source by taking parity over
all prime directions except the last or except the first, respectively.
-/

namespace Agafonov

/-- The two prime selections omit the last and first directions, respectively. -/
def instabilitySelection (h : ℕ) (lane : Bool) : Finset (Fin h) :=
  Finset.univ.filter fun i => if lane then 0 < i.val else i.val + 1 < h

/-- A parity stream for one of the two selections in the fixed-head construction. -/
noncomputable def instabilityStream (h : ℕ) (lane : Bool) (R : ℕ → Bool) : ℕ → Fin 2 :=
  boolFinTwo ∘ MultiheadSequenceMap.F (hierarchyPrimeSchedule h).schedule
    (instabilitySelection h lane) R

/-- Theorem 6.1 with the witnesses and bounds of its proof. -/
def multiheadInstabilityStatement : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∃ R : ℕ → Bool,
    let X := instabilityStream h false R
    let Z := instabilityStream h true R
    let bound := 1 - 1 / (MultiheadRepairedMachine.prime h : ℝ)
    Multihead.dimH h {X} ≤ bound ∧ Multihead.DimH h {X} ≤ bound ∧
    Multihead.dimH h {Z} ≤ bound ∧ Multihead.DimH h {Z} ≤ bound ∧
    Multihead.dimH h {X, Z} = 1 ∧ Multihead.DimH h {X, Z} = 1

end Agafonov
