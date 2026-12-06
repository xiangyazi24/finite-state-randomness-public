module
public import Agafonov.Algthermo.Heads.BlindErasedWalk
public import Agafonov.Algthermo.Heads.FiniteClassAtoms
@[expose] public section

/-!
# Local displacement bounds in a closed erased class

For the restricted blind separator (§2.3), the absence of a
centered potential yields rejoining binary words of fixed length.
The relative displacement then has a uniform inverse-square-root
atom bound on complete blocks, also with a fixed terminal word.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped ENNReal Classical

/-- The erased relative displacement has integer one-step increments. -/
def blindDriftIncrementInt (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (b : Fin 2) : ℤ :=
  ((F s.1 b).toNat : ℤ) - if b = 1 then 0 else ((!s.2).toNat : ℤ)

private theorem blindDriftIncrement_cast (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (b : Fin 2) : (blindDriftIncrementInt F s b : ℝ) = blindDriftIncrement F s b := by
  by_cases h : b = 1 <;> simp [blindDriftIncrementInt,blindDriftIncrement,h]

/-- The local atom bound holds with classwise constants for every
entering state, point of the displacement lattice, and terminal weight. -/
theorem blindClass_displacement_atom (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (C : Finset BlindDriftState) (hC : ClosedLetterClass (blindDriftStep k F) C) :
    ∃ L : ℕ, 0 < L ∧ ∃ D : ℝ, 0 < D ∧ ∀ s : C, ∀ (terminal : C → ℤ) (n : ℕ) (y : ℤ),
      finiteUniformLaw (Fin n → Fin L → Fin 2)
        {w | rejoiningPathWeight (finiteClassBlockStep (blindDriftStep k F) hC L)
          (finiteClassBlockWeight (blindDriftStep k F) (blindDriftIncrementInt F) hC L)
          terminal s (List.ofFn w) = y} ≤ ENNReal.ofReal (D/Real.sqrt ((n : ℝ)+1)) := by
  apply finiteClassBlock_atom (blindDriftStep k F) (blindDriftIncrementInt F) C hC
  simpa only [blindDriftIncrement_cast] using blindDrift_no_potential k F C hC.1 hC.2.1

end Agafonov.Algthermo.Heads
