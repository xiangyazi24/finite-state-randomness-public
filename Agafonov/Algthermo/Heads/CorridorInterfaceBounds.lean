module
public import Agafonov.Algthermo.Heads.SelectorCorridor
public import Agafonov.Algthermo.Heads.BlockReplay
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
@[expose] public section

/-!
# Finite union across prescribed selector worlds

For the adaptive selection witness (§3.14.8, §3.14.15), the
caught world has a finite entrance interface. The probability
bound is transferred by equality of the relevant physical prefixes
on the matching event, before summing over possible interfaces.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory Multihead
open scoped BigOperators ENNReal

/-- Reached controller state, corridor start, entrance rank,
copy lag and first copy rank under a fixed physical horizon. -/
abbrev CorridorInterface (q B : ℕ) :=
  Fin q × Fin (B+1) × Fin (B+1) × Fin (B+1) × Fin (B+1)

/-- The number of possible interfaces is polynomial in the horizon. -/
theorem corridorInterface_card (q B : ℕ) :
    Fintype.card (CorridorInterface q B) = q*(B+1)^4 := by
  simp [CorridorInterface,pow_succ,mul_comm]

/-- A finite-window property of an actual tape is bounded by the
same property in prescribed worlds that match on the necessary prefix. -/
theorem corridorInterface_measure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q B : ℕ}
    (actual : Ω → ℕ → Fin 2) (world : CorridorInterface q B → Ω → ℕ → Fin 2)
    (n : ℕ) (bad : List (Fin 2) → Prop)
    (hmatch : ∀ x, bad (prefixList (actual x) n) →
      ∃ θ, prefixList (actual x) n = prefixList (world θ x) n)
    (p : ℝ≥0∞) (hworld : ∀ θ, μ {x | bad (prefixList (world θ x) n)} ≤ p) :
    μ {x | bad (prefixList (actual x) n)} ≤
      (q : ℝ≥0∞)*((B+1 : ℕ) : ℝ≥0∞)^4*p := by
  let E (θ : CorridorInterface q B) : Set Ω := {x | bad (prefixList (world θ x) n)}
  have hsub : {x | bad (prefixList (actual x) n)} ⊆ ⋃ θ, E θ := by
    intro x hx
    obtain ⟨θ,hθ⟩ := hmatch x hx
    refine Set.mem_iUnion.mpr ⟨θ,?_⟩
    change bad (prefixList (world θ x) n)
    rw [← hθ]
    exact hx
  calc
    _ ≤ μ (⋃ θ, E θ) := measure_mono hsub
    _ ≤ ∑ θ, μ (E θ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _θ : CorridorInterface q B, p := Finset.sum_le_sum (fun θ _ => hworld θ)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,corridorInterface_card,
        Nat.cast_mul,Nat.cast_pow]

end Agafonov.Algthermo.Heads
