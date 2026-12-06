module
public import Agafonov.Algthermo.Heads.CausalPairCylinders
public import Agafonov.Algthermo.Heads.FairRootQueryComparison
@[expose] public section

/-!
# Physical cylinder comparison for a pair of stopped readers

The adaptive source/front coupling of *Selection-based multi-head
Kamae–Weiss* (§3.14.12) compares a fixed matched interface through
its complete read-before histories. The two copies of each common
retained letter may prescribe a single physical root.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

/-- A prescribed complete history is a finite measurable root event. -/
theorem causalPairWord_measurable {I : Type*} (L : List (Fin 2 × Fin 2) → I)
    (T : List (Fin 2 × Fin 2) → Fin 2 → I) (w : List (Fin 2 × Fin 2)) :
    MeasurableSet {z : I → Fin 2 | causalPairWord L T z w.length = w} := by
  have h : {z : I → Fin 2 | causalPairWord L T z w.length = w} =
      ⋂ i : Fin w.length ⊕ Fin w.length,
        (fun z : I → Fin 2 => z (causalPairQueries L T w i)) ⁻¹' {causalPairQueryValues w i} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    exact causalPairWord_eq_queries L T w z
  rw [h]
  exact MeasurableSet.iInter (fun i => (measurable_pi_apply (causalPairQueries L T w i)) (measurableSet_singleton _))

/-- A physical matching event is bounded by the mass of the prescribed
paired history, provided its distinct free roots have distinct physical
representatives and its shared-letter values are consistent. -/
theorem causalPairJoint_cylinder_le {I J : Type*} [DecidableEq I] [DecidableEq J]
    (L₀ L₁ : List (Fin 2 × Fin 2) → J) (T₀ T₁ : List (Fin 2 × Fin 2) → Fin 2 → J)
    (w₀ w₁ : List (Fin 2 × Fin 2))
    (physical : (Fin w₀.length ⊕ Fin w₀.length) ⊕ (Fin w₁.length ⊕ Fin w₁.length) → I)
    (P : Set (I → Fin 2)) :
    let Q := Sum.elim (causalPairQueries L₀ T₀ w₀) (causalPairQueries L₁ T₁ w₁)
    let v := Sum.elim (causalPairQueryValues w₀) (causalPairQueryValues w₁)
    (∀ i j, physical i = physical j → Q i = Q j) →
    (∀ i j, Q i = Q j → v i = v j) →
    (P ⊆ {z | ∀ i, z (physical i) = v i}) →
    fairRootLaw I P ≤ fairRootLaw J {z | causalPairWord L₀ T₀ z w₀.length = w₀ ∧
      causalPairWord L₁ T₁ z w₁.length = w₁} := by
  intro Q v hsep hvalue hsub
  have H := fairRoot_query_compare physical Q v hsep hvalue
  have he : {z : J → Fin 2 | ∀ i, z (Q i) = v i} =
      {z | causalPairWord L₀ T₀ z w₀.length = w₀ ∧
        causalPairWord L₁ T₁ z w₁.length = w₁} := by
    ext z
    simp only [Set.mem_ofPred_eq,causalPairWord_eq_queries]
    constructor
    · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
    · rintro ⟨h₀,h₁⟩ (i|i)
      · exact h₀ i
      · exact h₁ i
  rw [he] at H
  exact (measure_mono hsub).trans H

end Agafonov.Algthermo.Heads
