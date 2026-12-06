module
public import Agafonov.Algthermo.Heads.FairRootFiber
public import Agafonov.Algthermo.Heads.StoppedReplayMass
@[expose] public section

/-!
# Uniform tests with a prescribed outside view

For the blind separator (§2.4) a record test can vary with
the outside source letters. Its failure probability is still
bounded by the uniform fiber bound on the withheld coordinates.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- A uniform conditional test bound survives averaging the
outside view on disjoint roots. The outside set need not be
laid out as an interval. -/
theorem fairRoot_fiberTest_le {I : Type*} [DecidableEq I] (Q : Finset I) {n : ℕ}
    (a : Fin n → I) (ha : Function.Injective a) (hfresh : ∀ i, a i ∉ Q)
    (test : (Q → Fin 2) → (Fin n → Fin 2) → Prop) (B : ℝ≥0∞)
    (hB : ∀ v, rootTestFraction (test v) ≤ B) :
    fairRootLaw I {z | test (fun q => z q.val) (fun i => z (a i))} ≤ B := by
  let μ := fairRootLaw I
  let P (v : Q → Fin 2) : Set (I → Fin 2) := {z | ∀ q : Q, z q.val = v q}
  let E (v : Q → Fin 2) : Set (I → Fin 2) := P v ∩ {z | test v (fun i => z (a i))}
  have hP (v : Q → Fin 2) : ∀ x y : I → Fin 2,
      (∀ i ∈ Q, x i = y i) → (x ∈ P v ↔ y ∈ P v) := by
    intro x y h
    have H (q : Q) := h q.val q.property
    simp only [P,Set.mem_ofPred_eq,H]
  have hrow (v : Q → Fin 2) : μ (E v) ≤ μ (P v)*B := by
    change μ (P v ∩ {z | test v (fun i => z (a i))}) ≤ _
    rw [show μ (P v ∩ {z | test v (fun i => z (a i))}) = μ (P v)*rootTestFraction (test v) from
      fairRoot_finiteEvent_test Q (P v) (hP v) a ha hfresh (test v)]
    exact mul_le_mul_right (hB v) _
  have hcover : {z | test (fun q : Q => z q.val) (fun i => z (a i))} ⊆ ⋃ v, E v := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨fun q => z q.val,⟨fun _ => rfl,hz⟩⟩
  have hdisj :
      ((Finset.univ : Finset (Q → Fin 2)) : Set (Q → Fin 2)).PairwiseDisjoint P := by
    intro u _ v _ hne
    exact Set.disjoint_left.mpr
      (fun _ hu hv => hne ((funext hu).symm.trans (funext hv)))
  have hunion :
      (⋃ v ∈ (Finset.univ : Finset (Q → Fin 2)), P v) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion,Finset.mem_univ,Set.mem_univ]
    exact ⟨fun _ => trivial,fun _ => ⟨fun q => z q.val,trivial,fun _ => rfl⟩⟩
  have hsum : ∑ v : Q → Fin 2, μ (P v) = 1 := by
    rw [← measure_biUnion_finset hdisj
      (fun v _ => measurableSet_of_finite_root_read Q _ (hP v)),hunion,measure_univ]
  calc
    _ ≤ ∑ v, μ (E v) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ v, μ (P v)*B := Finset.sum_le_sum (fun v _ => hrow v)
    _ = B := by rw [← Finset.sum_mul,hsum,one_mul]

end
end Agafonov.Algthermo.Heads
