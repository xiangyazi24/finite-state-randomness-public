module
public import Agafonov.Algthermo.Heads.FairRootPredictable
public import Agafonov.Algthermo.Heads.FiniteUniformLaw
@[expose] public section

/-!
# Uniform finite tests on a product of primitive root coordinates

For the paired physical clocks and blind source visibility, a
fixed finite outside view may determine the test on its remaining
independent coordinates. Uniform bounds for all such views
survive their averaging over the root law.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- A finite uniform test bound on any injectively indexed fresh
coordinate family holds after averaging all outside assignments. -/
theorem fairRoot_finiteFiber_le {I J : Type*} [DecidableEq I] [Fintype J]
    (Q : Finset I) (a : J → I) (ha : Function.Injective a) (hnew : ∀ j, a j ∉ Q)
    (test : (Q → Fin 2) → (J → Fin 2) → Prop) (B : ℝ≥0∞)
    (hB : ∀ v, finiteUniformLaw (J → Fin 2) {w | test v w} ≤ B) :
    fairRootLaw I {z | test (fun i : Q => z i.val) (fun j => z (a j))} ≤ B := by
  let μ := fairRootLaw I
  let P (v : Q → Fin 2) : Set (I → Fin 2) := {z | ∀ i : Q, z i.val = v i}
  let E (v : Q → Fin 2) : Set (I → Fin 2) := P v ∩ {z | test v (fun j => z (a j))}
  have hlocal (v : Q → Fin 2) (x y : I → Fin 2) (h : ∀ i ∈ Q, x i = y i) : x ∈ P v ↔ y ∈ P v := by
    have H (i : Q) := h i.val i.property
    simp only [P,Set.mem_ofPred_eq,H]
  have hrow (v : Q → Fin 2) : μ (E v) ≤ μ (P v)*B := by
    let W := (Finset.univ : Finset (J → Fin 2)).filter (test v)
    let C (w : J → Fin 2) : Set (I → Fin 2) := P v ∩ {z | ∀ j, z (a j) = w j}
    have hs : E v ⊆ ⋃ w ∈ W, C w := by
      intro z hz
      let w (j : J) := z (a j)
      exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hz.2⟩,hz.1,fun _ => rfl⟩⟩
    have hm (w : J → Fin 2) : μ (C w) = μ (P v)*((2 : ℝ≥0∞)⁻¹)^Fintype.card J := by
      change μ {z | (∀ i : Q, z i.val = v i) ∧ (∀ j, z (a j) = w j)} = _
      exact fairRoot_query_mass (fun i : Q => i.val) a v w ha
        (fun i j h => hnew j (h ▸ i.property))
    calc
      _ ≤ ∑ w ∈ W, μ (C w) := (measure_mono hs).trans (measure_biUnion_finset_le _ _)
      _ = μ (P v)*finiteUniformLaw (J → Fin 2) {w | test v w} := by
        rw [finiteUniform_event,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_two,ENNReal.inv_pow]
        simp only [hm,Finset.sum_const,nsmul_eq_mul,W]
        ac_rfl
      _ ≤ _ := mul_le_mul_right (hB v) _
  have hsub : {z | test (fun i : Q => z i.val) (fun j => z (a j))} ⊆ ⋃ v, E v := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨fun i => z i.val,⟨fun _ => rfl,hz⟩⟩
  have hdis : Pairwise (fun u v : Q → Fin 2 => Disjoint (P u) (P v)) := by
    intro u v hne
    exact Set.disjoint_left.mpr (fun _ hu hv => hne ((funext hu).symm.trans (funext hv)))
  have hmeas (v : Q → Fin 2) : MeasurableSet (P v) := measurableSet_of_finite_root_read Q _ (hlocal v)
  have hun : (⋃ v, P v) = Set.univ := by
    ext z
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      exact Set.mem_iUnion.mpr ⟨fun i => z i.val,fun _ => rfl⟩
  have hsum : ∑' v, μ (P v) = 1 := by rw [← measure_iUnion hdis hmeas,hun,measure_univ]
  calc
    _ ≤ ∑' v, μ (E v) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' v, μ (P v)*B := tsum_le_tsum hrow
    _ = B := by rw [ENNReal.tsum_mul_right,hsum,one_mul]

end
end Agafonov.Algthermo.Heads
