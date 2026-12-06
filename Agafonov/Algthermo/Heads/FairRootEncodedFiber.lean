module
public import Agafonov.Algthermo.Heads.FairRootFiniteFiber
@[expose] public section

/-!
# Uniform tests under a finite bijective encoding

The paired physical clock (§3.14.10 of *Selection-based multi-head
Kamae–Weiss*) indexes an independent finite array by its curried
block words. A bijective encoding preserves the root-fiber bound.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- The uniform bound on any bijective encoding of the fresh
coordinate array holds after averaging all outside assignments. -/
theorem fairRoot_encodedFiber_le {I J A : Type*} [DecidableEq I] [Fintype J]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (Q : Finset I) (a : J → I) (ha : Function.Injective a) (hnew : ∀ j, a j ∉ Q)
    (e : (J → Fin 2) ≃ A) (test : (Q → Fin 2) → A → Prop) (B : ℝ≥0∞)
    (hB : ∀ v, finiteUniformLaw A {w | test v w} ≤ B) :
    fairRootLaw I {z | test (fun i : Q => z i.val) (e (fun j => z (a j)))} ≤ B := by
  let μ := fairRootLaw I
  let P (v : Q → Fin 2) : Set (I → Fin 2) := {z | ∀ i : Q, z i.val = v i}
  let E (v : Q → Fin 2) : Set (I → Fin 2) := P v ∩ {z | test v (e (fun j => z (a j)))}
  have hlocal (v : Q → Fin 2) (x y : I → Fin 2) (h : ∀ i ∈ Q, x i = y i) : x ∈ P v ↔ y ∈ P v := by
    have H (i : Q) := h i.val i.property
    simp only [P,Set.mem_ofPred_eq,H]
  have hrow (v : Q → Fin 2) : μ (E v) ≤ μ (P v)*B := by
    let W := (Finset.univ : Finset A).filter (test v)
    let C (w : A) : Set (I → Fin 2) := P v ∩ {z | ∀ j, z (a j) = (e.symm w) j}
    have hs : E v ⊆ ⋃ w ∈ W, C w := by
      intro z hz
      let w : A := e (fun j => z (a j))
      exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hz.2⟩,hz.1,fun j => by dsimp [w]; rw [e.symm_apply_apply]⟩⟩
    have hm (w : A) : μ (C w) = μ (P v)*((2 : ℝ≥0∞)⁻¹)^Fintype.card J := by
      change μ {z | (∀ i : Q, z i.val = v i) ∧ (∀ j, z (a j) = (e.symm w) j)} = _
      exact fairRoot_query_mass (fun i : Q => i.val) a v (e.symm w) ha
        (fun i j h => hnew j (h ▸ i.property))
    calc
      _ ≤ ∑ w ∈ W, μ (C w) := (measure_mono hs).trans (measure_biUnion_finset_le _ _)
      _ = μ (P v)*finiteUniformLaw A {w | test v w} := by
        have hc : Fintype.card A = 2^Fintype.card J :=
          (Fintype.card_congr e).symm.trans (by rw [Fintype.card_fun,Fintype.card_fin])
        rw [finiteUniform_event,hc,Nat.cast_pow,Nat.cast_two,ENNReal.inv_pow]
        simp only [hm,Finset.sum_const,nsmul_eq_mul,W]
        ac_rfl
      _ ≤ _ := mul_le_mul_right (hB v) _
  have hsub : {z | test (fun i : Q => z i.val) (e (fun j => z (a j)))} ⊆ ⋃ v, E v := by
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
