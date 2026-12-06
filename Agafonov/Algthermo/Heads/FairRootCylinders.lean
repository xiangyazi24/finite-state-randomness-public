module
public import Agafonov.Algthermo.KernelGroupProcess
public import Mathlib.Probability.UniformOn
@[expose] public section

/-!
# Finite cylinders of independent binary roots

The independent roots of *Three heads are necessary* (§§4, 7) and
*Selection-based multi-head Kamae–Weiss* (§§3.7, 3.9) are queried
at addresses determined by the source construction. After fixing
those addresses, overlap among old root queries is allowed. New
distinct roots disjoint from the old queries give a fair word.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The common law of one fair binary root. -/
def fairRootBit : Measure (Fin 2) := uniformOn Set.univ

/-- The fair binary root law is a probability measure. -/
instance : IsProbabilityMeasure fairRootBit := by
  unfold fairRootBit
  infer_instance

private theorem fairRootBit_singleton (a : Fin 2) : fairRootBit {a} = (2 : ℝ≥0∞)⁻¹ := by
  unfold fairRootBit
  rw [uniformOn_univ, Fintype.card_fin]
  simp

/-- The product law of independent fair letters at the root addresses. -/
def fairRootLaw (I : Type*) : Measure (I → Fin 2) :=
  Measure.infinitePi (fun _ : I => fairRootBit)

/-- The fair root law has total mass one. -/
instance (I : Type*) : IsProbabilityMeasure (fairRootLaw I) := by
  unfold fairRootLaw
  infer_instance

/-- A finite prescription on distinct root addresses has one factor of
one half per queried address. -/
theorem fairRoot_cylinder {I : Type*} (Q : Finset I) (v : I → Fin 2) :
    fairRootLaw I {z | ∀ i ∈ Q, z i = v i} = ((2 : ℝ≥0∞)⁻¹)^Q.card := by
  have he : {z | ∀ i ∈ Q, z i = v i} = Set.pi (Q : Set I) (fun i => {v i}) := by
    ext z
    rfl
  rw [he]
  unfold fairRootLaw
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (v i))]
  simp only [fairRootBit_singleton, Finset.prod_const]

/-- Prescribing a new finite word multiplies the mass of consistent
older root assignments by the word's fair cylinder mass. -/
theorem fairRoot_query_mass {I A B : Type*} [DecidableEq I] [Fintype A] [Fintype B]
    (old : A → I) (fresh : B → I) (u : A → Fin 2) (v : B → Fin 2)
    (hfresh : Function.Injective fresh) (hdisj : ∀ a b, old a ≠ fresh b) :
    fairRootLaw I {z | (∀ a, z (old a) = u a) ∧ (∀ b, z (fresh b) = v b)} =
      fairRootLaw I {z | ∀ a, z (old a) = u a} * ((2 : ℝ≥0∞)⁻¹)^(Fintype.card B) := by
  classical
  by_cases hu : ∃ z : I → Fin 2, ∀ a, z (old a) = u a
  · obtain ⟨z₀,hz₀⟩ := hu
    let U := Finset.univ.image old
    let V := Finset.univ.image fresh
    let w (i : I) := if hi : ∃ b, fresh b = i then v (Classical.choose hi) else z₀ i
    have hU : {z : I → Fin 2 | ∀ a, z (old a) = u a} = {z | ∀ i ∈ U, z i = z₀ i} := by
      ext z
      constructor
      · intro hz i hi
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
        exact (hz a).trans (hz₀ a).symm
      · intro hz a
        exact (hz (old a) (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)).trans (hz₀ a)
    have hwU (a : A) : w (old a) = z₀ (old a) := by
      have hno : ¬ ∃ b, fresh b = old a := fun ⟨b,hb⟩ => hdisj a b hb.symm
      simp only [w, dite_eq_right hno]
    have hwV (b : B) : w (fresh b) = v b := by
      have hex : ∃ j, fresh j = fresh b := ⟨b,rfl⟩
      unfold w
      rw [dite_eq_left hex, hfresh (Classical.choose_spec hex)]
    have hUV : {z : I → Fin 2 | (∀ a, z (old a) = u a) ∧ (∀ b, z (fresh b) = v b)} =
        {z | ∀ i ∈ U ∪ V, z i = w i} := by
      ext z
      constructor
      · rintro ⟨ho,hv⟩ i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
          rw [hwU, hz₀]
          exact ho a
        · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
          rw [hwV]
          exact hv b
      · intro h
        constructor
        · intro a
          rw [← hz₀ a, ← hwU a]
          exact h _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
            ⟨a,Finset.mem_univ _,rfl⟩)))
        · intro b
          rw [← hwV b]
          exact h _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨b,Finset.mem_univ _,rfl⟩)))
    have hd : Disjoint U V := Finset.disjoint_left.mpr (by
      intro i hi hj
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
      obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hj
      exact hdisj a b (ha.trans hb.symm))
    have hv : V.card = Fintype.card B := by
      dsimp only [V]
      rw [Finset.card_image_of_injective _ hfresh, Finset.card_univ]
    rw [hUV,hU,fairRoot_cylinder,fairRoot_cylinder,Finset.card_union_of_disjoint hd,hv,pow_add]
  · have hleft : {z : I → Fin 2 | (∀ a, z (old a) = u a) ∧ (∀ b, z (fresh b) = v b)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hu ⟨z,hz.1⟩
    have hright : {z : I → Fin 2 | ∀ a, z (old a) = u a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hu ⟨z,hz⟩
    rw [hleft,hright,measure_empty,zero_mul]

/-- An injective finite address map reads a product fair word. -/
theorem fairRoot_injective_mass {I B : Type*} [DecidableEq I] [Fintype B]
    (addr : B → I) (val : B → Fin 2) (haddr : Function.Injective addr) :
    fairRootLaw I {z | ∀ i, z (addr i) = val i} = ((2 : ℝ≥0∞)⁻¹)^(Fintype.card B) := by
  let a : Fin 0 → I := Fin.elim0
  let v : Fin 0 → Fin 2 := Fin.elim0
  have H := fairRoot_query_mass a addr v val haddr (fun i _ => Fin.elim0 i)
  have he : {z : I → Fin 2 | ∀ i : Fin 0, z (a i) = v i} = Set.univ := by
    ext z
    exact ⟨fun _ => Set.mem_univ _, fun _ i => Fin.elim0 i⟩
  have he' : {z : I → Fin 2 | (∀ i : Fin 0, z (a i) = v i) ∧ ∀ i, z (addr i) = val i} =
      {z | ∀ i, z (addr i) = val i} := by
    ext z
    exact ⟨fun h => h.2, fun h => ⟨fun i => Fin.elim0 i,h⟩⟩
  simpa only [he,he',measure_univ,one_mul] using H

end
end Agafonov.Algthermo.Heads
