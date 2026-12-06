module
public import Agafonov.Algthermo.Heads.StoppedReplayMass
@[expose] public section

/-!
# Joint tests of two independent finite root vectors

In the causal window estimate of *Selection-based multi-head
Kamae–Weiss* (§3.9.3), averaging over the copied vector and the
fresh coordinates restores the ordinary fair-word probability.
The address sets in this reindexed experiment are disjoint.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- A joint test on two disjoint injectively addressed vectors is
the uniform average of the conditional fair fractions. -/
theorem fairRoot_twoVectors_test {I : Type*} [DecidableEq I] {d n : ℕ}
    (a : Fin d → I) (b : Fin n → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (test : (Fin d → Fin 2) → (Fin n → Fin 2) → Prop) :
    fairRootLaw I {z | test (fun i => z (a i)) (fun j => z (b j))} =
      ((2 : ℝ≥0∞)⁻¹)^d*(∑ v : Fin d → Fin 2, rootTestFraction (test v)) := by
  let P (v : Fin d → Fin 2) : Set (I → Fin 2) := {z | ∀ i, z (a i) = v i}
  let T (v : Fin d → Fin 2) : Set (I → Fin 2) := {z | test v (fun j => z (b j))}
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  let E (v : Fin d → Fin 2) := P v ∩ T v
  have hP (v : Fin d → Fin 2) (x y : I → Fin 2) (h : ∀ i ∈ A, x i = y i) : x ∈ P v ↔ y ∈ P v := by
    have H (i : Fin d) := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [P,Set.mem_ofPred_eq,H]
  have hT (v : Fin d → Fin 2) (x y : I → Fin 2) (h : ∀ i ∈ B, x i = y i) : x ∈ T v ↔ y ∈ T v := by
    have H : (fun j => x (b j)) = fun j => y (b j) := funext (fun j =>
      h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    simp only [T,Set.mem_ofPred_eq,H]
  have hrow (v : Fin d → Fin 2) :
      fairRootLaw I (E v) = ((2 : ℝ≥0∞)⁻¹)^d * rootTestFraction (test v) := by
    rw [show fairRootLaw I (E v) = fairRootLaw I (P v)*rootTestFraction (test v) from
      fairRoot_finiteEvent_test A _ (hP v) b hb (fun j he => by
        obtain ⟨i,_,h⟩ := Finset.mem_image.mp he
        exact hab i j h) (test v)]
    have H := fairRoot_injective_mass a v ha
    simpa only [P,Fintype.card_fin] using congrArg (fun x => x*rootTestFraction (test v)) H
  have hE : {z | test (fun i => z (a i)) (fun j => z (b j))} = ⋃ v, E v := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,E,P,T]
    exact ⟨fun h => ⟨_,fun _ => rfl,h⟩,fun ⟨v,hv,h⟩ => (funext hv).symm ▸ h⟩
  have hd : Pairwise (fun u v : Fin d → Fin 2 => Disjoint (E u) (E v)) := by
    intro u v hne
    exact Set.disjoint_left.mpr (fun _ hu hv => hne ((funext hu.1).symm.trans (funext hv.1)))
  have hm (v : Fin d → Fin 2) : MeasurableSet (E v) :=
    (measurableSet_of_finite_root_read A _ (hP v)).inter (measurableSet_of_finite_root_read B _ (hT v))
  rw [hE,measure_iUnion hd hm,tsum_fintype]
  simp only [hrow,Finset.mul_sum]

/-- Splitting a single vector into two intervals leaves the two
intervals independently uniform. -/
theorem rootTestFraction_split {d n : ℕ}
    (test : (Fin d → Fin 2) → (Fin n → Fin 2) → Prop) :
    rootTestFraction (fun w : Fin (d+n) → Fin 2 =>
      test (fun i => w (i.castAdd n)) (fun j => w (j.natAdd d))) =
      ((2 : ℝ≥0∞)⁻¹)^d*(∑ u : Fin d → Fin 2, rootTestFraction (test u)) := by
  let A (i : Fin d) := i.castAdd n
  let B (j : Fin n) := j.natAdd d
  let E (w : Fin (d+n) → Fin 2) : Prop := test (w ∘ A) (w ∘ B)
  have hE : fairRootLaw (Fin (d+n)) {w | E w} = rootTestFraction E := by
    have H := fairRoot_finiteEvent_test (∅ : Finset (Fin (d+n))) Set.univ
      (fun _ _ _ => Iff.rfl) id Function.injective_id (fun i => Finset.notMem_empty i) E
    simpa only [id,Set.univ_inter,measure_univ,one_mul,rootTestFraction] using H
  rw [show rootTestFraction (fun w : Fin (d+n) → Fin 2 =>
    test (fun i => w (i.castAdd n)) (fun j => w (j.natAdd d))) = rootTestFraction E from rfl,← hE]
  apply fairRoot_twoVectors_test A B
  · intro i j h
    exact Fin.ext (congrArg (fun k : Fin (d+n) => k.val) h)
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun k : Fin (d+n) => k.val) h))
  · intro i j h
    have H := congrArg (fun k : Fin (d+n) => k.val) h
    change i.val = d+j.val at H
    omega

end
end Agafonov.Algthermo.Heads
