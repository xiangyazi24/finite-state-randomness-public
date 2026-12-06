module
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# A root unread by a finite test stays fair

The masked alarms of the adaptive three-head separation (§4) query an
(A)-root that the current decision has not read. The decision may be
an arbitrary finite predicate of the earlier flags. Partitioning by
their finite words gives the same one-half factor in every cylinder.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- A test determined by finitely many discrete root letters is a
measurable event on the product space. -/
theorem measurableSet_of_finite_root_read {I : Type*} [DecidableEq I]
    (Q : Finset I) (P : Set (I → Fin 2))
    (hP : ∀ x y : I → Fin 2, (∀ i ∈ Q, x i = y i) → (x ∈ P ↔ y ∈ P)) :
    MeasurableSet P := by
  let X (z : I → Fin 2) (i : Q) := z i.val
  let pad (w : Q → Fin 2) (i : I) := if hi : i ∈ Q then w ⟨i,hi⟩ else 0
  have hE : P = X ⁻¹' {w | pad w ∈ P} := by
    ext z
    exact hP _ _ (fun i hi => by simp [X,pad,hi])
  rw [hE]
  exact (Measurable.of_eval (fun i => measurable_pi_apply i.val))
    (Set.toFinite _).measurableSet

/-- A predicate determined by a fixed finite set of roots has its
probability halved when it also prescribes a new root's symbol. -/
theorem fairRoot_finiteEvent_letter {I : Type*} [DecidableEq I] (Q : Finset I)
    (P : Set (I → Fin 2)) (hP : ∀ x y : I → Fin 2, (∀ i ∈ Q, x i = y i) → (x ∈ P ↔ y ∈ P))
    (t : I) (ht : t ∉ Q) (a : Fin 2) :
    fairRootLaw I (P ∩ {x | x t = a}) = fairRootLaw I P * (2 : ℝ≥0∞)⁻¹ := by
  let X (z : I → Fin 2) (i : Q) := z i.val
  let pad (w : Q → Fin 2) (i : I) := if hi : i ∈ Q then w ⟨i,hi⟩ else 0
  let B : Finset (Q → Fin 2) := Finset.univ.filter (fun w => pad w ∈ P)
  let C (w : Q → Fin 2) := {z | X z = w}
  let D : Set (I → Fin 2) := {x | x t = a}
  have hx (z : I → Fin 2) : z ∈ P ↔ X z ∈ B := by
    rw [show X z ∈ B ↔ pad (X z) ∈ P by simp [B]]
    exact hP _ _ (fun i hi => by simp [pad,X,hi])
  have hP' : P = ⋃ w ∈ B, C w := by
    ext z
    simp only [Set.mem_iUnion, C, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨X z,(hx z).1 h,rfl⟩
    · rintro ⟨w,hw,he⟩
      exact (hx z).2 (he.symm ▸ hw)
  have hD : D = (fun z => z t) ⁻¹' {a} := rfl
  have hPD : P ∩ D = ⋃ w ∈ B, C w ∩ D := by
    ext z
    simp only [hP', Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨w,hw,hc⟩,hd⟩
      exact ⟨w,hw,hc,hd⟩
    · rintro ⟨w,hw,hc,hd⟩
      exact ⟨⟨w,hw,hc⟩,hd⟩
  have hmX : Measurable X := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hmC (w : Q → Fin 2) : MeasurableSet (C w) := hmX (measurableSet_singleton _)
  have hmD : MeasurableSet D := by rw [hD]; exact measurable_pi_apply t (measurableSet_singleton _)
  have hc : (B : Set (Q → Fin 2)).PairwiseDisjoint C := by
    intro w _ v _ hneq
    exact Set.disjoint_left.mpr (fun z hz hz' => hneq (hz.symm.trans hz'))
  have hd : (B : Set (Q → Fin 2)).PairwiseDisjoint (fun w => C w ∩ D) := by
    intro w hw v hv hneq
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hc hw hv hneq)
  have hrow (w : Q → Fin 2) :
      fairRootLaw I (C w ∩ D) = fairRootLaw I (C w) * (2 : ℝ≥0∞)⁻¹ := by
    have H := fairRoot_query_mass (fun i : Q => i.val) (fun _ : Unit => t) w (fun _ => a)
      (fun i j _ => Subsingleton.elim i j) (fun i _ h => ht (h ▸ i.property))
    have hL : {z | (∀ i : Q, z i.val = w i) ∧ (∀ _ : Unit, z t = a)} = C w ∩ D := by
      ext z
      exact ⟨fun h => ⟨funext h.1,h.2 ()⟩, fun h => ⟨congrFun h.1,fun _ => h.2⟩⟩
    have hR : {z | ∀ i : Q, z i.val = w i} = C w := by
      ext z
      exact ⟨funext, congrFun⟩
    simpa only [hL,hR,Fintype.card_unit,pow_one] using H
  change fairRootLaw I (P ∩ D) = _
  rw [hPD, hP', measure_biUnion_finset hd (fun i _ => (hmC i).inter hmD),
    measure_biUnion_finset hc (fun i _ => hmC i), Finset.sum_mul]
  exact Finset.sum_congr rfl (fun w _ => hrow w)

end
end Agafonov.Algthermo.Heads
