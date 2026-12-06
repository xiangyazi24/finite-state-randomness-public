module
public import Agafonov.Algthermo.Heads.FairRootPredictable
@[expose] public section

/-!
# Fresh finite words on neutral fibers

In the blind separator's source fiber (§2.2) and the adaptive
corridor proof (§3.14), a fixed finite view leaves a disjoint
set of root letters free. Prescribing those letters multiplies
the original event mass by the uniform word mass.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- An event depending on a fixed finite set of roots is independent
of any prescribed word on disjoint injectively addressed roots. -/
theorem fairRoot_finiteEvent_word {I : Type*} [DecidableEq I] (Q : Finset I)
    (P : Set (I → Fin 2)) (hP : ∀ x y : I → Fin 2, (∀ i ∈ Q, x i = y i) → (x ∈ P ↔ y ∈ P))
    {n : ℕ} (a : Fin n → I) (v : Fin n → Fin 2)
    (ha : Function.Injective a) (hnew : ∀ i, a i ∉ Q) :
    fairRootLaw I (P ∩ {x | ∀ i, x (a i) = v i}) =
      fairRootLaw I P*((2 : ℝ≥0∞)⁻¹)^n := by
  induction n with
  | zero =>
    have h : {x : I → Fin 2 | ∀ i : Fin 0, x (a i) = v i} = Set.univ := by
      ext x
      exact ⟨fun _ => Set.mem_univ _,fun _ i => Fin.elim0 i⟩
    rw [h,Set.inter_univ,pow_zero,mul_one]
  | succ n ih =>
    let old (i : Fin n) := a i.castSucc
    let prev (i : Fin n) := v i.castSucc
    let E : Set (I → Fin 2) := P ∩ {x | ∀ i, x (old i) = prev i}
    let F := Q ∪ Finset.univ.image old
    let last := a (Fin.last n)
    have hE (x y : I → Fin 2) (h : ∀ i ∈ F, x i = y i) :
        x ∈ E ↔ y ∈ E := by
      constructor <;> rintro ⟨hp,hv⟩
      · exact ⟨(hP x y (fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)))).mp hp,
          fun i => (h (old i) (Finset.mem_union.mpr (Or.inr
            (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))).symm.trans (hv i)⟩
      · exact ⟨(hP x y (fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)))).mpr hp,
          fun i => (h (old i) (Finset.mem_union.mpr (Or.inr
            (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))).trans (hv i)⟩
    have hf : last ∉ F := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hnew (Fin.last n) h
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        have hh : i.castSucc = Fin.last n := ha hi
        have hnat := congrArg Fin.val hh
        exact i.isLt.ne hnat
    have he : P ∩ {x | ∀ i, x (a i) = v i} = E ∩ {x | x last = v (Fin.last n)} := by
      ext x
      constructor
      · rintro ⟨hP,h⟩
        exact ⟨⟨hP,fun i => h i.castSucc⟩,h (Fin.last n)⟩
      · rintro ⟨⟨hP,h⟩,hl⟩
        refine ⟨hP,?_⟩
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · exact hl
        · exact h a
    rw [he,fairRoot_finiteEvent_letter F E hE last hf]
    have hm : fairRootLaw I E = fairRootLaw I P*((2 : ℝ≥0∞)⁻¹)^n :=
      ih old prev (fun i j hh => Fin.ext (congrArg (fun t : Fin (n+1) => t.val) (ha hh)))
        (fun i => hnew i.castSucc)
    rw [hm,pow_succ,mul_assoc]

/-- The fair fraction of a finite test multiplies the mass of any
event determined by roots disjoint from the test's input vector. -/
theorem fairRoot_finiteEvent_test {I : Type*} [DecidableEq I] (Q : Finset I)
    (P : Set (I → Fin 2)) (hP : ∀ x y : I → Fin 2, (∀ i ∈ Q, x i = y i) → (x ∈ P ↔ y ∈ P))
    {n : ℕ} (a : Fin n → I) (ha : Function.Injective a) (hnew : ∀ i, a i ∉ Q)
    (test : (Fin n → Fin 2) → Prop) :
    fairRootLaw I (P ∩ {x | test (fun i => x (a i))}) =
      fairRootLaw I P *
        (((Finset.univ : Finset (Fin n → Fin 2)).filter test).card*((2 : ℝ≥0∞)⁻¹)^n) := by
  let B := (Finset.univ : Finset (Fin n → Fin 2)).filter test
  let E (v : Fin n → Fin 2) : Set (I → Fin 2) := P ∩ {x | ∀ i, x (a i) = v i}
  have hE : P ∩ {x | test (fun i => x (a i))} = ⋃ v ∈ B, E v := by
    ext x
    simp only [E,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iUnion,B,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨_,ht,hx,fun _ => rfl⟩
    · rintro ⟨v,hv,hx,he⟩
      exact ⟨hx,(funext he).symm ▸ hv⟩
  have hd : (B : Set (Fin n → Fin 2)).PairwiseDisjoint E := by
    intro v _ w _ hne
    exact Set.disjoint_left.mpr (fun _ hv hw => hne ((funext hv.2).symm.trans (funext hw.2)))
  have hm (v : Fin n → Fin 2) : MeasurableSet (E v) := by
    apply (measurableSet_of_finite_root_read Q P hP).inter
    rw [show {x : I → Fin 2 | ∀ i : Fin n, x (a i) = v i} =
      ⋂ i : Fin n, (fun x : I → Fin 2 => x (a i)) ⁻¹' {v i} by ext x; simp]
    exact MeasurableSet.iInter (fun i => by
      change MeasurableSet ((fun z : I → Fin 2 => z (a i)) ⁻¹' {v i})
      exact (measurable_pi_apply _ : Measurable (fun z : I → Fin 2 => z (a i)))
        (measurableSet_singleton _))
  rw [hE,measure_biUnion_finset hd (fun v _ => hm v)]
  simp only [E,fairRoot_finiteEvent_word Q P hP a _ ha hnew,Finset.sum_const,nsmul_eq_mul]
  ac_rfl

end
end Agafonov.Algthermo.Heads
