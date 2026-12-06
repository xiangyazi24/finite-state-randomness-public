module
public import Agafonov.Algthermo.Heads.SelectorCausalFootprint
public import Agafonov.Algthermo.Heads.StoppedReplayMass
@[expose] public section

/-!
# Fair causal words and finite tests of selection duration

In the duration estimate of *Selection-based multi-head
Kamae–Weiss* (§3.9.3), independent selected and discarded
streams give the uniform law of the physical input word.
This includes tests for a prescribed rank at a given time.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Any test of a finite causal word has the fraction of accepted
uniform physical words, provided all roots of both streams are distinct. -/
theorem selectorCausalWord_event_mass {q : ℕ} {I : Type*} [DecidableEq I]
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (n : ℕ) (test : List (Fin 2) → Prop) :
    fairRootLaw I {x | test (selectorCausalWord S s (x ∘ a) (x ∘ b) n)} =
      rootTestFraction (fun w : Fin n → Fin 2 => test (List.ofFn w)) := by
  let F (x : I → Fin 2) := selectorCausalWord S s (x ∘ a) (x ∘ b) n
  let W := (Finset.univ : Finset (Fin n → Fin 2)).filter (fun w => test (List.ofFn w))
  let C (w : Fin n → Fin 2) : Set (I → Fin 2) := {x | F x = List.ofFn w}
  let pad (w : Fin n → Fin 2) (i : ℕ) := if hi : i < n then w ⟨i,hi⟩ else 0
  have hpad (w : Fin n → Fin 2) : prefixList (pad w) n = List.ofFn w := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [prefixList,pad]
  have hm (w : Fin n → Fin 2) : fairRootLaw I (C w) = ((2 : ℝ≥0∞)⁻¹)^n := by
    unfold C F
    rw [← hpad]
    exact selectorCausalWord_root_uniform S s a b ha hb hab (pad w) n
  have hmeas (w : Fin n → Fin 2) : MeasurableSet (C w) := by
    let read := selectorQueryIndex S s a b
    have he : C w = {x | ∀ i : Fin n, x (read (prefixList (pad w) i.val)) = pad w i.val} := by
      unfold C F read
      rw [← hpad]
      simp_rw [← selectorQueryWord_eq_causalWord]
      exact causalRootCylinder_eq (selectorQueryIndex S s a b) (pad w) n
    rw [he,show {x : I → Fin 2 | ∀ i : Fin n, x (read (prefixList (pad w) i.val)) = pad w i.val} =
      ⋂ i : Fin n, (fun x : I → Fin 2 => x (read (prefixList (pad w) i.val))) ⁻¹' {pad w i.val} by ext x; simp]
    exact MeasurableSet.iInter (fun i : Fin n => by
      exact (measurable_pi_apply _ :
        Measurable (fun x : I → Fin 2 => x (read (prefixList (pad w) i.val)))) (measurableSet_singleton _))
  have hd : (W : Set (Fin n → Fin 2)).PairwiseDisjoint C := by
    intro v _ w _ h
    refine Set.disjoint_left.mpr (fun x hv hw => h ?_)
    have he : List.ofFn v = List.ofFn w := hv.symm.trans hw
    exact List.ofFn_injective he
  have hE : {x | test (F x)} = ⋃ w ∈ W, C w := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,C,W,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hx
      have hlen : (F x).length = n := selectorCausalWord_length S s _ _ _
      let w (i : Fin n) := (F x)[i.val]'(hlen.symm ▸ i.isLt)
      have hw : List.ofFn w = F x := by
        apply List.ext_getElem (by rw [List.length_ofFn,hlen])
        intro i hi _
        simp only [List.getElem_ofFn,w]
      exact ⟨w,hw.symm ▸ hx,hw.symm⟩
    · rintro ⟨w,hw,hx⟩
      rwa [hx]
  change fairRootLaw I {x | test (F x)} = _
  rw [hE,measure_biUnion_finset hd (fun w _ => hmeas w)]
  simp only [hm,Finset.sum_const,nsmul_eq_mul,rootTestFraction,W]

/-- On independent fair inputs, the physical word test for selection
rank and the causal test have identical finite probabilities. -/
theorem selectorCausalAtRank_mass {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (r n : ℕ) :
    fairRootLaw (ℕ ⊕ ℕ) {x | selectorCausalAtRank S s
      (x ∘ Sum.inl) (x ∘ Sum.inr) r n} =
      fairRootLaw ℕ {x | (S.select s (prefixList x n)).length = r ∧
        S.keep (S.run s (prefixList x n)) = true} := by
  let test (w : List (Fin 2)) := (S.select s w).length = r ∧ S.keep (S.run s w) = true
  let P : Set (ℕ → Fin 2) := Set.univ
  have hP (x y : ℕ → Fin 2) (_ : ∀ i ∈ (∅ : Finset ℕ), x i = y i) : x ∈ P ↔ y ∈ P := Iff.rfl
  have hI : Function.Injective (fun i : Fin n => i.val) := fun i j h => Fin.ext h
  have h := fairRoot_finiteEvent_test ∅ P hP (fun i : Fin n => i.val) hI
    (fun i => Finset.notMem_empty i.val) (fun w => test (List.ofFn w))
  rw [show fairRootLaw ℕ {x | test (prefixList x n)} =
    rootTestFraction (fun w : Fin n → Fin 2 => test (List.ofFn w)) by
      simpa only [P,Set.univ_inter,measure_univ,one_mul,rootTestFraction,prefixList] using h]
  exact selectorCausalWord_event_mass S s Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) n test

end
end Agafonov.Algthermo.Heads
