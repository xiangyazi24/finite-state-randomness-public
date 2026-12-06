module
public import Agafonov.Algthermo.Heads.SelectorFreeStreamLaw
@[expose] public section

/-!
# Fair complete-step tests on adaptive corridor worlds

For the paired free recursion in *Selection-based multi-head
Kamae–Weiss* (§3.14), a finite test of the complete history has
the same bound as that test on consecutive pairs of fair bits.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private def pairedLabels (z : ℕ → Fin 2) (i : ℕ) : Fin 2 × Fin 2 := (z (2*i),z (2*i+1))

private theorem pairedLabels_cylinder (n : ℕ) (w : Fin n → Fin 2 × Fin 2) :
    fairRootLaw ℕ {z | prefixList (pairedLabels z) n = List.ofFn w} = ((2 : ℝ≥0∞)⁻¹)^(2*n) := by
  let a : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => 2*i.val) (fun i => 2*i.val+1)
  let v : Fin n ⊕ Fin n → Fin 2 := Sum.elim (fun i => (w i).1) (fun i => (w i).2)
  have ha : Function.Injective a := by
    rintro (i|i) (j|j) h
    · congr 1
      apply Fin.ext
      change 2*i.val = 2*j.val at h
      omega
    · change 2*i.val = 2*j.val+1 at h
      omega
    · change 2*i.val+1 = 2*j.val at h
      omega
    · congr 1
      apply Fin.ext
      change 2*i.val+1 = 2*j.val+1 at h
      omega
  have he : {z | prefixList (pairedLabels z) n = List.ofFn w} = {z | ∀ i, z (a i) = v i} := by
    ext z
    simp only [Set.mem_ofPred_eq,prefixList,List.ofFn_inj,funext_iff]
    constructor
    · intro h i
      cases i with
      | inl i => exact congrArg Prod.fst (h i)
      | inr i => exact congrArg Prod.snd (h i)
    · intro h i
      exact Prod.ext (h (.inl i)) (h (.inr i))
  rw [he]
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using fairRoot_injective_mass a v ha

/-- Any finite complete-history test for the free reader has
probability at most its fair two-bit word probability. -/
theorem selectorFreeWord_test_le {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (n : ℕ) (P : List (Fin 2 × Fin 2) → Prop) :
    fairRootLaw SelectorFreeRoots {x | P (causalPairWord (selectorFreeLeaderRoot R s parity)
      (selectorFreeTrailerRoot R s parity) x n)} ≤
      fairRootLaw ℕ {z | P (prefixList (fun i => (z (2*i),z (2*i+1))) n)} := by
  let W := Finset.univ.filter (fun w : Fin n → Fin 2 × Fin 2 => P (List.ofFn w))
  let xw (x : SelectorFreeRoots → Fin 2) :=
    causalPairWord (selectorFreeLeaderRoot R s parity) (selectorFreeTrailerRoot R s parity) x n
  let E (w : Fin n → Fin 2 × Fin 2) : Set (SelectorFreeRoots → Fin 2) := {x | xw x = List.ofFn w}
  let H (w : Fin n → Fin 2 × Fin 2) : Set (ℕ → Fin 2) := {z | prefixList (pairedLabels z) n = List.ofFn w}
  have he : {x | P (xw x)} ⊆ ⋃ w ∈ W, E w := by
    intro x hx
    have hl : (xw x).length = n := causalPairWord_length _ _ _ _
    let w := fun i : Fin n => (xw x)[i.val]'(hl.symm ▸ i.isLt)
    have hw : List.ofFn w = xw x := by
      apply List.ext_getElem (by rw [List.length_ofFn,hl])
      intro i _ _
      simp only [List.getElem_ofFn,w]
    have hW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw.symm ▸ hx⟩
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hW,hw.symm⟩⟩
  have hsub : (⋃ w ∈ W, H w) ⊆ {z | P (prefixList (pairedLabels z) n)} := by
    intro z hz
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hW,he⟩ := Set.mem_iUnion.mp hw
    change P (prefixList (pairedLabels z) n)
    rw [show prefixList (pairedLabels z) n = List.ofFn w from he]
    exact (Finset.mem_filter.mp hW).2
  have hd : (W : Set (Fin n → Fin 2 × Fin 2)).PairwiseDisjoint H := by
    intro w _ w' _ h
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact h (List.ofFn_injective (hz.symm.trans hz'))
  have hm (w : Fin n → Fin 2 × Fin 2) : MeasurableSet (H w) := by
    have h : Measurable (fun z : ℕ → Fin 2 => fun i : Fin n => pairedLabels z i.val) :=
      Measurable.of_eval (fun i => (measurable_pi_apply (2*i.val)).prodMk (measurable_pi_apply (2*i.val+1)))
    have he : H w = (fun z : ℕ → Fin 2 => fun i : Fin n => pairedLabels z i.val) ⁻¹' {w} := by
      ext z
      change List.ofFn (fun i : Fin n => pairedLabels z i.val) = List.ofFn w ↔ _
      simp only [List.ofFn_inj,Set.mem_preimage,Set.mem_singleton_iff]
    rw [he]
    exact h (measurableSet_singleton w)
  calc
    _ ≤ ∑ w ∈ W, fairRootLaw SelectorFreeRoots (E w) :=
      (measure_mono he).trans (measure_biUnion_finset_le _ _)
    _ = ∑ w ∈ W, fairRootLaw ℕ (H w) := by
      apply Finset.sum_congr rfl
      intro w _
      have hw : (List.ofFn w).length = n := List.length_ofFn
      have H' := selectorFreeWord_uniform R s parity (List.ofFn w)
      rw [hw] at H'
      exact H'.trans (pairedLabels_cylinder n w).symm
    _ ≤ _ := by
      rw [← measure_biUnion_finset hd (fun w _ => hm w)]
      exact measure_mono hsub

end
end Agafonov.Algthermo.Heads
