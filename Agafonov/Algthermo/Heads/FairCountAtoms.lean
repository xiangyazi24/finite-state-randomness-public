module
public import Agafonov.Algthermo.Heads.FairBinomialAtoms
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Mathlib.Data.Finset.Powerset
@[expose] public section

/-!
# Local mass of a sum of fair two-point choices

The occupancy and renewal arguments in the adaptive three-head
separation (§5) and *Selection-based multi-head Kamae–Weiss* (§3.9.3)
condition on which choices remain fair. A common nonzero displacement
per remaining choice reduces a point event to one fair binomial atom.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Number of ones in a finite binary word. -/
def finiteOneCount {n : ℕ} (w : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => w i = 1)).card

private theorem finiteOneCount_fiber_card (n k : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Fin 2 => finiteOneCount w = k)).card = n.choose k := by
  let ones (w : Fin n → Fin 2) := Finset.univ.filter (fun i => w i = 1)
  have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = n.choose k := by
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_bij (fun w _ => ones w)
  · intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hw).2⟩
  · intro u _ v _ h
    funext i
    have he := Iff.of_eq (congrArg (fun S : Finset (Fin n) => i ∈ S) h)
    simp only [ones,Finset.mem_filter,Finset.mem_univ,true_and] at he
    generalize u i = a at he ⊢
    generalize v i = b at he ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  · intro S hS
    let w (i : Fin n) : Fin 2 := if i ∈ S then 1 else 0
    have h : ones w = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [ones,w,hi]
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,h⟩
    change (ones w).card = k
    rw [h]
    exact (Finset.mem_powersetCard.mp hS).2

/-- The mass of a given count on independently addressed fair
letters is bounded by the corresponding binomial atom. -/
theorem fairRoot_count_atom_le {I : Type*} [DecidableEq I] {n : ℕ}
    (a : Fin n → I) (ha : Function.Injective a) (k : ℕ) :
    fairRootLaw I {z | finiteOneCount (fun i => z (a i)) = k} ≤
      ENNReal.ofReal (Real.sqrt (2/(n+1 : ℝ))) := by
  let B := Finset.univ.filter (fun w : Fin n → Fin 2 => finiteOneCount w = k)
  have he : {z : I → Fin 2 | finiteOneCount (fun i => z (a i)) = k} =
      ⋃ w ∈ B, {z : I → Fin 2 | (fun i => z (a i)) = w} := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · rintro ⟨w,hw,h⟩
      rw [h]
      exact (Finset.mem_filter.mp hw).2
  have hC (w : Fin n → Fin 2) :
      fairRootLaw I {z | (fun i => z (a i)) = w} = ((2 : ℝ≥0∞)⁻¹)^n := by
    have hset : {z : I → Fin 2 | (fun i => z (a i)) = w} = {z : I → Fin 2 | ∀ i, z (a i) = w i} :=
      Set.ext (fun _ => ⟨fun h => congrFun h,funext⟩)
    rw [hset]
    simpa only [Fintype.card_fin] using fairRoot_injective_mass a w ha
  rw [he]
  calc
    _ ≤ ∑ w ∈ B, fairRootLaw I {z | (fun i => z (a i)) = w} := measure_biUnion_finset_le _ _
    _ = (n.choose k : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^n := by
      simp only [hC,Finset.sum_const,nsmul_eq_mul,B,finiteOneCount_fiber_card]
    _ ≤ _ := by
      have H := ENNReal.ofReal_le_ofReal (fair_binomial_atom_le n k)
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,div_eq_mul_inv,ENNReal.inv_pow] at H
      exact H

/-- A fixed offset and a common nonzero signed displacement per
success preserve the same local-atom bound. -/
theorem fairRoot_linear_count_atom_le {I : Type*} [DecidableEq I] {n : ℕ}
    (a : Fin n → I) (ha : Function.Injective a) (base delta value : ℤ) (hδ : delta ≠ 0) :
    fairRootLaw I {z | base+delta*(finiteOneCount (fun i => z (a i)) : ℤ) = value} ≤
      ENNReal.ofReal (Real.sqrt (2/(n+1 : ℝ))) := by
  by_cases he : ∃ k : ℕ, base+delta*(k : ℤ) = value
  · obtain ⟨k,hk⟩ := he
    have hsub : {z : I → Fin 2 | base+delta*(finiteOneCount (fun i => z (a i)) : ℤ) = value} ⊆
        {z : I → Fin 2 | finiteOneCount (fun i => z (a i)) = k} := by
      intro z hz
      have H := add_left_cancel (hz.trans hk.symm)
      have H' := mul_left_cancel₀ hδ H
      exact_mod_cast H'
    exact (measure_mono hsub).trans (fairRoot_count_atom_le a ha k)
  · have hnil : {z : I → Fin 2 | base+delta*(finiteOneCount (fun i => z (a i)) : ℤ) = value} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun z hz =>
        he ⟨finiteOneCount (fun i => z (a i)),hz⟩)
    rw [hnil,measure_empty]
    positivity

end
end Agafonov.Algthermo.Heads
