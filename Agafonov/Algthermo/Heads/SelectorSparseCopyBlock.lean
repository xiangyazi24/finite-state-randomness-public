module
public import Agafonov.Algthermo.Heads.SelectorSparseScore
@[expose] public section

/-!
# Tested copies within a separated adaptive stage

For the adaptive witness in *Selection-based multi-head
Kamae–Weiss* (§3.14.16), the fresh first-half supply places
the cached even bit in the source interval. The lag at its
midpoint enables a consecutive block of copies in the front
interval, and the fixed test period samples that block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

private theorem retained_between_selected (P : ℕ → Prop) (t a b : ℕ) (ht : P t)
    (ha : retained P a ≤ retained P t) (hb : retained P t < retained P b) : a ≤ t ∧ t < b := by
  have hm (i j : ℕ) (hij : i ≤ j) : retained P i ≤ retained P j := by
    have h := (retainedIntervalBound P i (j-i)).1
    rwa [Nat.add_sub_of_le hij] at h
  refine ⟨?_,?_⟩
  · by_contra! h
    have H := hm (t+1) a (Nat.succ_le_of_lt h)
    rw [retained_succ,ite_eq_left ht] at H
    omega
  · by_contra! h
    exact (not_le_of_gt hb) (hm b t h)

/-- The actual gated copy law writes a consecutive interval of
odd ranks, bounded by the midpoint lag and by the available
selected ranks in the second half. -/
theorem selectorSparseCopyBlock {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j d : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (fresh : ℕ → Fin 2) :
    let x := selectorGatedTape R K M P u fresh
    let y := output x (adaptiveFlag R x)
    let a := corridorStageStart K j
    let mid := a+corridorStageWidth K j/2
    let stop := a+corridorStageWidth K j
    let p := retained (adaptiveFlag R x) mid/2
    u.length ≤ mid → PositiveDensity (adaptiveFlag R x) → corridorStageGate K M j ((R.run x a).2 0) →
      retained (adaptiveFlag R x) a ≤ 2*sparseSelectorSource P y p →
      d ≤ sparseSelectorMisses P y p → 2*(p+d) ≤ retained (adaptiveFlag R x) stop →
      ∀ k < d, let r := 2*(p+k)+1
        ∃ t, mid ≤ t ∧ t < stop ∧ adaptiveFlag R x t ∧ retained (adaptiveFlag R x) t = r ∧
          selectorGatedCopy R K M P (prefixList x t) = some (y (2*sparseSelectorSource P y (p+k))) ∧
          y r = y (2*sparseSelectorSource P y (p+k)) := by
  intro x y a mid stop p hprefix hdensity hgate hsource hlag hcount
  let F := adaptiveFlag R x
  change retained F a ≤ 2*sparseSelectorSource P y p at hsource
  change 2*(p+d) ≤ retained F stop at hcount
  let Good (k : ℕ) := ∃ t, mid ≤ t ∧ t < stop ∧ F t ∧ retained F t = 2*(p+k)+1 ∧
    selectorGatedCopy R K M P (prefixList x t) = some (y (2*sparseSelectorSource P y (p+k))) ∧
    y (2*(p+k)+1) = y (2*sparseSelectorSource P y (p+k))
  have H (k : ℕ) : k < d → Good k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let r := 2*(p+k)+1
      have hp (i : ℕ) (hi : i < k) : y (2*(p+i)+1) = y (2*sparseSelectorSource P y (p+i)) :=
        (ih i hi (hi.trans hk)).choose_spec.2.2.2.2.2
      have hmove := (sparseSelectorSource_on_copy_interval P y p k hp).2
      have hleft : retained F a ≤ 2*sparseSelectorSource P y (p+k) := by
        rw [hmove]
        omega
      have hright : 2*sparseSelectorSource P y (p+k) < retained F mid := by
        rw [hmove]
        have hp' : p = retained F mid/2 := rfl
        have hl := sparseSelectorMisses_le_pair P y p
        unfold sparseSelectorSource
        omega
      obtain ⟨t,hflag,hr⟩ := positiveDensity_rank_exists F hdensity r
      have hmid : retained F mid ≤ retained F t := by
        have hp' : p = retained F mid/2 := rfl
        unfold r at hr
        omega
      have hstop : retained F t < retained F stop := by
        unfold r at hr
        omega
      obtain ⟨ht,he⟩ := retained_between_selected F t mid stop hflag hmid hstop
      have H := selectorGatedTape_selected_copy R K M P j t hK u fresh (hprefix.trans ht) ht he
        hgate hflag (by rw [hr]; unfold r; omega)
      have hdiv : r/2 = p+k := by unfold r; omega
      change (retained F a ≤ 2*sparseSelectorSource P y (retained F t/2) →
        2*sparseSelectorSource P y (retained F t/2) < retained F mid → _) at H
      rw [hr,hdiv] at H
      exact ⟨t,ht,he,hflag,hr,(H hleft hright).1,(H hleft hright).2⟩
  exact H

/-- An actual matching tested copy contributes to the pre-read
copy count used in the output capital estimate. -/
theorem selectorCopiedTest_of_matching_rank {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (x : ℕ → Fin 2) (t i : ℕ)
    (hflag : adaptiveFlag R x t) (hr : retained (adaptiveFlag R x) t = 2*i+1) (hP : i%P = 0)
    (hcopy : (selectorGatedCopy R K M P (prefixList x t)).isSome)
    (hmatch : let y := output x (adaptiveFlag R x); y (2*i+1) = y (2*sparseSelectorSource P y i)) :
    selectorCopiedTest R K M P (prefixList x t) := by
  have H := selectorSparseNext_reward R P x t
  change _ = (if adaptiveFlag R x t then _ else 0) at H
  rw [ite_eq_left hflag,hr,sparseSelectorReward] at H
  have hhalf : (2*i+1)/2 = i := by omega
  rw [hhalf,ite_eq_left ⟨by omega,hP⟩,ite_eq_left hmatch] at H
  refine ⟨hcopy,?_⟩
  cases h : selectorSparseNext R P (prefixList x t) with
  | none => simp [h] at H
  | some b => simp

/-- Tested odd ranks in the copied block give distinct
physical times in the prefix ending at the stage cutoff. -/
theorem selectorSparseCopyBlock_test_count {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (hP : 0 < P) (x : ℕ → Fin 2) (initial stop p d : ℕ)
    (hblock : ∀ j < d, ∃ t, initial ≤ t ∧ t < stop ∧ adaptiveFlag R x t ∧
      retained (adaptiveFlag R x) t = 2*(p+j)+1 ∧
      (selectorGatedCopy R K M P (prefixList x t)).isSome ∧
      let y := output x (adaptiveFlag R x)
      y (2*(p+j)+1) = y (2*sparseSelectorSource P y (p+j))) :
    d/P-1 ≤ ((Finset.range (stop-initial)).filter
      (fun j => selectorCopiedTest R K M P (prefixList x (initial+j)))).card := by
  let A := (Finset.Ico p (p+d)).filter (fun i => i%P = 0)
  have hA (i : A) : p ≤ i.val ∧ i.val < p+d := Finset.mem_Ico.mp (Finset.mem_filter.mp i.property).1
  have ht (i : A) : ∃ t, initial ≤ t ∧ t < stop ∧ adaptiveFlag R x t ∧
      retained (adaptiveFlag R x) t = 2*i.val+1 ∧
      (selectorGatedCopy R K M P (prefixList x t)).isSome ∧
      let y := output x (adaptiveFlag R x); y (2*i.val+1) = y (2*sparseSelectorSource P y i.val) := by
    have hi := hA i
    have H := hblock (i.val-p) (by omega)
    rwa [Nat.add_sub_of_le hi.1] at H
  choose t ht₁ ht₂ hf hr hc he using ht
  let f (i : A) := t i-initial
  have hinj : Function.Injective f := by
    intro i j h
    have htt : t i = t j := by unfold f at h; have := ht₁ i; have := ht₁ j; omega
    apply Subtype.ext
    have Hi := hr i
    rw [htt,hr j] at Hi
    omega
  have hsub : Finset.univ.image f ⊆ (Finset.range (stop-initial)).filter
      (fun j => selectorCopiedTest R K M P (prefixList x (initial+j))) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    have hIt : f i < stop-initial := by unfold f; have := ht₁ i; have := ht₂ i; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hIt,?_⟩
    unfold f
    rw [Nat.add_sub_of_le (ht₁ i)]
    exact selectorCopiedTest_of_matching_rank R K M P x (t i) i.val (hf i) (hr i)
      (Finset.mem_filter.mp i.property).2 (hc i) (he i)
  calc
    _ ≤ A.card := sparseSelector_testCount_lower P hP p d
    _ = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe]
    _ ≤ _ := Finset.card_le_card hsub

end
end Agafonov.Algthermo.Heads
