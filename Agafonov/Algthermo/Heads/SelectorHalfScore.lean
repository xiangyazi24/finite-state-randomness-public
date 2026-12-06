module
public import Agafonov.Algthermo.Heads.SelectorSparseScore
public import Agafonov.Algthermo.Heads.SelectorStageRawCells
@[expose] public section

/-!
# Sparse cursor lag generated in the raw half-stage

For the witness in *Selection-based multi-head Kamae–Weiss*
(§3.14.16), sparse tested mismatches on the raw first half
supply a linear copy lag. Noise of a signed predictable score
is sublinear, whereas every fixed positive density of selected
pairs supplies a linear number of tests.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- The signed score through any retained rank is determined by
the count of tested completed pairs and their mismatches. -/
theorem sparseSelectorReward_prefix_eq (P : ℕ) (y : ℕ → Fin 2) (r : ℕ) :
    (∑ i ∈ Finset.range r, sparseSelectorReward P y i) =
      (retained (fun j => j%P = 0) (r/2) : ℝ)-2*(sparseSelectorMisses P y (r/2) : ℝ) := by
  have H := sparseSelectorReward_eq_missCount P y (r/2)
  rcases Nat.mod_two_eq_zero_or_one r with hr|hr
  · rwa [show 2*(r/2) = r by omega] at H
  · rw [show r = 2*(r/2)+1 by omega,Finset.sum_range_succ]
    have hz : sparseSelectorReward P y (2*(r/2)) = 0 := by
      unfold sparseSelectorReward
      exact ite_eq_right (fun hn => by have := hn.1; omega)
    rw [hz,add_zero]
    simpa only [show (2*(r/2)+1)/2 = r/2 by omega] using H

private theorem testedPairCount_interval (P : ℕ) (hP : 0 < P) (a b : ℕ) (hab : a ≤ b) :
    ((b-a)/P-1 : ℕ) ≤ retained (fun j => j%P = 0) b-retained (fun j => j%P = 0) a := by
  let F (j : ℕ) : Prop := j%P = 0
  have H := sparseSelector_testCount_lower P hP a (b-a)
  rw [Nat.add_sub_of_le hab] at H
  have he : ((Finset.Ico a b).filter F).card = retained F b-retained F a := by
    have hh : (Finset.range a).filter F ⊆ (Finset.range b).filter F :=
      Finset.filter_subset_filter _ (Finset.range_mono hab)
    have hs : ((Finset.range b).filter F) \ ((Finset.range a).filter F) = (Finset.Ico a b).filter F := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      omega
    rw [← hs,Finset.card_sdiff_of_subset hh]
    have hcard (n : ℕ) : ((Finset.range n).filter F).card = retained F n := by
      unfold retained
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter]
    rw [hcard b,hcard a]
  exact he ▸ H

/-- Across an entire interval where the score gain is small,
the tested-pair mismatch clock must grow at a linear rate. -/
theorem sparseSelectorMisses_of_small_score (P : ℕ) (hP : 0 < P) (y : ℕ → Fin 2)
    (a b : ℕ) (hab : a ≤ b) (E : ℝ)
    (hscore : (∑ i ∈ Finset.range b, sparseSelectorReward P y i)-
      (∑ i ∈ Finset.range a, sparseSelectorReward P y i) ≤ E) :
    ((b : ℝ)-a)/(4*(P : ℝ))-2-E/2 ≤ sparseSelectorMisses P y (b/2) := by
  have hdiv : a/2 ≤ b/2 := Nat.div_le_div_right hab
  have hc := testedPairCount_interval P hP (a/2) (b/2) hdiv
  have hd : (b/2-a/2 : ℕ) ≤ ((b/2-a/2)/P+1)*P := by
    have h := Nat.mod_add_div (b/2-a/2) P
    have hlt := Nat.mod_lt (b/2-a/2) hP
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_comm P ((b/2-a/2)/P)] at h
    omega
  have hb : b ≤ 2*(b/2)+1 := by omega
  have ha : 2*(a/2) ≤ a := by omega
  have hcount : (b/2-a/2 : ℕ) ≤ ((retained (fun j => j%P = 0) (b/2)-
      retained (fun j => j%P = 0) (a/2))+2)*P := by
    exact hd.trans (Nat.mul_le_mul_right P (by omega))
  have hcnt : ((b/2 : ℕ) : ℝ)-(a/2 : ℕ) ≤
      ((retained (fun j => j%P = 0) (b/2) : ℝ)-retained (fun j => j%P = 0) (a/2)+2)*(P : ℝ) := by
    have H : ((b/2-a/2 : ℕ) : ℝ) ≤
        (((retained (fun j => j%P = 0) (b/2)-retained (fun j => j%P = 0) (a/2)+2 : ℕ) : ℝ) * (P : ℝ)) := by
      exact_mod_cast hcount
    rw [Nat.cast_sub hdiv,Nat.cast_add,Nat.cast_sub (retainedMonotone _ hdiv)] at H
    exact H
  have h₀ : (b : ℝ) ≤ 2*(b/2 : ℕ)+1 := by exact_mod_cast hb
  have h₁ : (2 : ℝ)*(a/2 : ℕ) ≤ a := by exact_mod_cast ha
  have hP' : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have ht : ((b : ℝ)-a)/(2*(P : ℝ))-4 ≤
      (retained (fun j => j%P = 0) (b/2) : ℝ)-retained (fun j => j%P = 0) (a/2) := by
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (by positivity : 0 < 2*(P : ℝ))).2
    nlinarith only [hcnt,h₀,h₁,hP']
  rw [sparseSelectorReward_prefix_eq,sparseSelectorReward_prefix_eq] at hscore
  have hnonneg : 0 ≤ (sparseSelectorMisses P y (a/2) : ℝ) := by positivity
  have he : ((b : ℝ)-a)/(2*(P : ℝ)) = 2*(((b : ℝ)-a)/(4*(P : ℝ))) := by ring
  rw [he] at ht
  linarith only [ht,hscore,hnonneg]

/-- The predictor never receives a copied test during the
first half of an active geometric stage. -/
theorem selectorGatedTape_firstHalf_noTest {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (i : ℕ) (ha : corridorStageStart K j ≤ i) (hm : i < corridorStageStart K j+corridorStageWidth K j/2) :
    ¬ selectorCopiedTest R K M P (prefixList (selectorGatedTape R K M P u raw) i) := by
  have hpow : Monotone (fun i : ℕ => K^i) := (pow_right_strictMono₀ (by omega : 1 < K)).monotone
  have H : selectorGatedCopy R K M P (prefixList (selectorGatedTape R K M P u raw) i) = none := by
    apply selectorGatedCopy_eq_none
    rw [prefix_length]
    intro l
    rcases lt_trichotomy l j with h|h|h
    · exact Or.inr ((selectorStageEnd_le_next K l hK).trans ((hpow (by omega : l+2 ≤ j+1)).trans ha))
    · subst l
      exact Or.inl hm
    · exact Or.inl (hm.trans_le ((Nat.add_le_add (hpow (Nat.succ_le_succ h.le))
        (Nat.div_le_div_right (hpow h.le)))))
  intro hc
  simp only [selectorCopiedTest,H,Option.isSome_none,Bool.false_eq_true,false_and] at hc

end Agafonov.Algthermo.Heads
