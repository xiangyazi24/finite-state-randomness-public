module
public import Agafonov.Algthermo.Heads.BlindStageSpeedLaw
@[expose] public section

/-!
# Maximal predictable disparity on a short source block

The copied-law visibility test of the restricted blind separator
(§2.4) replays one bounded predictable coefficient per source
center. The two-sided finite-word estimate applies simultaneously
at every prefix of the block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal

noncomputable section

/-- A fair block of length at most `d` has a two-sided maximal
tail, uniformly over all bounded predictable coefficient tables. -/
theorem blindPredictable_max_tail (d : ℕ)
    (c : List (Fin 2) → ℝ) (hc : ∀ u, |c u| ≤ 1) (b : ℝ) (hb : 0 < b) :
    fairRootLaw ℕ {x | ∃ n ≤ d,
      b < |predictableSignReward c [] (prefixList x n)|} ≤
      (2*(d+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(2*(d : ℝ)))) := by
  let μ := fairRootLaw ℕ
  let Q := ENNReal.ofReal (Real.exp (-b^2/(2*(d : ℝ))))
  let E (n : Fin (d+1)) : Set (ℕ → Fin 2) :=
    {x | b < |predictableSignReward c [] (prefixList x n.val)|}
  have htail (f : List (Fin 2) → ℝ) (hf : ∀ u, |f u| ≤ 1) (n : ℕ) (hn : n ≤ d) :
      μ {x | b < predictableSignReward f [] (prefixList x n)} ≤ Q := by
    by_cases hz : n = 0
    · subst n
      have H : {x | b < predictableSignReward f [] (prefixList x 0)} = ∅ := by
        ext x
        simp [prefix_zero,predictableSignReward,hb.not_gt]
      rw [H,measure_empty]
      exact zero_le
    · have hn₀ : 0 < n := Nat.pos_of_ne_zero hz
      rw [show μ {x | b < predictableSignReward f [] (prefixList x n)} =
        ENNReal.ofReal (Agafonov.wordProb n (fun w => b < predictableSignReward f [] (List.ofFn w))) from
          fairRoot_test_eq_wordProb n (fun w => b < predictableSignReward f [] (List.ofFn w))]
      apply ENNReal.ofReal_le_ofReal
      refine (predictableSignReward_upper_tail f hf n hn₀ b hb).trans (Real.exp_le_exp.mpr ?_)
      simp only [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)))
  have he (n : Fin (d+1)) : μ (E n) ≤ Q+Q := by
    let A := {x | b < predictableSignReward c [] (prefixList x n.val)}
    let B := {x | b < predictableSignReward (fun u => -c u) [] (prefixList x n.val)}
    have hsub : E n ⊆ A∪B := by
      intro x hx
      let v := predictableSignReward c [] (prefixList x n.val)
      change b < |v| at hx
      by_cases hv : 0 ≤ v
      · left
        change b < v
        simpa only [abs_of_nonneg hv] using hx
      · right
        have H := lt_of_not_ge hv
        change b < predictableSignReward (fun u => -c u) [] (prefixList x n.val)
        rw [predictableSignReward_neg]
        simpa only [abs_of_neg H] using hx
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      (htail c hc n.val (Nat.le_of_lt_succ n.isLt))
      (htail (fun u => -c u) (fun u => by simpa only [abs_neg] using hc u) n.val
        (Nat.le_of_lt_succ n.isLt))))
  have hsub : {x | ∃ n ≤ d, b < |predictableSignReward c [] (prefixList x n)|} ⊆ ⋃ n, E n := by
    rintro x ⟨n,hn,hx⟩
    exact Set.mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le hn⟩,hx⟩
  calc
    _ ≤ ∑ n, μ (E n) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _n : Fin (d+1), (Q+Q) := Finset.sum_le_sum (fun i _ => he i)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← two_mul Q]
      change (↑(d+1 : ℕ) : ℝ≥0∞)*(2*Q) = 2*(↑(d+1 : ℕ) : ℝ≥0∞)*Q
      ac_rfl

/-- A fixed source block whose test coefficients use only
earlier free coordinates has a uniform maximal bound after
all other primitives have been prescribed. -/
theorem blindPredictable_prefix_sum_tail (d : ℕ) (f : (ℕ → Fin 2) → ℕ → ℝ)
    (hf : ∀ x n, |f x n| ≤ 1)
    (h : ∀ x y n, (∀ i < n, x i = y i) → f x n = f y n) (b : ℝ) (hb : 0 < b) :
    fairRootLaw ℕ {x | ∃ n ≤ d,
      b < |∑ i ∈ Finset.range n, f x i*kernelLetterSign (x i)|} ≤
      (2*(d+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(2*(d : ℝ)))) := by
  obtain ⟨c,hc,he⟩ := predictableSignReward_of_prefix_coeff f hf h
  simpa only [he] using blindPredictable_max_tail d c hc b hb

end
end Agafonov.Algthermo.Heads
