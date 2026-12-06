module
public import Agafonov.Algthermo.Heads.BlindStageCoefficients
@[expose] public section

/-!
# Combining a blind record's centered and visibility budgets

For the restricted separator (§§2.4–2.5), a record discrepancy
is its centered fluctuation plus the copied source contribution.
The initial target record collar has at most the record order's
many terms, so any bound for the remaining visibility sum gives
a bound for the full partial stage.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

private theorem blindRecordSigned_abs {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l)
    (a : Fin 2) (x : ℕ → Fin 2) (source : ℕ → ℕ) (i : ℕ) :
    |blindRecordCoefficient F w a x i*bitSign (x (source i))| ≤ 1 := by
  have H : |bitSign (x (source i))| = 1 := by
    generalize x (source i) = b
    fin_cases b <;> norm_num [bitSign]
  rw [abs_mul,H,mul_one]
  exact blindRecordCoefficient_abs F w a x i

/-- Centered tests and the late visibility estimate control the
whole record discrepancy, with an additive cost of at most the
record order for the initial target collar. -/
theorem blindStageRecord_budget {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l) (a : Fin 2)
    (x : ℕ → Fin 2) (source : ℕ → ℕ) (copy : Finset ℕ) (N start n : ℕ)
    (hN : N ≤ start) (hn : N ≤ n) (hcopy : ∀ i ∈ copy, start ≤ i)
    (η A B : ℝ) (hη : 0 ≤ η)
    (hcenter : |∑ i ∈ Finset.Ico N n, blindRecordCoefficient F w a x i*
      (bitSign (x i)-blindSignedMean η x source (fun i => i ∈ copy) i)| ≤ A)
    (hvisibility : |∑ i ∈ copy.filter (fun i => start+l ≤ i ∧ i < n),
      blindRecordCoefficient F w a x i*bitSign (x (source i))| ≤ B) :
    |blindRecordDiscrepancy F w a x n-blindRecordDiscrepancy F w a x N| ≤
      A+η*((l : ℝ)+B) := by
  let f (i : ℕ) := blindRecordCoefficient F w a x i * bitSign (x (source i))
  let T := @Finset.filter ℕ (fun i => i ∈ copy)
    (fun i => Classical.propDecidable (i ∈ copy)) (Finset.Ico N n)
  let U := T.filter (fun i => i < start+l)
  let V := copy.filter (fun i => start+l ≤ i ∧ i < n)
  have hUV : U∪V = T := by
    ext i
    simp only [U,V,T,Finset.mem_union,Finset.mem_filter,Finset.mem_Ico]
    constructor
    · rintro (⟨h,h'⟩|⟨hc,h₁,h₂⟩)
      · exact h
      · exact ⟨⟨hN.trans (hcopy _ hc),h₂⟩,hc⟩
    · intro h
      by_cases h' : i < start+l
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨h.2,le_of_not_gt h',h.1.2⟩
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2.1
    exact (not_lt_of_ge h₂) h₁
  have hsub : U ⊆ Finset.Ico start (start+l) := by
    intro i hi
    obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hi
    simp only [T,Finset.mem_filter] at ht
    exact Finset.mem_Ico.mpr ⟨hcopy i ht.2,hu⟩
  have hcard : U.card ≤ l := (Finset.card_le_card hsub).trans (by simp)
  have hsmall : |∑ i ∈ U, f i| ≤ (l : ℝ) := by
    calc
      _ ≤ ∑ i ∈ U, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ U, (1 : ℝ) := Finset.sum_le_sum (fun i _ => blindRecordSigned_abs F w a x source i)
      _ = (U.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard
  have hfull : |∑ i ∈ T, f i| ≤ (l : ℝ)+B := by
    rw [← hUV,Finset.sum_union hd]
    exact (abs_add_le _ _).trans (add_le_add hsmall hvisibility)
  rw [blindRecord_interval_split F w a x N n hn η source (fun i => i ∈ copy)]
  change |(∑ i ∈ Finset.Ico N n, blindRecordCoefficient F w a x i*
    (bitSign (x i)-blindSignedMean η x source (fun i => i ∈ copy) i))+
    η*(∑ i ∈ T,f i)| ≤ _
  refine (abs_add_le _ _).trans (add_le_add hcenter ?_)
  rw [abs_mul,abs_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left hfull hη

end
end Agafonov.Algthermo.Heads
