module
public import Agafonov.Algthermo.Heads.BlindTestRates
@[expose] public section

/-!
# Separating centered fluctuation from source visibility

The stage argument of the restricted blind separator (§§2.4–2.5)
uses the same noisy copy law for every test. Each signed count
splits into its centered part and its predictable source term.
For the toggle the latter is exactly the bias times the
permission count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- Conditional signed target mean for the noisy copy law. -/
def blindSignedMean (η : ℝ) (x : ℕ → Fin 2) (source : ℕ → ℕ) (copy : ℕ → Prop) (i : ℕ) : ℝ :=
  if copy i then η*bitSign (x (source i)) else 0

/-- A bounded pre-read coefficient applies to the centered
fluctuation and the source visibility term separately. -/
theorem blindSignedSum_split (T : Finset ℕ) (η : ℝ) (x : ℕ → Fin 2)
    (source : ℕ → ℕ) (copy : ℕ → Prop) (φ : ℕ → ℝ) :
    (∑ i ∈ T, φ i*bitSign (x i)) =
      (∑ i ∈ T, φ i*(bitSign (x i)-blindSignedMean η x source copy i))+
        η*∑ i ∈ T.filter copy, φ i*bitSign (x (source i)) := by
  rw [Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : copy i <;> simp only [blindSignedMean,hi,ite_true,ite_false,sub_zero,add_zero]; ring

private theorem blindToggle_sign_square (a : Fin 2) : bitSign a*bitSign a = 1 := by
  fin_cases a <;> norm_num [bitSign]

/-- The toggle reward on an interval is its centered fluctuation
plus the bias times the number of permitted guarded writes. -/
theorem blindToggle_interval_split (x : ℕ → Fin 2) (a b : ℕ) (hab : a ≤ b)
    (η : ℝ) (copy : ℕ → Prop) (hguard : ∀ i ∈ Finset.Ico a b, copy i → toggleGuard x i) :
    let source (i : ℕ) := (toggleRun x i).2
    let φ (i : ℕ) := if toggleGuard x i then bitSign (x (source i)) else 0
    toggleCorrelation x b-toggleCorrelation x a =
      (∑ i ∈ Finset.Ico a b, φ i*(bitSign (x i)-blindSignedMean η x source copy i))+
        η*(((Finset.Ico a b).filter copy).card : ℝ) := by
  intro source φ
  let q (i : ℕ) := if toggleGuard x i then bitSign (x i)*bitSign (x (source i)) else 0
  change (∑ i ∈ Finset.range b,q i)-(∑ i ∈ Finset.range a,q i) = _
  rw [← Finset.sum_range_add_sum_Ico q hab,add_sub_cancel_left]
  have hfactor : (∑ i ∈ Finset.Ico a b, q i) = ∑ i ∈ Finset.Ico a b, φ i*bitSign (x i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : toggleGuard x i <;> simp [q,φ,hi,mul_comm]
  rw [hfactor,blindSignedSum_split (Finset.Ico a b) η x source copy φ]
  have hcount : (∑ i ∈ (Finset.Ico a b).filter copy, φ i*bitSign (x (source i))) =
      (((Finset.Ico a b).filter copy).card : ℝ) := by
    calc
      _ = ∑ _i ∈ (Finset.Ico a b).filter copy, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hI,hc⟩ := Finset.mem_filter.mp hi
        simp only [φ,ite_eq_left (hguard i hI hc),blindToggle_sign_square]
      _ = _ := by simp
  rw [hcount]

/-- The centered count of a record test is a signed sum with a
pre-read coefficient of magnitude at most one half. -/
theorem blindRecordDiscrepancy_sum {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l)
    (a : Fin 2) (x : ℕ → Fin 2) (n : ℕ) :
    blindRecordDiscrepancy F w a x n =
      ∑ i ∈ Finset.range n, (if priorRecords l (feedbackRun F x i).2 = w then bitSign a/2 else 0)*bitSign (x i) := by
  unfold blindRecordDiscrepancy
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : priorRecords l (feedbackRun F x i).2 = w
  · generalize he : x i = b
    fin_cases a <;> fin_cases b <;> norm_num [h,bitSign]
  · simp [h]

/-- The within-stage record discrepancy has the same centered
and source visibility decomposition on every partial interval. -/
theorem blindRecord_interval_split {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l)
    (a : Fin 2) (x : ℕ → Fin 2) (s t : ℕ) (hst : s ≤ t)
    (η : ℝ) (source : ℕ → ℕ) (copy : ℕ → Prop) :
    let φ (i : ℕ) := if priorRecords l (feedbackRun F x i).2 = w then bitSign a/2 else 0
    blindRecordDiscrepancy F w a x t-blindRecordDiscrepancy F w a x s =
      (∑ i ∈ Finset.Ico s t, φ i*(bitSign (x i)-blindSignedMean η x source copy i))+
        η*∑ i ∈ (Finset.Ico s t).filter copy, φ i*bitSign (x (source i)) := by
  intro φ
  rw [blindRecordDiscrepancy_sum,blindRecordDiscrepancy_sum]
  change (∑ i ∈ Finset.range t,φ i*bitSign (x i))-(∑ i ∈ Finset.range s,φ i*bitSign (x i)) = _
  rw [← Finset.sum_range_add_sum_Ico _ hst,add_sub_cancel_left]
  exact blindSignedSum_split (Finset.Ico s t) η x source copy φ

end
end Agafonov.Algthermo.Heads
