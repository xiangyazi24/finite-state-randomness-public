module
public import Agafonov.Algthermo.Heads.BlindStageRates
public import Agafonov.RealNormality
@[expose] public section

/-!
# Prefix discrepancy tests for blind local and ordinary normality

The restricted separator (§2.5) controls finite-record tests and
complete ordinary words inside each stage. Normalized discrepancy
rates recover the two infinite normality properties.
-/

namespace Agafonov.Algthermo.Heads

open Agafonov Algthermo Filter Multihead Topology
open scoped Classical

noncomputable section

/-- Centered count for one prior-record test, before normalizing by
the number of available physical positions. -/
def blindRecordDiscrepancy {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l)
    (a : Fin 2) (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  let hit (i : ℕ) := priorRecords l (feedbackRun F x i).2 = w
  (((Finset.range n).filter (fun i => hit i ∧ x i = a)).card : ℝ)-
    (((Finset.range n).filter hit).card : ℝ)/2

/-- Vanishing normalized count errors for every legal record
test imply blind local normality. -/
theorem blindLocalNormal_of_testRates (x : ℕ → Fin 2)
    (h : ∀ k, 0 < k → ∀ F : FeedbackTable k, SourceBlind F → ∀ l, 0 < l →
      ∀ (w : FeedbackWindow l) (a : Fin 2),
      Tendsto (fun n => blindRecordDiscrepancy F w a x n/(n : ℝ)) atTop (𝓝 0)) :
    BlindLocalNormal x := by
  intro k hk F hF l hl w a hit
  convert h k hk F hF l hl w a using 1
  funext n
  simp only [blindRecordDiscrepancy,frequency,sub_div,hit]
  rw [div_right_comm _ (2 : ℝ) (n : ℝ)]

/-- Scaled centered word count using only occurrences that
finish inside the physical prefix. -/
def blindOrdinaryDiscrepancy (x : ℕ → Fin 2) (w : List (Fin 2)) (n : ℕ) : ℝ :=
  (2 : ℝ)^w.length*(blockCount x w (n+1-w.length) : ℝ)-(n : ℝ)

private theorem blindBlockCount_boundary (x : ℕ → Fin 2) (w : List (Fin 2)) (n d : ℕ) :
    blockCount x w n ≤ blockCount x w (n+d) ∧
      blockCount x w (n+d) ≤ blockCount x w n+d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have H : blockCount x w (n+d+1) = blockCount x w (n+d)+
          if prefixList (fun j => x (n+d+j)) w.length = w then 1 else 0 := by
        classical
        simp [blockCount,List.range_succ,List.countP_append,List.countP_singleton]
      rw [Nat.add_succ,H]
      split <;> omega

/-- Normalized centered complete-word counts give Borel
normality, since a final partial word changes only finitely many
potential starting positions at a cutoff. -/
theorem blindIsNormal_of_testRates (x : ℕ → Fin 2)
    (h : ∀ w, w ≠ [] → Tendsto (fun n => blindOrdinaryDiscrepancy x w n/(n : ℝ)) atTop (𝓝 0)) :
    IsNormal x := by
  apply isNormal_of_scaled_blockFrequency_tendsto
  intro w
  by_cases hw : w = []
  · subst w
    exact tendsto_congr' ((eventually_ge_atTop (1 : ℕ)).mono (fun n hn => by
      have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      simp [blockCount,prefix_zero,hn₀])) |>.2 tendsto_const_nhds
  let d := w.length-1
  let v (n : ℕ) : ℝ := (2 : ℝ)^w.length*((blockCount x w n : ℝ)-blockCount x w (n+1-w.length))
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hb (n : ℕ) : 0 ≤ v n ∧ v n ≤ (2 : ℝ)^w.length*d := by
    let a := n+1-w.length
    have ha : a ≤ n := by unfold a; omega
    have hz := blindBlockCount_boundary x w a (n-a)
    rw [Nat.add_sub_of_le ha] at hz
    have H : (blockCount x w n : ℝ)-(blockCount x w a : ℝ) ≤ (d : ℝ) := by
      have hdist : n-a ≤ d := by unfold a d; omega
      have hcount := hz.2.trans (Nat.add_le_add_left hdist _)
      have hcR : (blockCount x w n : ℝ) ≤ blockCount x w a+d := by exact_mod_cast hcount
      linarith
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hz.1)),
      mul_le_mul_of_nonneg_left H (by positivity)⟩
  have hv : Tendsto (fun n : ℕ => v n/(n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (hb n).1 (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right (hb n).2 (Nat.cast_nonneg _))
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have H := ((h w hw).add hv).add hc
  rw [zero_add,zero_add] at H
  refine H.congr' ((eventually_ge_atTop (1 : ℕ)).mono (fun n hn => ?_))
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only [v,blindOrdinaryDiscrepancy]
  field_simp [hn₀]
  ring

end
end Agafonov.Algthermo.Heads
