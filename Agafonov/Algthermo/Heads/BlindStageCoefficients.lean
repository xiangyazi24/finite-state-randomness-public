module
public import Agafonov.Algthermo.Heads.BlindBlockRecords
public import Agafonov.Algthermo.Heads.BlindStageDisparity
@[expose] public section

/-!
# Physical prefix coefficients for centered blind stage tests

The signed tests in the restricted separator (§2.5) are
evaluated at the original physical addresses. Both the blind
record and the toggle guard are determined before the emitted
letter, even when their trailer is before the stage entrance.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- The bounded signed coefficient of a physical record test. -/
def blindRecordCoefficient {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l) (a : Fin 2)
    (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  if priorRecords l (feedbackRun F x n).2 = w then bitSign a/2 else 0

/-- The signed coefficient of a toggle test multiplies the
current leader sign by its cached trailer sign on guarded reads. -/
def blindToggleCoefficient (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  if toggleGuard x n then bitSign (x (toggleRun x n).2) else 0

/-- The record coefficient is uniformly bounded over all full
tapes and all deterministic prefix completions. -/
theorem blindRecordCoefficient_abs {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l) (a : Fin 2)
    (x : ℕ → Fin 2) (n : ℕ) : |blindRecordCoefficient F w a x n| ≤ 1 := by
  unfold blindRecordCoefficient
  split
  · fin_cases a <;> norm_num [bitSign]
  · norm_num

/-- The toggle coefficient is uniformly bounded over all full
tapes and all deterministic prefix completions. -/
theorem blindToggleCoefficient_abs (x : ℕ → Fin 2) (n : ℕ) : |blindToggleCoefficient x n| ≤ 1 := by
  unfold blindToggleCoefficient
  split
  · generalize x (toggleRun x n).2 = a
    fin_cases a <;> norm_num [bitSign]
  · norm_num

/-- The blind record multiplier reads only the prior physical
word. Its test order need not match the feedback table's order. -/
theorem blindRecordCoefficient_prefix_eq {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l) (a : Fin 2)
    (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < n, x i = y i) :
    blindRecordCoefficient F w a x n = blindRecordCoefficient F w a y n := by
  unfold blindRecordCoefficient
  rw [blindFeedback_prefix_eq F x y n h]

/-- On a toggle guard the selected trailer lies strictly before
the leader read. Thus the complete toggle coefficient also
depends only on the earlier physical word. -/
theorem blindToggleCoefficient_prefix_eq (x y : ℕ → Fin 2) (n : ℕ)
    (h : ∀ i < n, x i = y i) : blindToggleCoefficient x n = blindToggleCoefficient y n := by
  have hg : toggleGuard x n ↔ toggleGuard y n := by
    unfold toggleGuard
    by_cases hn : 3 ≤ n
    · rw [h (n-3) (by omega),h (n-2) (by omega),h (n-1) (by omega)]
    · exact ⟨fun hp => (hn hp.1).elim,fun hp => (hn hp.1).elim⟩
  unfold blindToggleCoefficient
  rw [hg,blindStage_toggle_eq x y n h]
  by_cases hy : toggleGuard y n
  · rw [ite_eq_left hy,ite_eq_left hy,h _ (toggleGuardHoldsPosition y n hy).2]
  · simp only [ite_eq_right hy]

/-- Completing the actual relative prefix with any pretarget
copy of the fixed initial word gives its original physical
coefficient. -/
theorem blindStageCoefficient_restart (coeff : (ℕ → Fin 2) → ℕ → ℝ)
    (hcoeff : ∀ x y n, (∀ i < n, x i = y i) → coeff x n = coeff y n)
    (old x : ℕ → Fin 2) (s t : ℕ) (hold : ∀ i < s, old i = x i) :
    coeff (blindRecordReplayTape s old (prefixList (fun j => x (s+j)) t)) (s+t) = coeff x (s+t) := by
  apply hcoeff
  intro i hi
  unfold blindRecordReplayTape
  by_cases hs : i < s
  · rw [ite_eq_left hs,hold i hs]
  · rw [ite_eq_right hs]
    have hst : s ≤ i := le_of_not_gt hs
    have hit : i-s < t := by omega
    rw [blindWordTape_eq_of_prefix _ _ (by rw [prefix_length]) _ (by rwa [prefix_length]),Nat.add_sub_of_le hst]

end
end Agafonov.Algthermo.Heads
