module
public import Agafonov.Algthermo.Heads.BlindTestPackets
public import Agafonov.Algthermo.Heads.BlindPhysicalStage
@[expose] public section

/-!
# Locality of the blind diagonal's finite prefix tests

Each record test, complete ordinary word count and guarded
toggle correlation in the restricted blind separator (§2.5)
depends only on the letters up to its tested cutoff. This lets
the delayed diagonal use finite successful extensions.
-/

namespace Agafonov.Algthermo.Heads

open Agafonov Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

/-- Complete a finite binary word by zeroes. -/
def blindWordTape (w : List (Fin 2)) (i : ℕ) : Fin 2 := w[i]?.getD 0

/-- If a tape extends a word, the two agree at each position of
the word. -/
theorem blindWordTape_eq_of_prefix (w : List (Fin 2)) (x : ℕ → Fin 2)
    (h : prefixList x w.length = w) (i : ℕ) (hi : i < w.length) : blindWordTape w i = x i := by
  have H := congrArg (fun u : List (Fin 2) => u[i]?) h
  have hpi : i < (prefixList x w.length).length := by rwa [prefix_length]
  rw [show (prefixList x w.length)[i]? = some (x i) by
    rw [List.getElem?_eq_getElem hpi]
    simp [prefixList]] at H
  simp only [blindWordTape,← H,Option.getD_some]

/-- A physical feedback run at a cutoff reads only the prefix. -/
theorem blindFeedback_prefix_eq {k : ℕ} (F : FeedbackTable k) (x y : ℕ → Fin 2)
    (n : ℕ) (h : ∀ i < n, x i = y i) : feedbackRun F x n = feedbackRun F y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have H := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hp := (feedbackPosition k F y n).1
      rw [feedbackRun,feedbackRun,H]
      simp only [h n (Nat.lt_succ_self n),h _ (Nat.lt_succ_of_le hp)]

private theorem blindOrdinary_prefix_eq (w : List (Fin 2)) (x y : ℕ → Fin 2)
    (n : ℕ) (h : ∀ i < n, x i = y i) : blindOrdinaryDiscrepancy x w n = blindOrdinaryDiscrepancy y w n := by
  have H : blockCount x w (n+1-w.length) = blockCount y w (n+1-w.length) := by
    unfold blockCount
    apply List.countP_congr
    intro i hi
    have hin := List.mem_range.mp hi
    have he : prefixList (fun j => x (i+j)) w.length = prefixList (fun j => y (i+j)) w.length := by
      unfold prefixList
      apply congrArg List.ofFn
      funext j
      exact h _ (by have hj := j.isLt; omega)
    rw [he]
  rw [blindOrdinaryDiscrepancy,blindOrdinaryDiscrepancy,H]

private theorem blindRecord_prefix_eq {k l : ℕ} (F : FeedbackTable k) (w : FeedbackWindow l)
    (a : Fin 2) (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < n, x i = y i) :
    blindRecordDiscrepancy F w a x n = blindRecordDiscrepancy F w a y n := by
  have hrun (i : ℕ) (hi : i < n) : feedbackRun F x i = feedbackRun F y i :=
    blindFeedback_prefix_eq F x y i (fun j hj => h j (hj.trans hi))
  unfold blindRecordDiscrepancy
  dsimp only
  have h₁ : ((Finset.range n).filter (fun i => priorRecords l (feedbackRun F x i).2 = w ∧ x i = a)) =
      ((Finset.range n).filter (fun i => priorRecords l (feedbackRun F y i).2 = w ∧ y i = a)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (fun hi => by rw [hrun i hi,h i hi])
  have h₂ : ((Finset.range n).filter (fun i => priorRecords l (feedbackRun F x i).2 = w)) =
      ((Finset.range n).filter (fun i => priorRecords l (feedbackRun F y i).2 = w)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (fun hi => by rw [hrun i hi])
  rw [h₁,h₂]

/-- Every test in a diagonal packet depends only on the
specified physical prefix. -/
theorem blindStageTest_prefix_eq (t : BlindStageTest) (x y : ℕ → Fin 2)
    (n : ℕ) (h : ∀ i < n, x i = y i) :
    blindStageTestDiscrepancy t x n = blindStageTestDiscrepancy t y n := by
  rcases t with w|⟨k,l,F,w,a⟩
  · exact blindOrdinary_prefix_eq w x y n h
  · exact blindRecord_prefix_eq F.val w a x y n h

/-- The guarded correlation depends only on the completed
physical prefix. -/
theorem blindToggleCorrelation_prefix_eq (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < n, x i = y i) :
    toggleCorrelation x n = toggleCorrelation y n := by
  unfold toggleCorrelation
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hguard : toggleGuard x i ↔ toggleGuard y i := by
    unfold toggleGuard
    rw [h (i-3) ((Nat.sub_le _ _).trans_lt hi'),h (i-2) ((Nat.sub_le _ _).trans_lt hi'),
      h (i-1) ((Nat.sub_le _ _).trans_lt hi')]
  have ht := blindStage_toggle_eq x y i (fun j hj => h j (hj.trans hi'))
  rw [ht]
  by_cases hg : toggleGuard x i
  · rw [ite_eq_left hg,ite_eq_left (hguard.mp hg),h i hi',
      h _ ((toggleGuardHoldsPosition y i (hguard.mp hg)).2.trans hi')]
  · rw [ite_eq_right hg,ite_eq_right (fun H => hg (hguard.mpr H))]

end
end Agafonov.Algthermo.Heads
