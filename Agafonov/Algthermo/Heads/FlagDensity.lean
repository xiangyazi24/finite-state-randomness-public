module
public import Agafonov.Algthermo.QuotaTiming
public import Agafonov.Algthermo.SelectedHeadCount
public import Agafonov.Algthermo.SelectorNormalRuns
public import Agafonov.Algthermo.SelectorNormalSymbols
public import Agafonov.Relabel
@[expose] public section

/-!
# Ordinary normality of the flag-selected output

Theorem E of *Selection-based multi-head Kamae–Weiss* (§§2.4, 3.7)
selects the odd cell of a pair when the even flag is one. Its positive
density and ordinary output normality follow from the ordinary normality
of the input, independently of how the selected data are generated.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology
open scoped Classical

private def flagSelector : Selector (Fin 2) (Bool × Bool) where
  start := (false, false)
  step s a := (!s.1, decide (a = 1))
  keep s := s.1 && s.2

private theorem flagSelector_run (x : ℕ → Fin 2) (n : ℕ) :
    flagSelector.run flagSelector.start (prefixList x n) =
      (decide (n % 2 = 1), decide (0 < n ∧ x (n - 1) = 1)) := by
  induction n with
  | zero => simp [flagSelector]
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc', Selector.run_append, ih]
    have hpar : (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 := by omega
    by_cases H : n % 2 = 1 <;> simp [flagSelector, Selector.run, hpar, H]

private theorem flagSelector_flag (x : ℕ → Fin 2) :
    selectorPhysicalFlag flagSelector x = flaggedData x := by
  funext n
  apply propext
  unfold selectorPhysicalFlag
  rw [flagSelector_run]
  simp only [flagSelector, flaggedData, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem retained_flagged_pairs (x : ℕ → Fin 2) (n : ℕ) :
    retained (flaggedData x) (n * 2) = stepBlockCount x [1] 2 0 n := by
  induction n with
  | zero => simp [retained, stepBlockCount]
  | succ n ih =>
    rw [Nat.succ_mul, show n * 2 + 2 = (n * 2 + 1) + 1 by omega,
      retained_succ, retained_succ, ih]
    simp only [stepBlockCount, Finset.sum_range_succ, Nat.zero_add]
    have he : ¬ flaggedData x (n * 2) := by simp [flaggedData]
    have ho : flaggedData x (n * 2 + 1) ↔ x (n * 2) = 1 := by
      unfold flaggedData
      rw [show (n*2+1)%2 = 1 by omega, show n*2+1-1 = n*2 by omega]
      simp
    simp [he, ho, blockIndicator, prefixList]

/-- The selected density is exactly one quarter on any ordinary normal
binary input. The aligned count uses the one-symbol word on stride two. -/
theorem flaggedData_density (x : ℕ → Fin 2) (hx : IsNormal x) :
    Tendsto (frequency (flaggedData x)) atTop (𝓝 (1 / 4 : ℝ)) := by
  have hnormal := normal_progression_frequency (by decide : 0 < 2) hx [1]
    (by simp) 2 0 (by decide)
  have hlim : Tendsto (fun n : ℕ => (retained (flaggedData x) (n * 2) : ℝ) / n)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [retained_flagged_pairs, one_div] using hnormal
  have hgap (m n : ℕ) (hmn : m ≤ n) : retained (flaggedData x) m ≤
      retained (flaggedData x) n ∧ retained (flaggedData x) n ≤
      retained (flaggedData x) m + (n - m) := by
    simpa only [Nat.add_sub_of_le hmn] using retainedIntervalBound (flaggedData x) m (n - m)
  have h := frequency_tendsto_of_multiples (retained (flaggedData x))
    (by decide : 0 < 2) (1 / 2 : ℝ) hgap hlim
  norm_num at h
  exact h

/-- For an all-head-normal tape, the flag-selected output is ordinary
normal, even in constructions where its two-head dimension drops. -/
theorem flaggedData_output_normal (x : ℕ → Fin 2) (hx : AllHeadNormal x) :
    IsNormal (output x (flaggedData x)) := by
  have hn := selectorDimensionNormal_isNormal (by decide) (by decide : 0 < 1) x
    (hx 1 (by decide))
  have hden := flaggedData_density x hn
  have hpositive : PositiveDensity (flaggedData x) := by
    refine ⟨1 / 8, by norm_num, ?_⟩
    exact ((tendsto_order.1 hden).1 _ (by norm_num)).mono (fun _ h => h.le)
  have hinf : flagSelector.InfiniteOutput x := by
    intro j
    obtain ⟨n, hn⟩ := positiveDensity_retained_unbounded (flaggedData x) hpositive j
    refine ⟨n, ?_⟩
    rw [← selectorRetained_eq_length, flagSelector_flag]
    exact hn.le
  have hp := selectorProduces_output flagSelector x
  rw [flagSelector_flag] at hp
  exact flagSelector.normal_output_of_finite (by decide) hn hinf hp

end Agafonov.Algthermo.Heads
