import Agafonov.Algthermo.NormalOutput
import Agafonov.NivenCounts
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- At every physical cutoff, the selected cells are exactly an
initial interval of ranks. The count of ranks is at most the cutoff. -/
theorem selectedRange_arbitrary_cutoff {e : ℕ → ℕ} (he : StrictMono e)
    (N : ℕ) :
    let M := Kamae1973.rangeOneCount e N
    M ≤ N ∧ (∀ j, e j < N ↔ j < M) ∧
      (Finset.range N).filter (fun n => Kamae1973.rangeIndicator e n = true) =
        (Finset.range M).image e := by
  classical
  have H : ∃ m : ℕ, N ≤ e m := ⟨N, he.id_le N⟩
  let m := Nat.find H
  have hm : N ≤ e m := Nat.find_spec H
  have hmN : m ≤ N := Nat.find_min' H (he.id_le N)
  have hcut (j : ℕ) : e j < N ↔ j < m := by
    constructor
    · intro hj
      by_cases hjm : j < m
      · exact hjm
      · have hle : N ≤ e j :=
          hm.trans (he.monotone (Nat.le_of_not_gt hjm))
        exact (not_le_of_gt hj hle).elim
    · intro hj
      by_cases hjN : e j < N
      · exact hjN
      · have hle : m ≤ j := Nat.find_min' H (Nat.le_of_not_gt hjN)
        exact (not_le_of_gt hj hle).elim
  have hset :
      (Finset.range N).filter (fun n => Kamae1973.rangeIndicator e n = true) =
        (Finset.range m).image e := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, hmask⟩
      obtain ⟨j, rfl⟩ := (Kamae1973.rangeIndicator_eq_true_iff e n).mp hmask
      exact ⟨j, (hcut j).mp hn, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hcut j).mpr hj,
        (Kamae1973.rangeIndicator_eq_true_iff e (e j)).mpr ⟨j, rfl⟩⟩
  have hcount : Kamae1973.rangeOneCount e N = m := by
    unfold Kamae1973.rangeOneCount
    rw [hset, Finset.card_image_of_injective _ he.injective, Finset.card_range]
  dsimp only
  rw [hcount]
  exact ⟨hmN, hcut, hset⟩

/-- The scaled centered letter count on the mask's physical range. -/
def selectedPhysicalLetterDiscrepancy {b : ℕ}
    (e : ℕ → ℕ) (x : ℕ → Fin b) (a : Fin b) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    ((if x n = a then (b : ℝ) else 0) - 1) *
      (if Kamae1973.rangeIndicator e n = true then 1 else 0)

/-- The arbitrary physical cutoff has exactly the centered count at
its corresponding selected-rank cutoff, even inside a selector gap. -/
theorem selectedPhysicalLetterDiscrepancy_rank {e : ℕ → ℕ}
    (he : StrictMono e) {b : ℕ} (x : ℕ → Fin b) (a : Fin b) (N : ℕ) :
    let M := Kamae1973.rangeOneCount e N
    selectedPhysicalLetterDiscrepancy e x a N =
      (b : ℝ) * (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ)
        - (M : ℝ) := by
  classical
  let M := Kamae1973.rangeOneCount e N
  have hset :
      (Finset.range N).filter (fun n => Kamae1973.rangeIndicator e n = true) =
        (Finset.range M).image e := (selectedRange_arbitrary_cutoff he N).2.2
  let f (n : ℕ) : ℝ := (if x n = a then (b : ℝ) else 0) - 1
  have hfilter (L : ℕ) :
      selectedPhysicalLetterDiscrepancy e x a L =
        ∑ n ∈ (Finset.range L).filter (fun n => Kamae1973.rangeIndicator e n = true),
          f n := by
    unfold selectedPhysicalLetterDiscrepancy
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Kamae1973.rangeIndicator e n = true
    · simp only [f, if_pos hn, mul_one]
    · simp only [if_neg hn, mul_zero]
  change selectedPhysicalLetterDiscrepancy e x a N = _
  calc
    _ = selectedPhysicalLetterDiscrepancy e x a (e M) := by
      rw [hfilter N, hfilter (e M), hset, selectedRange_filter he M]
    _ = _ := selectedLetter_weighted_sum e he x a M

/-- Every event frequency is at most one, including its value at zero. -/
theorem eventFrequency_le_one (P : ℕ → Prop) (M : ℕ) :
    frequency P M ≤ 1 := by
  classical
  by_cases hm : M = 0
  · subst M
    simp [frequency]
  · unfold frequency
    have hp : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    have hcard : ((Finset.range M).filter P).card ≤ M := by
      have hh := Finset.card_le_card (Finset.filter_subset P (Finset.range M))
      rwa [Finset.card_range] at hh
    exact_mod_cast hcard

/-- A singleton word count is the event count of that letter. -/
theorem singletonBlockCount_frequency {b : ℕ} (x : ℕ → Fin b)
    (a : Fin b) (M : ℕ) :
    frequency (fun t => x t = a) M = (blockCount x [a] M : ℝ) / M := by
  classical
  have hc :
      ((Finset.range M).filter (fun t => x t = a)).card =
        blockCount x [a] M := by
    calc
      _ = ∑ t ∈ (Finset.range M).filter (fun t => x t = a), (1 : ℕ) := by
        simp
      _ = ∑ t ∈ Finset.range M, blockIndicator x [a] t := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro t _
        have ht : (prefixList (fun j => x (t + j)) [a].length == [a]) = true ↔
            x t = a := by
          rw [beq_iff_eq]
          simp [prefixList]
        by_cases h : x t = a
        · simp only [blockIndicator, if_pos h, if_pos (ht.mpr h)]
        · have hh : ¬ (prefixList (fun j => x (t + j)) [a].length == [a]) = true :=
            fun hbe => h (ht.mp hbe)
          simp only [blockIndicator, if_neg h, if_neg hh]
      _ = _ := (blockCount_eq_sum x [a] M).symm
  calc
    frequency (fun t => x t = a) M =
        (((Finset.range M).filter (fun t => x t = a)).card : ℝ) / (M : ℝ) := by
      unfold frequency
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (M : ℝ))
      ext t
      simp only [Finset.mem_filter]
    _ = _ := congrArg (fun n : ℕ => (n : ℝ) / (M : ℝ)) hc

/-- Ordinary normality gives the singleton limit in the event-frequency
convention used by affine entropy and selected-rank bias. -/
theorem normal_letter_event_frequency {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (a : Fin b) :
    Tendsto (frequency (fun t => x t = a)) atTop (𝓝 (1 / (b : ℝ))) := by
  have hfreq : frequency (fun t => x t = a) =
      (fun M : ℕ => (blockCount x [a] M : ℝ) / (M : ℝ)) :=
    funext (singletonBlockCount_frequency x a)
  rw [hfreq]
  simpa only [List.length_singleton, pow_one, one_div] using
    hx.blockFrequency_tendsto hb [a]

/-- Cofinal positive physical discrepancy implies selected-rank bias.
The change of normalization uses only M ≤ N, not positive lower
density or convergence of the selector density. -/
theorem selectedLetter_limsup_of_physical_excess
    {e : ℕ → ℕ} (he : StrictMono e)
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (a : Fin b)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (H : ∃ᶠ N : ℕ in atTop,
      δ * (N : ℝ) ≤ selectedPhysicalLetterDiscrepancy e x a N) :
    1 / (b : ℝ) + δ / (b : ℝ) ≤
      limsup (frequency (fun t => x (e t) = a)) atTop := by
  classical
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hfrequent : ∃ᶠ M : ℕ in atTop,
      1 / (b : ℝ) + δ / (b : ℝ) ≤ frequency (fun t => x (e t) = a) M := by
    rw [Filter.frequently_atTop] at H ⊢
    intro K
    obtain ⟨N, hN, hgain⟩ := H (e K + 1)
    let M := Kamae1973.rangeOneCount e N
    obtain ⟨hMN, hcut, _⟩ := selectedRange_arbitrary_cutoff he N
    have hKM : K < M := (hcut K).mp (by omega)
    have hM : 0 < M := Nat.zero_lt_of_lt hKM
    have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hNR : (M : ℝ) ≤ N := by exact_mod_cast hMN
    let C := ((Finset.range M).filter (fun t => x (e t) = a)).card
    have hd : δ * (M : ℝ) ≤ selectedPhysicalLetterDiscrepancy e x a N :=
      (mul_le_mul_of_nonneg_left hNR hδ).trans hgain
    rw [selectedPhysicalLetterDiscrepancy_rank he x a N] at hd
    change δ * (M : ℝ) ≤ (b : ℝ) * (C : ℝ) - (M : ℝ) at hd
    have hmul : (1 + δ) * (M : ℝ) ≤ (b : ℝ) * (C : ℝ) := by
      calc
        _ = δ * (M : ℝ) + (M : ℝ) := by ring
        _ ≤ _ := le_sub_iff_add_le.mp hd
    refine ⟨M, hKM.le, ?_⟩
    have hfreq :
        frequency (fun t => x (e t) = a) M = (C : ℝ) / (M : ℝ) := by
      unfold frequency
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (M : ℝ))
      ext t
      simp only [Finset.mem_filter]
    rw [hfreq, ← add_div]
    apply (div_le_div_iff₀ hbR hMR).mpr
    simpa only [mul_comm (C : ℝ) (b : ℝ)] using hmul
  have hbound : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·)
      (frequency (fun t => x (e t) = a)) := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact Eventually.of_forall (eventFrequency_le_one _)
  exact le_limsup_of_frequently_le hfrequent hbound

/-- A positive cofinal mean of a prescribed score transfers through
a vanishing empirical sampling error to a selected-rank letter bias. -/
theorem selectedLetter_limsup_of_weighted_mean
    {e : ℕ → ℕ} (he : StrictMono e)
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (a : Fin b)
    (g : ℕ → ℝ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hgap : δ < γ)
    (hmean : ∃ᶠ N : ℕ in atTop,
      γ ≤ (∑ n ∈ Finset.range N, g n) / (N : ℝ))
    (happrox : Tendsto (fun N : ℕ =>
      (selectedPhysicalLetterDiscrepancy e x a N -
        ∑ n ∈ Finset.range N, g n) / (N : ℝ)) atTop (𝓝 0)) :
    1 / (b : ℝ) + δ / (b : ℝ) ≤
      limsup (frequency (fun t => x (e t) = a)) atTop := by
  have hclose : ∀ᶠ N : ℕ in atTop,
      δ - γ < (selectedPhysicalLetterDiscrepancy e x a N -
        ∑ n ∈ Finset.range N, g n) / (N : ℝ) :=
    happrox.eventually (Ioi_mem_nhds (sub_neg.mpr hgap))
  apply selectedLetter_limsup_of_physical_excess he hb x a hδ
  apply (hmean.and_eventually (hclose.and (eventually_ge_atTop (1 : ℕ)))).mono
  intro N hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ hNR).mp
  calc
    δ = γ + (δ - γ) := by ring
    _ ≤ (∑ n ∈ Finset.range N, g n) / (N : ℝ) +
        (selectedPhysicalLetterDiscrepancy e x a N -
          ∑ n ∈ Finset.range N, g n) / (N : ℝ) :=
      add_le_add hN.1 hN.2.1.le
    _ = selectedPhysicalLetterDiscrepancy e x a N / (N : ℝ) := by ring

/-- The entropy-correlated score with a small strict margin yields
the quantitative bias required for the selected-letter theorem. -/
theorem selectedLetter_entropy_bias_of_sampling
    {e : ℕ → ℕ} (he : StrictMono e)
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (a : Fin b)
    (g : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hmean : ∃ᶠ N : ℕ in atTop,
      η ^ 2 / 12 ≤ (∑ n ∈ Finset.range N, g n) / (N : ℝ))
    (happrox : Tendsto (fun N : ℕ =>
      (selectedPhysicalLetterDiscrepancy e x a N -
        ∑ n ∈ Finset.range N, g n) / (N : ℝ)) atTop (𝓝 0)) :
    1 / (b : ℝ) + η ^ 2 / (16 * b) ≤
      limsup (frequency (fun t => x (e t) = a)) atTop := by
  have hd : 0 ≤ η ^ 2 / 16 := div_nonneg (sq_nonneg _) (by norm_num)
  have hg : η ^ 2 / 16 < η ^ 2 / 12 := by
    calc
      _ = η ^ 2 * (1 / 16 : ℝ) := by ring
      _ < η ^ 2 * (1 / 12 : ℝ) :=
        mul_lt_mul_of_pos_left (by norm_num) (pow_pos hη _)
      _ = _ := by ring
  have H := selectedLetter_limsup_of_weighted_mean he hb x a g hd hg hmean happrox
  simpa only [div_div] using H

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectedRange_arbitrary_cutoff
#print axioms Agafonov.Algthermo.selectedPhysicalLetterDiscrepancy_rank
#print axioms Agafonov.Algthermo.eventFrequency_le_one
#print axioms Agafonov.Algthermo.singletonBlockCount_frequency
#print axioms Agafonov.Algthermo.normal_letter_event_frequency
#print axioms Agafonov.Algthermo.selectedLetter_limsup_of_physical_excess
#print axioms Agafonov.Algthermo.selectedLetter_limsup_of_weighted_mean
#print axioms Agafonov.Algthermo.selectedLetter_entropy_bias_of_sampling
