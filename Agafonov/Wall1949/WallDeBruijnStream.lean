import Agafonov.Wall1949.WallDeBruijnMoment
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concatenation of cyclic de Bruijn words

Wall, *Normal numbers* (1949), Section 5, corrected concatenation
claim. The index of a letter is determined by a strictly increasing
sequence of block endpoints. The sliding count differs from cyclic
counts only at at most one word length of starts per completed block.
-/

namespace Agafonov.Wall1949

open Filter Topology
open scoped BigOperators Classical

/-- Total length of the first i de Bruijn periods.
Wall (1949), Section 5, corrected concatenation construction. -/
def wallBlockStart (n : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, 2 ^ (n j)

private theorem wallBlockStart_zero (n : ℕ → ℕ) :
    wallBlockStart n 0 = 0 := by
  simp [wallBlockStart]

/-- A block endpoint advances by its strictly positive period length.
Wall (1949), Section 5. -/
theorem wallBlockStart_succ (n : ℕ → ℕ) (i : ℕ) :
    wallBlockStart n (i + 1) = wallBlockStart n i + 2 ^ n i := by
  simp only [wallBlockStart, Finset.sum_range_succ]

private theorem wallBlockStart_ge (n : ℕ → ℕ) (i : ℕ) :
    i ≤ wallBlockStart n i := by
  induction i with
  | zero => rw [wallBlockStart_zero]
  | succ i ih =>
      rw [wallBlockStart_succ]
      have hp : 0 < 2 ^ n i := pow_pos (by decide : 0 < (2 : ℕ)) _
      omega

private theorem wallBlockStart_mono (n : ℕ → ℕ) :
    Monotone (wallBlockStart n) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
      calc
        wallBlockStart n i ≤ wallBlockStart n j := ih
        _ ≤ wallBlockStart n (j + 1) := by
          rw [wallBlockStart_succ]
          exact Nat.le_add_right _ _

private theorem wallBlockIndex_exists (n : ℕ → ℕ) (t : ℕ) :
    ∃ i : ℕ, t < wallBlockStart n (i + 1) := by
  refine ⟨t, ?_⟩
  have h := wallBlockStart_ge n (t + 1)
  omega

/-- Unique block whose interval contains digit position t.
Wall (1949), Section 5, infinite concatenation. -/
def wallBlockIndex (n : ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.find (wallBlockIndex_exists n t)

private theorem wallBlockIndex_upper (n : ℕ → ℕ) (t : ℕ) :
    t < wallBlockStart n (wallBlockIndex n t + 1) :=
  Nat.find_spec (wallBlockIndex_exists n t)

private theorem wallBlockIndex_lower (n : ℕ → ℕ) (t : ℕ) :
    wallBlockStart n (wallBlockIndex n t) ≤ t := by
  by_contra hnot
  have hlt : t < wallBlockStart n (wallBlockIndex n t) := by omega
  by_cases hz : wallBlockIndex n t = 0
  · rw [hz, wallBlockStart_zero] at hlt
    omega
  · let j := wallBlockIndex n t - 1
    have hj : j < wallBlockIndex n t := by
      dsimp [j]
      omega
    have hpred : j + 1 = wallBlockIndex n t := by
      dsimp [j]
      omega
    have hmin := Nat.find_min (wallBlockIndex_exists n t) hj
    apply hmin
    rw [hpred]
    exact hlt

/-- The index predicate is characterized by its exact half-open
block interval. Wall (1949), Section 5. -/
theorem wallBlockIndex_eq_iff (n : ℕ → ℕ) (t i : ℕ) :
    wallBlockIndex n t = i ↔
      wallBlockStart n i ≤ t ∧ t < wallBlockStart n (i + 1) := by
  constructor
  · intro h
    rw [← h]
    exact ⟨wallBlockIndex_lower n t, wallBlockIndex_upper n t⟩
  · rintro ⟨hlo, hhi⟩
    unfold wallBlockIndex
    apply (Nat.find_eq_iff (wallBlockIndex_exists n t)).2
    refine ⟨hhi, ?_⟩
    intro j hj
    have hle : j + 1 ≤ i := by omega
    have hs := wallBlockStart_mono n hle
    omega

/-- Digit stream formed by joining one complete binary de Bruijn
period for each order, without inserting separators.
Wall (1949), Section 5, corrected infinite concatenation. -/
def wallConcatStream (n : ℕ → ℕ)
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (t : ℕ) : Fin 2 :=
  wallPeriodicCycle (n (wallBlockIndex n t))
    (c (wallBlockIndex n t))
    (t - wallBlockStart n (wallBlockIndex n t))

/-- Within a specified block, the global stream is the chosen
period at its local offset. Wall (1949), Section 5. -/
theorem wallConcatStream_at (n : ℕ → ℕ)
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (i t : ℕ)
    (hlo : wallBlockStart n i ≤ t)
    (hhi : t < wallBlockStart n (i + 1)) :
    wallConcatStream n c t =
      wallPeriodicCycle (n i) (c i) (t - wallBlockStart n i) := by
  unfold wallConcatStream
  rw [(wallBlockIndex_eq_iff n t i).2 ⟨hlo, hhi⟩]

private def wallConcatMatches {k : ℕ}
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (w : Fin k → Fin 2) (t : ℕ) : Prop :=
  ∀ j : Fin k, wallConcatStream n c (t + j.val) = w j

private theorem wallConcat_blockCount (n : ℕ → ℕ)
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    {k : ℕ} (w : Fin k → Fin 2) (N : ℕ) :
    Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N =
      Nat.count (wallConcatMatches n c w) N := by
  classical
  unfold Agafonov.blockCount Nat.count
  apply congrArg (fun p : ℕ → Bool => (List.range N).countP p)
  funext t
  apply Bool.eq_iff_iff.mpr
  simp [wallConcatMatches, Agafonov.prefixList, List.ofFn_inj]
  exact funext_iff

private theorem wallCyclicPrefixCount_eq_count (n k : ℕ)
    (c : Fin (2 ^ n) → Fin 2) (w : Fin k → Fin 2) (L : ℕ) :
    wallCyclicPrefixCount n k c w L =
      Nat.count (fun t => ∀ j : Fin k,
        wallPeriodicCycle n c (t + j.val) = w j) L := by
  classical
  unfold wallCyclicPrefixCount
  exact (Nat.count_eq_card_filter_range _ L).symm

/-- Two sliding predicates agreeing except in the final k
positions have counts differing by at most k. -/
private theorem wallCounts_boundary_compare
    (P Q : ℕ → Prop) (L k : ℕ)
    (h : ∀ t : ℕ, t < L - k → (P t ↔ Q t)) :
    Nat.count P L ≤ Nat.count Q L + k ∧
      Nat.count Q L ≤ Nat.count P L + k := by
  classical
  let A : Finset ℕ := (Finset.range L).filter P
  let B : Finset ℕ := (Finset.range L).filter Q
  let tail : Finset ℕ := Finset.Ico (L - k) L
  have htail : tail.card ≤ k := by
    change (Finset.Ico (L - k) L).card ≤ k
    rw [Nat.card_Ico]
    omega
  have hsubAB : A ⊆ B ∪ tail := by
    intro t ht
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp ht
    by_cases hsafe : t < L - k
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hr, (h t hsafe).mp hp⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_Ico.mpr
          ⟨Nat.le_of_not_gt hsafe, Finset.mem_range.mp hr⟩))
  have hsubBA : B ⊆ A ∪ tail := by
    intro t ht
    obtain ⟨hr, hq⟩ := Finset.mem_filter.mp ht
    by_cases hsafe : t < L - k
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hr, (h t hsafe).mpr hq⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_Ico.mpr
          ⟨Nat.le_of_not_gt hsafe, Finset.mem_range.mp hr⟩))
  constructor
  · calc
      Nat.count P L = A.card := Nat.count_eq_card_filter_range P L
      _ ≤ (B ∪ tail).card := Finset.card_le_card hsubAB
      _ ≤ B.card + tail.card := Finset.card_union_le B tail
      _ ≤ Nat.count Q L + k := by
        rw [Nat.count_eq_card_filter_range]
        exact Nat.add_le_add_left htail _
  · calc
      Nat.count Q L = B.card := Nat.count_eq_card_filter_range Q L
      _ ≤ (A ∪ tail).card := Finset.card_le_card hsubBA
      _ ≤ A.card + tail.card := Finset.card_union_le A tail
      _ ≤ Nat.count P L + k := by
        rw [Nat.count_eq_card_filter_range]
        exact Nat.add_le_add_left htail _

/-- Counts in an incomplete local segment are within k of the
periodic count, even when the next letters cross the boundary.
Wall (1949), Section 5, corrected seam estimate. -/
private theorem wallConcat_segment_compare
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (i k L : ℕ) (w : Fin k → Fin 2)
    (hL : L ≤ 2 ^ n i) :
    Nat.count
      (fun t => wallConcatMatches n c w (wallBlockStart n i + t)) L ≤
      wallCyclicPrefixCount (n i) k (c i) w L + k ∧
    wallCyclicPrefixCount (n i) k (c i) w L ≤
      Nat.count
        (fun t => wallConcatMatches n c w (wallBlockStart n i + t)) L + k := by
  classical
  have hsame (t : ℕ) (ht : t < L - k) :
      wallConcatMatches n c w (wallBlockStart n i + t) ↔
        (∀ j : Fin k, wallPeriodicCycle (n i) (c i) (t + j.val) = w j) := by
    have hcoord (j : Fin k) :
        wallConcatStream n c (wallBlockStart n i + t + j.val) =
          wallPeriodicCycle (n i) (c i) (t + j.val) := by
      have hj : j.val < k := j.isLt
      have hlocal : t + j.val < 2 ^ n i := by omega
      have hlo : wallBlockStart n i ≤ wallBlockStart n i + t + j.val := by omega
      have hhi :
          wallBlockStart n i + t + j.val <
            wallBlockStart n (i + 1) := by
        rw [wallBlockStart_succ]
        omega
      have hh := wallConcatStream_at n c i
        (wallBlockStart n i + t + j.val) hlo hhi
      simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using hh
    unfold wallConcatMatches
    constructor
    · intro hh j
      rw [← hcoord]
      exact hh j
    · intro hh j
      rw [hcoord]
      exact hh j
  have hbound := wallCounts_boundary_compare
    (fun t => wallConcatMatches n c w (wallBlockStart n i + t))
    (fun t => ∀ j : Fin k, wallPeriodicCycle (n i) (c i) (t + j.val) = w j)
    L k hsame
  rw [wallCyclicPrefixCount_eq_count]
  convert hbound

private theorem wallConcat_count_at_blocks
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    {k : ℕ} (w : Fin k → Fin 2) (i : ℕ) :
    Nat.count (wallConcatMatches n c w) (wallBlockStart n i) =
      ∑ j ∈ Finset.range i,
        Nat.count
          (fun t => wallConcatMatches n c w (wallBlockStart n j + t))
          (2 ^ n j) := by
  induction i with
  | zero => simp [wallBlockStart_zero, Nat.count_zero]
  | succ i ih =>
      rw [wallBlockStart_succ, Nat.count_add, Finset.sum_range_succ, ih]

private theorem wallConcat_count_decomp_nat
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    {k : ℕ} (w : Fin k → Fin 2) (i N : ℕ)
    (hlo : wallBlockStart n i ≤ N)
    (hhi : N ≤ wallBlockStart n (i + 1)) :
    let C : ℕ :=
      (∑ j ∈ Finset.range i,
        wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) +
        wallCyclicPrefixCount (n i) k (c i) w (N - wallBlockStart n i)
    Nat.count (wallConcatMatches n c w) N ≤ C + k * (i + 1) ∧
      C ≤ Nat.count (wallConcatMatches n c w) N + k * (i + 1) := by
  classical
  let G : ℕ → ℕ := fun j =>
    Nat.count (fun t => wallConcatMatches n c w (wallBlockStart n j + t))
      (2 ^ n j)
  let C : ℕ → ℕ := fun j =>
    wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)
  let L := N - wallBlockStart n i
  have hL : L ≤ 2 ^ n i := by
    have hs := wallBlockStart_succ n i
    dsimp [L]
    omega
  have hfullLe :
      (∑ j ∈ Finset.range i, G j) ≤
        (∑ j ∈ Finset.range i, C j) + k * i := by
    calc
      (∑ j ∈ Finset.range i, G j) ≤
          ∑ j ∈ Finset.range i, (C j + k) := by
            apply Finset.sum_le_sum
            intro j _
            exact (wallConcat_segment_compare n c j k (2 ^ n j)
              w le_rfl).1
      _ = (∑ j ∈ Finset.range i, C j) + k * i := by
        simp [Finset.sum_add_distrib, mul_comm]
  have hfullGe :
      (∑ j ∈ Finset.range i, C j) ≤
        (∑ j ∈ Finset.range i, G j) + k * i := by
    calc
      (∑ j ∈ Finset.range i, C j) ≤
          ∑ j ∈ Finset.range i, (G j + k) := by
            apply Finset.sum_le_sum
            intro j _
            exact (wallConcat_segment_compare n c j k (2 ^ n j)
              w le_rfl).2
      _ = (∑ j ∈ Finset.range i, G j) + k * i := by
        simp [Finset.sum_add_distrib, mul_comm]
  have hpart := wallConcat_segment_compare n c i k L w hL
  have htotal :
      Nat.count (wallConcatMatches n c w) N =
        (∑ j ∈ Finset.range i, G j) +
          Nat.count
            (fun t => wallConcatMatches n c w (wallBlockStart n i + t)) L := by
    have hn : wallBlockStart n i + L = N := Nat.add_sub_of_le hlo
    rw [← hn, Nat.count_add]
    rw [wallConcat_count_at_blocks]
  dsimp only
  constructor
  · rw [htotal]
    dsimp only [G, C, L] at *
    calc
      _ ≤
          ((∑ j ∈ Finset.range i,
              wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) + k * i) +
          (wallCyclicPrefixCount (n i) k (c i) w (N - wallBlockStart n i) + k) :=
            Nat.add_le_add hfullLe hpart.1
      _ =
          (∑ j ∈ Finset.range i,
              wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) +
            wallCyclicPrefixCount (n i) k (c i) w (N - wallBlockStart n i) +
            k * (i + 1) := by
          rw [Nat.mul_succ]
          omega
  · rw [htotal]
    dsimp only [G, C, L] at *
    calc
      _ ≤
          ((∑ j ∈ Finset.range i, G j) + k * i) +
          (Nat.count
            (fun t => wallConcatMatches n c w (wallBlockStart n i + t))
            (N - wallBlockStart n i) + k) :=
            Nat.add_le_add hfullGe hpart.2
      _ =
          (∑ j ∈ Finset.range i, G j) +
            Nat.count
              (fun t => wallConcatMatches n c w (wallBlockStart n i + t))
              (N - wallBlockStart n i) +
            k * (i + 1) := by
          rw [Nat.mul_succ]
          omega

/-- The sliding word count differs from complete-period cyclic counts
plus the incomplete-period count by at most k per block. This includes
starts whose lookahead crosses a block boundary, and assumes no
independence of those starts.
Wall (1949), Section 5, corrected counting bridge. -/
theorem wallConcat_count_decomposition
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    {k : ℕ} (w : Fin k → Fin 2) (i N : ℕ)
    (hlo : wallBlockStart n i ≤ N)
    (hhi : N ≤ wallBlockStart n (i + 1)) :
    |((Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ) -
      (((∑ j ∈ Finset.range i,
        wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) +
          wallCyclicPrefixCount (n i) k (c i) w (N - wallBlockStart n i) : ℕ) : ℝ))|
       ≤ (k * (i + 1) : ℝ) := by
  let T : ℕ := Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N
  let C : ℕ :=
    (∑ j ∈ Finset.range i,
      wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) +
      wallCyclicPrefixCount (n i) k (c i) w (N - wallBlockStart n i)
  have hnat := wallConcat_count_decomp_nat n c w i N hlo hhi
  have heq : T = Nat.count (wallConcatMatches n c w) N :=
    wallConcat_blockCount n c w N
  have hle : T ≤ C + k * (i + 1) := by
    rw [heq]
    exact hnat.1
  have hge : C ≤ T + k * (i + 1) := by
    rw [heq]
    exact hnat.2
  have hrle : (T : ℝ) ≤ (C : ℝ) + (k * (i + 1) : ℝ) := by
    exact_mod_cast hle
  have hrge : (C : ℝ) ≤ (T : ℝ) + (k * (i + 1) : ℝ) := by
    exact_mod_cast hge
  change |(T : ℝ) - (C : ℝ)| ≤ (k * (i + 1) : ℝ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The square-root discrepancy allowance for a de Bruijn cycle.
Wall (1949), Section 5, corrected moving-average argument. -/
noncomputable def wallConcatCycleError (n k : ℕ) : ℝ :=
  if k ≤ n then
    ((2 ^ n : ℕ) : ℝ) *
      Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
        ((n - k + 1 : ℕ) : ℝ)) +
      ((n - k : ℕ) : ℝ) / 2
  else ((2 ^ n : ℕ) : ℝ)

/-- The finite cyclic error bound also covers orders below the word
length, where the trivial bound by the period length is used.
Wall (1949), Section 5, corrected finite-prefix estimate. -/
theorem wallConcatCycleError_bound
    (n k L : ℕ) (hk : 1 ≤ k) (hL : L ≤ 2 ^ n)
    (c : Fin (2 ^ n) → Fin 2) (hc : IsCyclicDeBruijn n c)
    (w : Fin k → Fin 2) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        (L : ℝ) / (2 : ℝ) ^ k| ≤ wallConcatCycleError n k := by
  classical
  by_cases hkn : k ≤ n
  · simpa only [wallConcatCycleError, if_pos hkn] using
      wallDeBruijn_prefix_bound n k L hk hkn hL c hc w
  · have hcount :
        wallCyclicPrefixCount n k c w L ≤ L := by
      unfold wallCyclicPrefixCount
      exact (Finset.card_filter_le (Finset.range L) _).trans_eq
        (Finset.card_range L)
    have hcountM :
        (wallCyclicPrefixCount n k c w L : ℝ) ≤
          ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hcount.trans hL
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
      have hbase : (1 : ℝ) ≤ 2 := by norm_num
      exact one_le_pow₀ hbase
    have hp : (0 : ℝ) < (2 : ℝ) ^ k :=
      pow_pos (by norm_num) _
    have hrate :
        (L : ℝ) / (2 : ℝ) ^ k ≤ ((2 ^ n : ℕ) : ℝ) := by
      have hLcast : (L : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
        by exact_mod_cast hL
      have hlt :
          (L : ℝ) / (2 : ℝ) ^ k ≤ (L : ℝ) := by
        apply (div_le_iff₀ hp).2
        nlinarith [mul_nonneg (Nat.cast_nonneg L)
          (sub_nonneg.mpr hpow)]
      exact hlt.trans hLcast
    have hnotneg :
        0 ≤ (L : ℝ) / (2 : ℝ) ^ k :=
      div_nonneg (Nat.cast_nonneg L) hp.le
    have hcycNonneg :
        0 ≤ (wallCyclicPrefixCount n k c w L : ℝ) :=
      Nat.cast_nonneg _
    have habs :
        |(wallCyclicPrefixCount n k c w L : ℝ) -
          (L : ℝ) / (2 : ℝ) ^ k| ≤ ((2 ^ n : ℕ) : ℝ) := by
      apply abs_le.mpr
      constructor <;> linarith
    simpa only [wallConcatCycleError, if_neg hkn] using habs

private theorem wallConcat_abs_sum_le
    (f g E : ℕ → ℝ) (i : ℕ)
    (hE : ∀ j < i, |f j - g j| ≤ E j) :
    |(∑ j ∈ Finset.range i, f j) -
        (∑ j ∈ Finset.range i, g j)| ≤
      ∑ j ∈ Finset.range i, E j := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range i, (f j - g j)| ≤
        ∑ j ∈ Finset.range i, |f j - g j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range i, E j := by
      apply Finset.sum_le_sum
      intro j hj
      exact hE j (Finset.mem_range.mp hj)

/-- The finite discrepancy bound combines the compiled moment
estimate for every complete period and the current incomplete
period with one boundary term per preceding block.
Wall (1949), Section 5, corrected concatenation argument. -/
theorem wallConcat_moment_discrepancy
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i))
    (k : ℕ) (hk : 1 ≤ k) (w : Fin k → Fin 2)
    (i N : ℕ)
    (hlo : wallBlockStart n i ≤ N)
    (hhi : N ≤ wallBlockStart n (i + 1)) :
    |(Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ) -
        (N : ℝ) / (2 : ℝ) ^ k| ≤
      (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
        wallConcatCycleError (n i) k + (k * (i + 1) : ℝ) := by
  classical
  let A : ℝ :=
    (Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ)
  let L : ℕ := N - wallBlockStart n i
  let Cj : ℕ → ℝ := fun j =>
    (wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j) : ℝ)
  let Mj : ℕ → ℝ := fun j => ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k
  let Clast : ℝ := (wallCyclicPrefixCount (n i) k (c i) w L : ℝ)
  let Mlast : ℝ := (L : ℝ) / (2 : ℝ) ^ k
  let C : ℝ := (∑ j ∈ Finset.range i, Cj j) + Clast
  have hL : L ≤ 2 ^ n i := by
    have hs := wallBlockStart_succ n i
    dsimp [L]
    omega
  have hfull (j : ℕ) (hj : j < i) :
      |Cj j - Mj j| ≤ wallConcatCycleError (n j) k := by
    exact wallConcatCycleError_bound
      (n j) k (2 ^ n j) hk le_rfl (c j) (hc j) w
  have hlast : |Clast - Mlast| ≤ wallConcatCycleError (n i) k := by
    exact wallConcatCycleError_bound
      (n i) k L hk hL (c i) (hc i) w
  have hsum :
      |(∑ j ∈ Finset.range i, Cj j) -
          (∑ j ∈ Finset.range i, Mj j)| ≤
        ∑ j ∈ Finset.range i, wallConcatCycleError (n j) k :=
    wallConcat_abs_sum_le Cj Mj
      (fun j => wallConcatCycleError (n j) k) i hfull
  have hcastS :
      (wallBlockStart n i : ℝ) =
        ∑ j ∈ Finset.range i, (((2 ^ n j : ℕ) : ℝ)) := by
    simp only [wallBlockStart, Nat.cast_sum]
  have hN : wallBlockStart n i + L = N :=
    Nat.add_sub_of_le hlo
  have hNreal :
      (N : ℝ) = (wallBlockStart n i : ℝ) + (L : ℝ) := by
    exact_mod_cast hN.symm
  have htarget : (N : ℝ) / (2 : ℝ) ^ k =
      (∑ j ∈ Finset.range i, Mj j) + Mlast := by
    rw [hNreal, hcastS]
    dsimp [Mj, Mlast]
    simp only [div_eq_mul_inv]
    rw [add_mul, Finset.sum_mul]
  have hCeq :
      (((∑ j ∈ Finset.range i,
          wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) +
        wallCyclicPrefixCount (n i) k (c i) w L : ℕ) : ℝ) = C := by
    dsimp [C, Cj, Clast]
    (push_cast; rfl)
  have hseam : |A - C| ≤ (k * (i + 1) : ℝ) := by
    have h := wallConcat_count_decomposition n c w i N hlo hhi
    change |A -
      (((∑ j ∈ Finset.range i,
        wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j)) +
          wallCyclicPrefixCount (n i) k (c i) w L : ℕ) : ℝ)|
        ≤ (k * (i + 1) : ℝ) at h
    rw [hCeq] at h
    exact h
  have hcyc :
      |C - (N : ℝ) / (2 : ℝ) ^ k| ≤
        (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
          wallConcatCycleError (n i) k := by
    rw [htarget]
    change |((∑ j ∈ Finset.range i, Cj j) + Clast) -
      ((∑ j ∈ Finset.range i, Mj j) + Mlast)| ≤ _
    have hsplit :
        ((∑ j ∈ Finset.range i, Cj j) + Clast) -
            ((∑ j ∈ Finset.range i, Mj j) + Mlast) =
          ((∑ j ∈ Finset.range i, Cj j) -
            (∑ j ∈ Finset.range i, Mj j)) +
          (Clast - Mlast) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hsum hlast)
  change |A - (N : ℝ) / (2 : ℝ) ^ k| ≤ _
  calc
    |A - (N : ℝ) / (2 : ℝ) ^ k| ≤
        |A - C| + |C - (N : ℝ) / (2 : ℝ) ^ k| :=
      abs_sub_le _ _ _
    _ ≤ (k * (i + 1) : ℝ) +
          ((∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
             wallConcatCycleError (n i) k) :=
      add_le_add hseam hcyc
    _ = (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
          wallConcatCycleError (n i) k + (k * (i + 1) : ℝ) := by ring


/-- An exact quantitative error budget at the beginning of block i.
Wall (1949), Section 5, corrected concatenation criterion. -/
noncomputable def wallConcatBudget
    (n : ℕ → ℕ) (k i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
    wallConcatCycleError (n i) k + (k * (i + 1) : ℝ)

private theorem wallBlockIndex_tendsto (n : ℕ → ℕ) :
    Tendsto (wallBlockIndex n) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (wallBlockStart n i)]
    with N hN
  by_contra hnot
  have hlt : wallBlockIndex n N < i := by omega
  have hj : wallBlockIndex n N + 1 ≤ i := by omega
  have hm := wallBlockStart_mono n hj
  have hu := wallBlockIndex_upper n N
  omega

/-- The finite discrepancy budget is a sufficient deterministic
criterion for the concatenated stream to be normal. The remaining
analytic task is to verify this criterion from slow order growth.
Wall (1949), Section 5, corrected concatenation theorem. -/
theorem wallConcatStream_isNormal_of_budget
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i))
    (hbudget : ∀ k : ℕ, 1 ≤ k →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i : ℕ in atTop,
          wallConcatBudget n k i ≤ ε * (wallBlockStart n i : ℝ)) :
    Agafonov.IsNormal (wallConcatStream n c) := by
  classical
  intro w e he
  cases w with
  | nil =>
      refine ⟨0, ?_⟩
      intro N _
      have hzero :
          Agafonov.blockCount (wallConcatStream n c) [] N = N := by
        simp [Agafonov.blockCount, Agafonov.prefixList]
      simp [hzero]
  | cons a tail =>
      let k : ℕ := (a :: tail).length
      let v : Fin k → Fin 2 := (a :: tail).get
      have hk : 1 ≤ k := by simp [k]
      have hlist : List.ofFn v = a :: tail := by
        exact List.ofFn_get _
      have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
      have hp : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) _
      let scale : ℝ := (e : ℝ) * (2 : ℝ) ^ k
      have hscale : 0 < scale := mul_pos heR hp
      let δ : ℝ := scale⁻¹
      have hδ : 0 < δ := inv_pos.mpr hscale
      have hbudN :
          ∀ᶠ N : ℕ in atTop,
            wallConcatBudget n k (wallBlockIndex n N) ≤
              δ * (wallBlockStart n (wallBlockIndex n N) : ℝ) :=
        (wallBlockIndex_tendsto n).eventually (hbudget k hk δ hδ)
      have hevent :
          ∀ᶠ N : ℕ in atTop,
            e * (2 ^ k * Agafonov.blockCount
              (wallConcatStream n c) (a :: tail) N) ≤ e * N + N ∧
            e * N ≤
              e * (2 ^ k * Agafonov.blockCount
                (wallConcatStream n c) (a :: tail) N) + N := by
        filter_upwards [hbudN] with N hbud
        let i := wallBlockIndex n N
        have hlo : wallBlockStart n i ≤ N :=
          wallBlockIndex_lower n N
        have hhi : N ≤ wallBlockStart n (i + 1) :=
          (wallBlockIndex_upper n N).le
        have hdisc := wallConcat_moment_discrepancy
          n c hc k hk v i N hlo hhi
        have hdisc' :
            |(Agafonov.blockCount
              (wallConcatStream n c) (a :: tail) N : ℝ) -
                (N : ℝ) / (2 : ℝ) ^ k| ≤
                  wallConcatBudget n k i := by
          simpa only [hlist, wallConcatBudget] using hdisc
        have hbud' :
            wallConcatBudget n k i ≤ δ * (wallBlockStart n i : ℝ) := hbud
        have hbd :
            |(Agafonov.blockCount
              (wallConcatStream n c) (a :: tail) N : ℝ) -
                (N : ℝ) / (2 : ℝ) ^ k| ≤ δ * (N : ℝ) := by
          calc
            _ ≤ wallConcatBudget n k i := hdisc'
            _ ≤ δ * (wallBlockStart n i : ℝ) := hbud'
            _ ≤ δ * (N : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) hδ.le
        have hupper := (abs_le.mp hbd).2
        have hlower := (abs_le.mp hbd).1
        have hscale_cancel : scale * δ = 1 :=
          mul_inv_cancel₀ hscale.ne'
        have hdenom :
            scale * ((N : ℝ) / (2 : ℝ) ^ k) =
              (e : ℝ) * (N : ℝ) := by
          dsimp [scale]
          field_simp [hp.ne']
        have hpoint :
            scale *
              ((Agafonov.blockCount (wallConcatStream n c)
                (a :: tail) N : ℝ) -
                (N : ℝ) / (2 : ℝ) ^ k) =
              (e : ℝ) * (2 : ℝ) ^ k *
                (Agafonov.blockCount (wallConcatStream n c)
                  (a :: tail) N : ℝ) - (e : ℝ) * (N : ℝ) := by
          rw [mul_sub, hdenom]
        have hUpperScaled :
            (e : ℝ) * (2 : ℝ) ^ k *
                (Agafonov.blockCount (wallConcatStream n c)
                  (a :: tail) N : ℝ) -
              (e : ℝ) * (N : ℝ) ≤ (N : ℝ) := by
          have hh := mul_le_mul_of_nonneg_left hupper hscale.le
          rw [hpoint, ← mul_assoc, hscale_cancel, one_mul] at hh
          exact hh
        have hLowerScaled :
            -(N : ℝ) ≤
              (e : ℝ) * (2 : ℝ) ^ k *
                  (Agafonov.blockCount (wallConcatStream n c)
                    (a :: tail) N : ℝ) -
                (e : ℝ) * (N : ℝ) := by
          have hh := mul_le_mul_of_nonneg_left hlower hscale.le
          rw [hpoint, mul_neg, ← mul_assoc, hscale_cancel,
            one_mul] at hh
          exact hh
        constructor
        · have hh :
              ((e * (2 ^ k * Agafonov.blockCount
                 (wallConcatStream n c) (a :: tail) N) : ℕ) : ℝ) ≤
                ((e * N + N : ℕ) : ℝ) := by
              push_cast
              linarith [hUpperScaled]
          exact_mod_cast hh
        · have hh :
              ((e * N : ℕ) : ℝ) ≤
                ((e * (2 ^ k * Agafonov.blockCount
                   (wallConcatStream n c) (a :: tail) N) + N : ℕ) : ℝ) := by
              push_cast
              linarith [hLowerScaled]
          exact_mod_cast hh
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
      exact ⟨N, hN⟩

/-- Under the explicit finite-budget hypothesis, the
concatenated normal stream supplies Wall Class II in base two.
Wall (1949), Section 5, corrected class-II conclusion. -/
theorem wallConcatStream_classII_of_budget
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i))
    (hbudget : ∀ k : ℕ, 1 ≤ k →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i : ℕ in atTop,
          wallConcatBudget n k i ≤ ε * (wallBlockStart n i : ℝ)) :
    WallClassII 2 (by decide)
      (wallDigitsReal 2 (by decide) (wallConcatStream n c)) :=
  wallBinaryReal_classII_of_normal
    (wallConcatStream n c)
    (wallConcatStream_isNormal_of_budget n c hc hbudget)


end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallBlockStart_succ
#print axioms Agafonov.Wall1949.wallBlockIndex_eq_iff
#print axioms Agafonov.Wall1949.wallConcatStream_at
#print axioms Agafonov.Wall1949.wallConcat_count_decomposition
#print axioms Agafonov.Wall1949.wallConcat_moment_discrepancy
#print axioms Agafonov.Wall1949.wallConcatStream_isNormal_of_budget
#print axioms Agafonov.Wall1949.wallConcatStream_classII_of_budget
