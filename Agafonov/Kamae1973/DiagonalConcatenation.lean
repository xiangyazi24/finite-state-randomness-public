import Agafonov.Kamae1973.ErgodicApproximation

/-!
# Finite diagonal concatenation

This module defines interval concatenation along a strictly increasing
sequence of cut points and proves the finite counting estimates used in
Kamae (1973), proof of Theorem 1, §3.4.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- A strictly increasing sequence of cut points passes every index. -/
theorem exists_lt_cut {M : ℕ → ℕ} (hM : StrictMono M) (i : ℕ) :
    ∃ m, i < M m := by
  exact ⟨i + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hM.id_le (i + 1))⟩

/-- The index of the first cut point strictly above `i`. -/
noncomputable def diagonalSegment {M : ℕ → ℕ}
    (hM : StrictMono M) (i : ℕ) : ℕ :=
  Nat.find (exists_lt_cut hM i)

/-- Interval concatenation: on `[M m, M (m + 1))` the pasted sequence
follows `γ (m + 1)`. -/
noncomputable def diagonalPaste {C : Type*} {M : ℕ → ℕ}
    (hM : StrictMono M) (γ : ℕ → ℕ → C) : ℕ → C :=
  fun i => γ (diagonalSegment hM i) i

/-- On `[M m, M (m + 1))` the pasted sequence is `γ (m + 1)`. -/
theorem diagonalPaste_eq {C : Type*} {M : ℕ → ℕ}
    (hM : StrictMono M) (γ : ℕ → ℕ → C) {m i : ℕ}
    (h1 : M m ≤ i) (h2 : i < M (m + 1)) :
    diagonalPaste hM γ i = γ (m + 1) i := by
  have hmin : diagonalSegment hM i ≤ m + 1 :=
    Nat.find_min' (exists_lt_cut hM i) h2
  have hlow : m + 1 ≤ diagonalSegment hM i := by
    by_contra hnot
    have hle : diagonalSegment hM i ≤ m := by omega
    have hmono := hM.monotone hle
    have hfound : i < M (diagonalSegment hM i) := Nat.find_spec (exists_lt_cut hM i)
    omega
  have hseg : diagonalSegment hM i = m + 1 := by omega
  simp [diagonalPaste, hseg]

private theorem diagonalPaste_wordAt_eq {C : Type*} {M : ℕ → ℕ}
    (hM : StrictMono M) (γ : ℕ → ℕ → C)
    {m i k : ℕ} (hi : i ∈ Finset.Ico (M m) (M (m + 1)))
    (hend : i + k ≤ M (m + 1)) :
    wordAt (diagonalPaste hM γ) i k = wordAt (γ (m + 1)) i k := by
  funext j
  unfold wordAt
  apply diagonalPaste_eq hM γ
  · have h := Finset.mem_Ico.mp hi
    omega
  · have h := Finset.mem_Ico.mp hi
    omega

private theorem diagonalPaste_late_subset {M : ℕ → ℕ}
    (m N k : ℕ) (_hN : N ≤ M (m + 1)) :
    (Finset.Ico (M m) N).filter
        (fun i => ¬ i + k ≤ M (m + 1)) ⊆
      Finset.Ico (M (m + 1) - k) N := by
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨hiI, hlate⟩
  have hiI' := Finset.mem_Ico.mp hiI
  simp only [Finset.mem_Ico]
  omega

private theorem diagonalPaste_late_card_le {M : ℕ → ℕ}
    (m N k : ℕ) (hN : N ≤ M (m + 1)) :
    ((Finset.Ico (M m) N).filter
        (fun i => ¬ i + k ≤ M (m + 1))).card ≤ k := by
  calc
    ((Finset.Ico (M m) N).filter
        (fun i => ¬ i + k ≤ M (m + 1))).card ≤
        (Finset.Ico (M (m + 1) - k) N).card :=
      Finset.card_le_card (diagonalPaste_late_subset m N k hN)
    _ = N - (M (m + 1) - k) := by rw [Nat.card_Ico]
    _ ≤ k := by omega

/-- Inside one segment the word counts of the pasted sequence and of the
current approximant differ by at most the word length (Kamae 1973, §3.4). -/
theorem diagonalPaste_window_count_le {C : Type*} [DecidableEq C]
    {M : ℕ → ℕ} (hM : StrictMono M) (γ : ℕ → ℕ → C)
    (m N k : ℕ) (u : Fin k → C)
    (_h1 : M m ≤ N) (h2 : N ≤ M (m + 1)) :
    |((((Finset.Ico (M m) N).filter
          (fun i => wordAt (diagonalPaste hM γ) i k = u)).card : ℕ) : ℝ) -
      ((((Finset.Ico (M m) N).filter
          (fun i => wordAt (γ (m + 1)) i k = u)).card : ℕ) : ℝ)| ≤ k := by
  classical
  let I : Finset ℕ := Finset.Ico (M m) N
  let P : Finset ℕ := I.filter
    (fun i => wordAt (diagonalPaste hM γ) i k = u)
  let Q : Finset ℕ := I.filter (fun i => wordAt (γ (m + 1)) i k = u)
  let V : Finset ℕ := I.filter (fun i => ¬ i + k ≤ M (m + 1))
  have hPV : P ⊆ Q ∪ V := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hmatch⟩
    have hiI' := Finset.mem_Ico.mp hiI
    by_cases hlate : i + k ≤ M (m + 1)
    · have hwindow := diagonalPaste_wordAt_eq hM γ
        (Finset.mem_Ico.mpr ⟨hiI'.1, by omega⟩) hlate
      rw [hwindow] at hmatch
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hiI, hmatch⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hiI, hlate⟩))
  have hQP : Q ⊆ P ∪ V := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hmatch⟩
    have hiI' := Finset.mem_Ico.mp hiI
    by_cases hlate : i + k ≤ M (m + 1)
    · have hwindow := diagonalPaste_wordAt_eq hM γ
        (Finset.mem_Ico.mpr ⟨hiI'.1, by omega⟩) hlate
      rw [← hwindow] at hmatch
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hiI, hmatch⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hiI, hlate⟩))
  have hPcard : P.card ≤ Q.card + k := by
    calc
      P.card ≤ (Q ∪ V).card := Finset.card_le_card hPV
      _ ≤ Q.card + V.card := Finset.card_union_le _ _
      _ ≤ Q.card + k :=
        Nat.add_le_add_left (diagonalPaste_late_card_le m N k h2) _
  have hQcard : Q.card ≤ P.card + k := by
    calc
      Q.card ≤ (P ∪ V).card := Finset.card_le_card hQP
      _ ≤ P.card + V.card := Finset.card_union_le _ _
      _ ≤ P.card + k :=
        Nat.add_le_add_left (diagonalPaste_late_card_le m N k h2) _
  have hPcardR : (P.card : ℝ) ≤ (Q.card : ℝ) + (k : ℝ) := by
    exact_mod_cast hPcard
  have hQcardR : (Q.card : ℝ) ≤ (P.card : ℝ) + (k : ℝ) := by
    exact_mod_cast hQcard
  change |(P.card : ℝ) - (Q.card : ℝ)| ≤ (k : ℝ)
  rw [abs_le]
  constructor <;> linarith

private theorem card_filter_Ico_split {P : ℕ → Prop} [DecidablePred P]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter P).card =
      ((Finset.Ico a b).filter P).card +
        ((Finset.Ico b c).filter P).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

open Classical in
private theorem countBelow_split (E : Set ℕ) {a b : ℕ} (hab : a ≤ b) :
    countBelow E b =
      countBelow E a + ((Finset.Ico a b).filter (fun i => i ∈ E)).card := by
  classical
  unfold countBelow
  simp only [Finset.range_eq_Ico]
  exact card_filter_Ico_split (Nat.zero_le a) hab

/-- Disagreements of the pasted sequence below a cutoff in one segment are
at most those below the segment start plus those of the current approximant
(Kamae 1973, §3.4). -/
theorem diagonalPaste_disagreement_le {C : Type*}
    {M : ℕ → ℕ} (hM : StrictMono M) (γ : ℕ → ℕ → C)
    (s : ℕ → C) (m N : ℕ) (h1 : M m ≤ N) (h2 : N ≤ M (m + 1)) :
    countBelow {i | s i ≠ diagonalPaste hM γ i} N ≤
      countBelow {i | s i ≠ diagonalPaste hM γ i} (M m) +
        countBelow {i | s i ≠ γ (m + 1) i} N := by
  classical
  let E : Set ℕ := {i | s i ≠ diagonalPaste hM γ i}
  let F : Set ℕ := {i | s i ≠ γ (m + 1) i}
  have hsplit := countBelow_split E h1
  have hsub :
      ((Finset.Ico (M m) N).filter (fun i => i ∈ E)) ⊆
        (Finset.range N).filter (fun i => i ∈ F) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiI, hE⟩
    have hiI' := Finset.mem_Ico.mp hiI
    have hpaste := diagonalPaste_eq hM γ hiI'.1 (lt_of_lt_of_le hiI'.2 h2)
    have hF : i ∈ F := by
      change s i ≠ γ (m + 1) i
      change s i ≠ diagonalPaste hM γ i at hE
      rw [hpaste] at hE
      exact hE
    change i ∈ (Finset.range N).filter (fun i => i ∈ F)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hiI'.2, hF⟩
  have hcard :
      ((Finset.Ico (M m) N).filter (fun i => i ∈ E)).card ≤ countBelow F N := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    unfold countBelow
    congr
  change countBelow E N ≤ countBelow E (M m) + countBelow F N
  rw [hsplit]
  refine Nat.add_le_add_left (le_trans (le_of_eq ?_) hcard) _
  congr

open Filter Topology

/-- Splitting a word count at an earlier cutoff. -/
theorem diagonal_wordCount_split {C : Type*} [DecidableEq C]
    (x : ℕ → C) {k : ℕ} (u : Fin k → C) {a N : ℕ} (h : a ≤ N) :
    (wordCount x (List.ofFn u) N : ℝ) = (wordCount x (List.ofFn u) a : ℝ) +
      ((((Finset.Ico a N).filter (fun i => wordAt x i k = u)).card : ℕ) : ℝ) := by
  rw [wordCount_ofFn_eq_card, wordCount_ofFn_eq_card, Finset.range_eq_Ico,
    Finset.range_eq_Ico, card_filter_Ico_split (Nat.zero_le a) h]
  push_cast
  ring

/-- A word count below `N` is at most `N`. -/
theorem wordCount_le_cutoff {C : Type*} [DecidableEq C]
    (x : ℕ → C) {k : ℕ} (u : Fin k → C) (N : ℕ) :
    wordCount x (List.ofFn u) N ≤ N := by
  rw [wordCount_ofFn_eq_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Every block mass of a block family is at most one. -/
theorem blockLaw_le_one {C : Type*} [Fintype C] (μ : BlockFamily C)
    (k : ℕ) (u : Fin k → C) : μ.law k u ≤ 1 := by
  rw [← μ.normalized k]
  exact Finset.single_le_sum (fun w _ => μ.nonneg k w) (Finset.mem_univ u)

/-- An empirical error below `ε` is a count error below `N ε`. -/
theorem count_error_of_empirical {C : Type*} [DecidableEq C]
    (x : ℕ → C) {k : ℕ} (u : Fin k → C) (N : ℕ) (a ε : ℝ)
    (h : |empiricalLaw x N k u - a| < ε) :
    |(wordCount x (List.ofFn u) N : ℝ) - (N : ℝ) * a| ≤ (N : ℝ) * ε := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [wordCount]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have heq : (wordCount x (List.ofFn u) N : ℝ) - (N : ℝ) * a =
        (N : ℝ) * (empiricalLaw x N k u - a) := by
      unfold empiricalLaw
      field_simp
    rw [heq, abs_mul, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_left h.le hNpos.le

/-- Word-count error of the pasted sequence at a cutoff of `P` in
`[M (m + 1), M (m + 2)]`, when each approximant is accurate at the cutoffs
of `P` past the previous cut (Kamae 1973, §§3.4 and 4.2). -/
theorem diagonal_block_error {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (γ : ℕ → ℕ → C) {M : ℕ → ℕ} (hM : StrictMono M)
    (P : Set ℕ)
    (hacc : ∀ m N, M m ≤ N → N ∈ P → ∀ k ≤ m + 2, ∀ u : Fin k → C,
      |(wordCount (γ (m + 1)) (List.ofFn u) N : ℝ) - (N : ℝ) * μ.law k u| ≤
        (N : ℝ) / ((m : ℝ) + 2))
    (hMP : ∀ m, M m ∈ P)
    (hgrow : ∀ m, (m + 2) * (M m + 1) ≤ M (m + 1))
    (m N k : ℕ) (u : Fin k → C) (hk : k ≤ m + 2)
    (hNP : N ∈ P) (h1 : M (m + 1) ≤ N) (h2 : N ≤ M (m + 1 + 1)) :
    |(wordCount (diagonalPaste hM γ) (List.ofFn u) N : ℝ) - (N : ℝ) * μ.law k u| ≤
      (2 * (k : ℝ) + 5) * ((N : ℝ) / ((m : ℝ) + 2)) := by
  have hmm : M m ≤ M (m + 1) := hM.monotone (Nat.le_succ m)
  have hs1 := diagonal_wordCount_split (diagonalPaste hM γ) u h1
  have hs2 := diagonal_wordCount_split (diagonalPaste hM γ) u hmm
  have hg1 := diagonal_wordCount_split (γ (m + 1 + 1)) u h1
  have hg2 := diagonal_wordCount_split (γ (m + 1)) u hmm
  have hw1 := diagonalPaste_window_count_le hM γ (m + 1) N k u h1 h2
  have hw2 := diagonalPaste_window_count_le hM γ m (M (m + 1)) k u hmm le_rfl
  have ha1 := hacc (m + 1) N h1 hNP k (by omega) u
  have ha2 := hacc (m + 1) (M (m + 1)) le_rfl (hMP _) k (by omega) u
  have ha3 := hacc m (M (m + 1)) hmm (hMP _) k hk u
  have ha4 := hacc m (M m) le_rfl (hMP m) k hk u
  have hb0 : |(wordCount (diagonalPaste hM γ) (List.ofFn u) (M m) : ℝ) -
      ((M m : ℕ) : ℝ) * μ.law k u| ≤ ((M m : ℕ) : ℝ) := by
    have hc0 : (wordCount (diagonalPaste hM γ) (List.ofFn u) (M m) : ℝ) ≤ ((M m : ℕ) : ℝ) := by
      exact_mod_cast wordCount_le_cutoff _ u (M m)
    have hc1 : (0 : ℝ) ≤ (wordCount (diagonalPaste hM γ) (List.ofFn u) (M m) : ℝ) :=
      Nat.cast_nonneg _
    have hl0 := μ.nonneg k u
    have hl1 := blockLaw_le_one μ k u
    have hMm : (0 : ℝ) ≤ ((M m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hp0 : 0 ≤ ((M m : ℕ) : ℝ) * μ.law k u := mul_nonneg hMm hl0
    have hp1 : ((M m : ℕ) : ℝ) * μ.law k u ≤ ((M m : ℕ) : ℝ) := by
      calc ((M m : ℕ) : ℝ) * μ.law k u ≤ ((M m : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hl1 hMm
        _ = ((M m : ℕ) : ℝ) := mul_one _
    rw [abs_le]
    constructor <;> linarith
  -- Scale comparisons, with `d = m + 2`.
  have hd : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hgR : ((m : ℝ) + 2) * (((M m : ℕ) : ℝ) + 1) ≤ ((M (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast hgrow m
  have hNR : ((M (m + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hMm0 : (0 : ℝ) ≤ ((M m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM10 : (0 : ℝ) ≤ ((M (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hq1 : ((M m : ℕ) : ℝ) ≤ (N : ℝ) / ((m : ℝ) + 2) := by
    rw [le_div_iff₀ hd]
    linarith
  have hq0 : (1 : ℝ) ≤ (N : ℝ) / ((m : ℝ) + 2) := by
    rw [le_div_iff₀ hd]
    have := mul_nonneg hm0 hMm0
    linarith
  have hq2 : (N : ℝ) / (((m + 1 : ℕ) : ℝ) + 2) ≤ (N : ℝ) / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left hN0 hd (by push_cast; linarith)
  have hq3 : ((M (m + 1) : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 2) ≤
      (N : ℝ) / ((m : ℝ) + 2) :=
    (div_le_div_of_nonneg_left hM10 hd (by push_cast; linarith)).trans
      (div_le_div_of_nonneg_right hNR hd.le)
  have hq4 : ((M (m + 1) : ℕ) : ℝ) / ((m : ℝ) + 2) ≤ (N : ℝ) / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_right hNR hd.le
  have hq5 : ((M m : ℕ) : ℝ) / ((m : ℝ) + 2) ≤ (N : ℝ) / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_right
      (((Nat.cast_le (α := ℝ)).2 hmm).trans hNR) hd.le
  have hk0 : (k : ℝ) ≤ (k : ℝ) * ((N : ℝ) / ((m : ℝ) + 2)) := by
    have := mul_le_mul_of_nonneg_left hq0 (Nat.cast_nonneg (α := ℝ) k)
    linarith
  rw [abs_le] at hw1 hw2 ha1 ha2 ha3 ha4 hb0 ⊢
  constructor <;> linarith

/-- A sequence bounded by `c / (m + 2)` at the cutoffs of `P` in
`[M (m + 1), M (m + 2))`, for `m` past `m1`, tends to zero along `P`. -/
theorem tendsto_zero_of_segment_bound {M : ℕ → ℕ} (hM : StrictMono M)
    (P : Set ℕ) (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (m1 : ℕ)
    (hb : ∀ m N, m1 ≤ m → M (m + 1) ≤ N → N < M (m + 1 + 1) → N ∈ P →
      |f N| ≤ c / ((m : ℝ) + 2)) :
    Tendsto f (atTop ⊓ 𝓟 P) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (c / ε)
  have hlt : c / (((max m0 m1 : ℕ) : ℝ) + 2) < ε := by
    have hpos : (0 : ℝ) < ((max m0 m1 : ℕ) : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hm0
    have : (m0 : ℝ) ≤ ((max m0 m1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m0 m1
    have := mul_le_mul_of_nonneg_left this hε.le
    linarith
  refine Filter.eventually_inf_principal.2 (eventually_atTop.2
    ⟨M (max m0 m1 + 1), fun N hN hP => ?_⟩)
  have hex := exists_lt_cut hM N
  have hspec : N < M (Nat.find hex) := Nat.find_spec hex
  have hge : max m0 m1 + 2 ≤ Nat.find hex := by
    by_contra hcon
    have hle : Nat.find hex ≤ max m0 m1 + 1 := by omega
    have := hM.monotone hle
    omega
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 + 1 := ⟨Nat.find hex - 2, by omega⟩
  have hlow : M (m + 1) ≤ N := by
    have := Nat.find_min hex (show m + 1 < Nat.find hex by omega)
    omega
  have hup : N < M (m + 1 + 1) := hm ▸ hspec
  have hmm : max m0 m1 ≤ m := by omega
  have hbN := hb m N ((le_max_right m0 m1).trans hmm) hlow hup hP
  have hmono : c / ((m : ℝ) + 2) ≤ c / (((max m0 m1 : ℕ) : ℝ) + 2) :=
    div_le_div_of_nonneg_left hc (by positivity) (by exact_mod_cast (by omega : max m0 m1 + 2 ≤ m + 2))
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Cut points in `S`: the first above `b0`, each next one above
`b m (M m)`. -/
noncomputable def diagonalCuts {S : Set ℕ} (hS : S.Infinite)
    (b : ℕ → ℕ → ℕ) (b0 : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (hS.exists_gt b0)
  | m + 1 => Classical.choose (hS.exists_gt (b m (diagonalCuts hS b b0 m)))

theorem diagonalCuts_zero {S : Set ℕ} (hS : S.Infinite)
    (b : ℕ → ℕ → ℕ) (b0 : ℕ) :
    diagonalCuts hS b b0 0 ∈ S ∧ b0 < diagonalCuts hS b b0 0 := by
  unfold diagonalCuts
  exact Classical.choose_spec (hS.exists_gt b0)

theorem diagonalCuts_succ {S : Set ℕ} (hS : S.Infinite)
    (b : ℕ → ℕ → ℕ) (b0 : ℕ) (m : ℕ) :
    diagonalCuts hS b b0 (m + 1) ∈ S ∧
      b m (diagonalCuts hS b b0 m) < diagonalCuts hS b b0 (m + 1) := by
  conv => enter [1, 1]; unfold diagonalCuts
  conv => enter [2, 2]; unfold diagonalCuts
  exact Classical.choose_spec (hS.exists_gt (b m (diagonalCuts hS b b0 m)))

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.exists_lt_cut
#print axioms Agafonov.Kamae1973.diagonalPaste_eq
#print axioms Agafonov.Kamae1973.diagonalPaste_window_count_le
#print axioms Agafonov.Kamae1973.diagonalPaste_disagreement_le
#print axioms Agafonov.Kamae1973.diagonal_block_error
#print axioms Agafonov.Kamae1973.tendsto_zero_of_segment_bound
