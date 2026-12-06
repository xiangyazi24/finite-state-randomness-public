module
public import Agafonov.Algthermo.Heads.BlockReplay
public import Agafonov.Algthermo.Heads.ParityShielding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-!
# Multiplier tails from a fair leader window

The input side of head-product sharpness (Selection-based multi-head
Kamae–Weiss, §3.10.1) fixes a starting state and tail positions before
using a fair leader word. The old view may have dependencies. Its law
is integrated over the fixed replay, and the actual configuration is
handled by a finite union.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem measure_finite_profile_bad {Ω A B : Type*}
    [MeasurableSpace Ω] [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → A) (Y : Ω → B) (hX : Measurable X) (c r : ℝ≥0∞)
    (hjoint : ∀ x y, μ {ω | X ω = x ∧ Y ω = y} = μ {ω | X ω = x} * c)
    (bad : A → Finset B) (hcard : ∀ x, (bad x).card * c ≤ r) :
    μ {ω | Y ω ∈ bad (X ω)} ≤ r := by
  have he : {ω | Y ω ∈ bad (X ω)} =
      ⋃ x : A, ⋃ y ∈ bad x, {ω | X ω = x ∧ Y ω = y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨X ω,Y ω,h,rfl,rfl⟩
    · rintro ⟨x,y,hy,rfl,rfl⟩
      exact hy
  have hunion : (⋃ x ∈ (Finset.univ : Finset A), {ω | X ω = x}) = Set.univ := by
    ext ω
    simp
  have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint (fun x => {ω | X ω = x}) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun z hz hz' => hab (hz.symm.trans hz'))
  have hsum : (∑ x : A, μ {ω | X ω = x}) = 1 := by
    rw [← measure_biUnion_finset hdisj (fun x _ => hX (measurableSet_singleton x)),
      hunion, measure_univ]
  rw [he]
  calc
    _ ≤ ∑ x : A, μ (⋃ y ∈ bad x, {ω | X ω = x ∧ Y ω = y}) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ x : A, μ {ω | X ω = x} * r := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ ≤ ∑ y ∈ bad x, μ {ω | X ω = x ∧ Y ω = y} := measure_biUnion_finset_le _ _
        _ = μ {ω | X ω = x} * ((bad x).card * c) := by
          simp only [hjoint, Finset.sum_const, nsmul_eq_mul]
          ac_rfl
        _ ≤ _ := mul_le_mul_right (hcard x) _
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem blockTrace_prod_nonneg {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (u : List (Fin 2)) :
    0 ≤ (blockTrace G v s p u).factors.prod := by
  induction u using List.reverseRecOn with
  | nil => simp [blockTrace]
  | append_singleton u a ih =>
    have he : blockTrace G v s p (u ++ [a]) = G.traceStep (blockTrace G v s p u) a := by
      simp [blockTrace, List.foldl_append]
    rw [he]
    simp only [AdaptiveMultiheadGambler.traceStep, List.prod_append, List.prod_singleton]
    exact mul_nonneg ih (G.factor_nonneg _ _)

/-- The Markov counting bound for the multiplier of a fixed replay with
its old word held constant. -/
theorem blockTrace_bad_fraction {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) (L : ℕ) (T : ℝ) (hT : 0 < T) :
    (((Finset.univ : Finset (Fin L → Fin 2)).filter (fun w =>
        T ≤ (blockTrace G v s p (List.ofFn w)).factors.prod)).card : ℝ≥0∞) *
      ((2 : ℝ≥0∞)⁻¹)^L ≤ ENNReal.ofReal (1 / T) := by
  let B := (Finset.univ : Finset (Fin L → Fin 2)).filter (fun w =>
    T ≤ (blockTrace G v s p (List.ofFn w)).factors.prod)
  have hsum : (B.card : ℝ) * T ≤ (2 : ℝ)^L := by
    calc
      _ = ∑ _w ∈ B, T := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ B, (blockTrace G v s p (List.ofFn w)).factors.prod := by
        apply Finset.sum_le_sum
        intro w hw
        exact (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : Fin L → Fin 2, (blockTrace G v s p (List.ofFn w)).factors.prod := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        intro w _ _
        exact blockTrace_prod_nonneg G v s p _
      _ = _ := blockTrace_uniform_sum G v s p L
  have hratio : (B.card : ℝ) * ((2 : ℝ)⁻¹)^L ≤ 1 / T := by
    apply (le_div_iff₀ hT).2
    have hpow : 0 < (2 : ℝ)^L := by positivity
    rw [inv_pow]
    calc
      (B.card : ℝ) * ((2 : ℝ)^L)⁻¹ * T = ((B.card : ℝ) * T) * ((2 : ℝ)^L)⁻¹ := by ring
      _ ≤ (2 : ℝ)^L * ((2 : ℝ)^L)⁻¹ := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hpow.le)
      _ = 1 := mul_inv_cancel₀ hpow.ne'
  have H := ENNReal.ofReal_le_ofReal hratio
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat] at H
  exact H

/-- The old cells a fixed configuration may read before a block ends. -/
def oldReadWindow {k : ℕ} (N L : ℕ) (p : Fin k → ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t => ∃ i, p i ≤ t ∧ t ≤ p i + L)

/-- The multiplier of a fixed configuration has a conditional Markov
bound if the leader word is uniform given the old view. -/
theorem blockTrace_tail_of_uniform_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → ℕ → Fin 2)
    (hx : ∀ t, Measurable (fun ω => x ω t))
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (s : Fin q)
    (p : Fin k → ℕ) (N L : ℕ) (T : ℝ) (hT : 0 < T)
    (hfair : ∀ (v : ↥(oldReadWindow N L p) → Fin 2) (w : Fin L → Fin 2),
      μ {ω | (fun i : ↥(oldReadWindow N L p) => x ω i.val) = v ∧
          (fun i : Fin L => x ω (N + i.val)) = w} =
        μ {ω | (fun i : ↥(oldReadWindow N L p) => x ω i.val) = v} * ((2 : ℝ≥0∞)⁻¹)^L) :
    μ {ω | T ≤ (blockTrace G (prefixList (x ω) N) s p
      (prefixList (fun i => x ω (N + i)) L)).factors.prod} ≤ ENNReal.ofReal (1 / T) := by
  let A := ↥(oldReadWindow N L p) → Fin 2
  let X (ω : Ω) : A := fun i => x ω i.val
  let Y (ω : Ω) : Fin L → Fin 2 := fun i => x ω (N + i.val)
  let pad (v : A) (t : ℕ) : Fin 2 := if ht : t ∈ oldReadWindow N L p then v ⟨t,ht⟩ else 0
  let bad (v : A) := (Finset.univ : Finset (Fin L → Fin 2)).filter (fun w =>
    T ≤ (blockTrace G (prefixList (pad v) N) s p (List.ofFn w)).factors.prod)
  have hX : Measurable X := Measurable.of_eval (fun i => hx i.val)
  have he : {ω | T ≤ (blockTrace G (prefixList (x ω) N) s p
      (prefixList (fun i => x ω (N + i)) L)).factors.prod} = {ω | Y ω ∈ bad (X ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, bad, Finset.mem_filter, Finset.mem_univ, true_and]
    change T ≤ (blockTrace G (prefixList (x ω) N) s p (List.ofFn (Y ω))).factors.prod ↔ _
    have H := blockTrace_local G (prefixList (x ω) N) (prefixList (pad (X ω)) N)
      (by simp) s p (List.ofFn (Y ω)) (by
        intro i t ht hleft hright
        have hmem : t ∈ oldReadWindow N L p := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr (by simpa using ht), i, hleft, ?_⟩
          simpa using hright
        simp [prefixList, pad, hmem, X])
    rw [H.2.2]
  rw [he]
  exact measure_finite_profile_bad μ X Y hX _ _ hfair bad (fun v =>
    blockTrace_bad_fraction G (prefixList (pad v) N) s p L T hT)

/-- When every parity group visible to the leader misses a role, the
fixed-configuration multiplier on the parity tape has the uniform-window
Markov bound. -/
theorem parityTape_blockTrace_tail {d q k : ℕ} (hd : 0 < d) (a : ℕ → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (embed : ℕ × Fin d → ℕ)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (s : Fin q)
    (p : Fin k → ℕ) (N L : ℕ) (T : ℝ) (hT : 0 < T)
    (hmiss : ∀ m, (∃ t ∈ Finset.Ico N (N+L), parityTapeLabel embed t = Sum.inl m) →
      ∃ i : Fin d, ∀ t ∈ oldReadWindow N L p ∪ Finset.Ico N (N+L),
        parityTapeLabel embed t = Sum.inl m → parityTapeSlot hd embed t ≠ i) :
    let x := parityGroupTape hd embed
    parityTapeMeasure hd a ha {ω | T ≤ (blockTrace G (prefixList (x ω) N) s p
      (prefixList (fun i => x ω (N + i)) L)).factors.prod} ≤ ENNReal.ofReal (1 / T) := by
  let x := parityGroupTape hd embed
  apply blockTrace_tail_of_uniform_window (parityTapeMeasure hd a ha) x
    (fun t => (measurable_pi_apply (parityTapeSlot hd embed t)).comp
      (measurable_pi_apply (parityTapeLabel embed t))) G s p N L T hT
  let old := oldReadWindow N L p
  let leader := Finset.Ico N (N+L)
  have hdisj : Disjoint old leader := by
    apply Finset.disjoint_left.mpr
    intro t h₁ h₂
    exact (not_lt_of_ge (Finset.mem_Ico.mp h₂).1) (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1)
  intro v w
  let word (t : ℕ) : Fin 2 := if ht : t ∈ old then v ⟨t,ht⟩ else
    if ht : t-N < L then w ⟨t-N,ht⟩ else 0
  have hold (t : ℕ) (ht : t ∈ old) : word t = v ⟨t,ht⟩ := dite_eq_left ht
  have hleader (t : ℕ) (ht : t ∈ leader) : word t = w ⟨t-N, by
      have h := Finset.mem_Ico.mp ht
      omega⟩ := by
    have h := Finset.mem_Ico.mp ht
    have hnot : t ∉ old := fun h' => Finset.disjoint_left.mp hdisj h' ht
    simp [word, hnot, show t-N < L by omega]
  have E₁ : {ω | (fun i : ↥old => x ω i.val) = v} =
      {ω | ∀ t ∈ old, x ω t = word t} := by
    ext ω
    constructor
    · intro hw t ht
      exact (congrFun hw ⟨t,ht⟩).trans (hold t ht).symm
    · intro hw
      funext i
      exact (hw i.val i.property).trans (hold i.val i.property)
  have E₂ : {ω | (fun i : Fin L => x ω (N + i.val)) = w} =
      {ω | ∀ t ∈ leader, x ω t = word t} := by
    ext ω
    constructor
    · intro hw t ht
      have h := Finset.mem_Ico.mp ht
      have hi : t - N < L := by omega
      have hv := congrFun hw (⟨t - N, hi⟩ : Fin L)
      exact ((by simpa only [Nat.add_sub_of_le h.1] using hv) : x ω t = w ⟨t-N,hi⟩).trans
        (hleader t ht).symm
    · intro hw
      funext i
      have hi : N + i.val ∈ leader := Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,
        Nat.add_lt_add_left i.isLt _⟩
      exact (hw _ hi).trans (by simpa using hleader _ hi)
  change parityTapeMeasure hd a ha
    ({ω | (fun i : ↥old => x ω i.val) = v} ∩ {ω | (fun i : Fin L => x ω (N + i.val)) = w}) = _
  rw [E₁, E₂]
  have hset : {ω | ∀ t ∈ old, x ω t = word t} ∩ {ω | ∀ t ∈ leader, x ω t = word t} =
      {ω | ∀ t ∈ old ∪ leader, x ω t = word t} := by
    ext ω
    constructor
    · intro h t ht
      rcases Finset.mem_union.mp ht with ho | hl
      · exact h.1 t ho
      · exact h.2 t hl
    · intro h
      exact ⟨fun t ht => h t (Finset.mem_union.mpr (Or.inl ht)),
        fun t ht => h t (Finset.mem_union.mpr (Or.inr ht))⟩
  rw [hset, parityTape_window_mass hd a ha embed old leader hdisj word hmiss,
    show leader.card = L by simp [leader, Nat.card_Ico]]

end
end Agafonov.Algthermo.Heads
