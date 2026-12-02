import Agafonov.Kamae1973.FiniteMeanErgodic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Internal word frequencies and typical words

For an ergodic finite block family, almost all sufficiently long words
have all their short internal word frequencies close to the corresponding
block-law masses. This is the finite-word typicality statement in
Kamae (1973), §3.1.

The proof compares each internal frequency with the cylinder average over
the first `L - k` starts of the word, which differs from it by at most
`1 / (L - k)`; Chebyshev's inequality bounds the mass of the words where that
average is far from the cylinder mass by the squared deviation, which tends
to zero by `ergodic_corr_iff_mean_ergodic`; a union bound over the finitely
many words of length at most `r` finishes.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The number of occurrences of a word among all internal starting
positions of a finite word. Kamae (1973), §3.1. -/
noncomputable def internalWordCount
    {C : Type*} [Fintype C]
    (L k : ℕ) (v : Fin L → C) (u : Fin k → C) : ℕ := by
  classical
  exact
    ((Finset.univ : Finset (Fin (L + 1 - k))).filter fun i =>
      ∀ j : Fin k, v ⟨i.val + j.val, by omega⟩ = u j).card

/-- The proportion of internal starting positions carrying a specified
word. Kamae (1973), §3.1. -/
noncomputable def internalWordFrequency
    {C : Type*} [Fintype C]
    (L k : ℕ) (v : Fin L → C) (u : Fin k → C) : ℝ :=
  (internalWordCount L k v u : ℝ) / ((L + 1 - k : ℕ) : ℝ)

/-- The finite set of words whose internal frequencies approximate all
block-law masses through length r. Kamae (1973), §3.1. -/
noncomputable def goodWords
    {C : Type*} [Fintype C]
    (μ : BlockFamily C) (r : ℕ) (ε : ℝ) (L : ℕ) :
    Finset (Fin L → C) := by
  classical
  exact (Finset.univ : Finset (Fin L → C)).filter fun v =>
    ∀ k ≤ r, ∀ u : Fin k → C,
      |internalWordFrequency L k v u - μ.law k u| < ε

/-- Membership in the typical-word set is exactly simultaneous accuracy
of every internal frequency through length r. Kamae (1973), §3.1. -/
theorem mem_goodWords_iff
    {C : Type*} [Fintype C]
    (μ : BlockFamily C) (r : ℕ) (ε : ℝ) (L : ℕ)
    (v : Fin L → C) :
    v ∈ goodWords μ r ε L ↔
      ∀ k ≤ r, ∀ u : Fin k → C,
        |internalWordFrequency L k v u - μ.law k u| < ε := by
  simp [goodWords]

open Filter Topology

/-- The indicator, as a real number, that the word `u` occurs in `v` at
start `i` (and fits inside `v`). -/
private noncomputable def hitAt {C : Type*} (L k : ℕ) (v : Fin L → C)
    (u : Fin k → C) (i : ℕ) : ℝ := by
  classical
  exact if ∃ h : i + k ≤ L, ∀ j : Fin k, v ⟨i + j.val, by omega⟩ = u j then 1 else 0

private theorem hitAt_nonneg {C : Type*} (L k : ℕ) (v : Fin L → C)
    (u : Fin k → C) (i : ℕ) : 0 ≤ hitAt L k v u i := by
  unfold hitAt
  split_ifs <;> norm_num

private theorem hitAt_le_one {C : Type*} (L k : ℕ) (v : Fin L → C)
    (u : Fin k → C) (i : ℕ) : hitAt L k v u i ≤ 1 := by
  unfold hitAt
  split_ifs <;> norm_num

private theorem internalWordCount_eq_sum {C : Type*} [Fintype C]
    (L k : ℕ) (v : Fin L → C) (u : Fin k → C) :
    (internalWordCount L k v u : ℝ) =
      ∑ i ∈ Finset.range (L + 1 - k), hitAt L k v u i := by
  classical
  unfold internalWordCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_range (fun i => hitAt L k v u i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold hitAt
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact if_congr ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩ rfl rfl

private theorem cylinderAverageMass_prefix_eq_sum {C : Type*} [Fintype C]
    (L k N : ℕ) (h : N + k ≤ L) (v : Fin L → C) (u : Fin k → C) :
    cylinderAverageMass k u N (fun t => v (Fin.castLE h t)) =
      (∑ i ∈ Finset.range N, hitAt L k v u i) / (N : ℝ) := by
  classical
  unfold cylinderAverageMass
  rw [Finset.sum_range (fun i => hitAt L k v u i)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold hitAt
  exact if_congr ⟨fun hh => ⟨by omega, hh⟩, fun ⟨_, hh⟩ => hh⟩ rfl rfl

/-- The internal frequency and the cylinder average over the first `L - k`
starts differ by at most `1 / (L - k)`. -/
private theorem freq_sub_avg_le {C : Type*} [Fintype C]
    (L k : ℕ) (v : Fin L → C) (u : Fin k → C) (hk : k < L) :
    |internalWordFrequency L k v u -
        cylinderAverageMass k u (L - k)
          (fun t => v (Fin.castLE (by omega : L - k + k ≤ L) t))| ≤
      1 / ((L - k : ℕ) : ℝ) := by
  have hN1 : L + 1 - k = (L - k) + 1 := by omega
  unfold internalWordFrequency
  rw [internalWordCount_eq_sum, cylinderAverageMass_prefix_eq_sum, hN1,
    Finset.sum_range_succ]
  set N := L - k with hNdef
  set A := ∑ i ∈ Finset.range N, hitAt L k v u i with hAdef
  set b := hitAt L k v u N with hbdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => hitAt_nonneg L k v u i)
  have hAN : A ≤ N := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => hitAt_le_one L k v u i)
    simpa using h
  have hb0 : 0 ≤ b := hitAt_nonneg L k v u N
  have hb1 : b ≤ 1 := hitAt_le_one L k v u N
  have key : (A + b) / ((N + 1 : ℕ) : ℝ) - A / N = (N * b - A) / (N * (N + 1)) := by
    push_cast
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (show (0 : ℝ) < N * (N + 1) by positivity),
    div_le_iff₀ (show (0 : ℝ) < N * (N + 1) by positivity)]
  have habs : |(N : ℝ) * b - A| ≤ N := by
    rw [abs_le]
    constructor <;> nlinarith
  have hsimp : 1 / (N : ℝ) * (N * (N + 1)) = N + 1 := by
    field_simp
  rw [hsimp]
  linarith

/-- Kamae (1973), §3.1: for an ergodic block family, the words of length
`L` whose internal frequencies of all words of length at most `r` are
`ε`-close to their masses carry mass more than `1 - ε` for all large `L`. -/
theorem finite_mean_ergodic_typical_words
    {C : Type*} [Fintype C]
    (μ : BlockFamily C) (herg : IsErgodicBlockFamily μ)
    (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in Filter.atTop,
      (∑ v ∈ goodWords μ r ε L, μ.law L v) > 1 - ε := by
  classical
  have hdev := (ergodic_corr_iff_mean_ergodic μ).1 herg
  let D : (Σ k : Fin (r + 1), (Fin k.val → C)) → ℕ → ℝ := fun x L =>
    cylinderL2DeviationSq μ x.1.val x.2 (L - x.1.val)
  have hD : ∀ x, Tendsto (fun L => D x L) atTop (𝓝 0) := fun x =>
    (hdev x.1.val x.2).comp (tendsto_sub_atTop_nat x.1.val)
  have hE : Tendsto (fun L => ∑ x, 4 / ε ^ 2 * D x L) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Σ k : Fin (r + 1), (Fin k.val → C)))
      (fun x _ => (hD x).const_mul (4 / ε ^ 2))
    simpa using h
  have hE' : ∀ᶠ L in atTop, ∑ x, 4 / ε ^ 2 * D x L < ε :=
    (tendsto_order.1 hE).2 ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hsmall : ∀ᶠ L : ℕ in atTop, r + 1 ≤ L ∧ ∀ k ≤ r,
      1 / ((L - k : ℕ) : ℝ) ≤ ε / 2 := by
    refine Filter.eventually_atTop.2 ⟨M + r + 1, fun L hL => ⟨by omega, fun k hk => ?_⟩⟩
    have hx : (M : ℝ) + 1 ≤ ((L - k : ℕ) : ℝ) := by
      have : M + 1 ≤ L - k := by omega
      exact_mod_cast this
    have hxpos : (0 : ℝ) < ((L - k : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith
    rw [div_le_iff₀ hxpos]
    have h2 := (div_lt_iff₀ hε).1 hM
    nlinarith
  filter_upwards [hE', hsmall] with L hL hLs
  obtain ⟨hLr, hLε⟩ := hLs
  let ind : (Σ k : Fin (r + 1), (Fin k.val → C)) → (Fin L → C) → ℝ := fun x v =>
    if ε ≤ |internalWordFrequency L x.1.val v x.2 - μ.law x.1.val x.2| then 1 else 0
  have hind_nonneg : ∀ x v, 0 ≤ ind x v := by
    intro x v
    simp only [ind]
    split_ifs <;> norm_num
  have hcheb : ∀ x (v : Fin L → C), ind x v ≤
      4 / ε ^ 2 * (cylinderAverageMass x.1.val x.2 (L - x.1.val)
        (fun t => v (Fin.castLE (by omega : L - x.1.val + x.1.val ≤ L) t)) -
          μ.law x.1.val x.2) ^ 2 := by
    intro x v
    have hk : x.1.val < L := by have := x.1.isLt; omega
    have hclose := freq_sub_avg_le L x.1.val v x.2 hk
    have hsm := hLε x.1.val (Nat.lt_succ_iff.mp x.1.isLt)
    simp only [ind]
    split_ifs with hbad
    · have hfar : ε / 2 ≤
          |cylinderAverageMass x.1.val x.2 (L - x.1.val)
            (fun t => v (Fin.castLE (by omega : L - x.1.val + x.1.val ≤ L) t)) -
            μ.law x.1.val x.2| := by
        have htri := abs_sub_abs_le_abs_sub
          (internalWordFrequency L x.1.val v x.2 - μ.law x.1.val x.2)
          (cylinderAverageMass x.1.val x.2 (L - x.1.val)
            (fun t => v (Fin.castLE (by omega : L - x.1.val + x.1.val ≤ L) t)) -
            μ.law x.1.val x.2)
        have hrw : internalWordFrequency L x.1.val v x.2 - μ.law x.1.val x.2 -
            (cylinderAverageMass x.1.val x.2 (L - x.1.val)
              (fun t => v (Fin.castLE (by omega : L - x.1.val + x.1.val ≤ L) t)) -
              μ.law x.1.val x.2) =
            internalWordFrequency L x.1.val v x.2 -
              cylinderAverageMass x.1.val x.2 (L - x.1.val)
                (fun t => v (Fin.castLE (by omega : L - x.1.val + x.1.val ≤ L) t)) := by
          ring
        rw [hrw] at htri
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hfar 2
      rw [sq_abs] at hsq
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · positivity
  have hexp : ∀ x, ∑ v : Fin L → C, μ.law L v *
      (4 / ε ^ 2 * (cylinderAverageMass x.1.val x.2 (L - x.1.val)
        (fun t => v (Fin.castLE (by omega : L - x.1.val + x.1.val ≤ L) t)) -
          μ.law x.1.val x.2) ^ 2) = 4 / ε ^ 2 * D x L := by
    intro x
    have hle : L - x.1.val + x.1.val ≤ L := by omega
    rw [BlockFamily.sum_law_mul_prefix μ hle
      (fun z => 4 / ε ^ 2 * (cylinderAverageMass x.1.val x.2 (L - x.1.val) z -
        μ.law x.1.val x.2) ^ 2)]
    simp only [D, cylinderL2DeviationSq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  have hbad : ∀ v ∉ goodWords μ r ε L, 1 ≤ ∑ x, ind x v := by
    intro v hv
    have hex : ∃ x : (Σ k : Fin (r + 1), (Fin k.val → C)),
        ε ≤ |internalWordFrequency L x.1.val v x.2 - μ.law x.1.val x.2| := by
      by_contra hno
      apply hv
      rw [mem_goodWords_iff]
      intro k hk u
      by_contra hlt
      exact hno ⟨⟨⟨k, by omega⟩, u⟩, not_lt.mp hlt⟩
    obtain ⟨x, hx⟩ := hex
    have h1 : ind x v = 1 := by simp only [ind]; rw [if_pos hx]
    rw [← h1]
    exact Finset.single_le_sum (fun y _ => hind_nonneg y v) (Finset.mem_univ x)
  have hcompl : ∑ v ∈ (goodWords μ r ε L)ᶜ, μ.law L v < ε := by
    calc ∑ v ∈ (goodWords μ r ε L)ᶜ, μ.law L v
        ≤ ∑ v ∈ (goodWords μ r ε L)ᶜ, μ.law L v * ∑ x, ind x v := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have := hbad v (Finset.mem_compl.mp hv)
          nlinarith [μ.nonneg L v]
      _ ≤ ∑ v : Fin L → C, μ.law L v * ∑ x, ind x v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun v _ _ => mul_nonneg (μ.nonneg L v)
              (Finset.sum_nonneg (fun x _ => hind_nonneg x v)))
      _ = ∑ x, ∑ v : Fin L → C, μ.law L v * ind x v := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ x, 4 / ε ^ 2 * D x L := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          rw [← hexp x]
          exact Finset.sum_le_sum (fun v _ =>
            mul_le_mul_of_nonneg_left (hcheb x v) (μ.nonneg L v))
      _ < ε := hL
  have htot := Finset.sum_add_sum_compl (goodWords μ r ε L) (fun v => μ.law L v)
  rw [μ.normalized L] at htot
  linarith

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.mem_goodWords_iff
#print axioms Agafonov.Kamae1973.finite_mean_ergodic_typical_words
