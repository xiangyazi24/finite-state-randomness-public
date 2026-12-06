module
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.Algthermo.Order.AffineQueries
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# Matchings of incomparable ranks

In the geometric obstruction cited in item 7, Theorem 1, a positive
upper density of rank pairs avoids any fixed finite family of physical
affine equations. Diagonalization and two-coloring give one matching.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology

noncomputable section

/-- A pointwise tail implication bounds the frequency up to an initial interval. -/
theorem frequency_le_frequency_add_initial (P Q : ℕ → Prop) (M N : ℕ)
    (h : ∀ t < N, P t → M ≤ t → Q t) :
    frequency P N ≤ frequency Q N + (M : ℝ) / N := by
  classical
  let U := (Finset.range N).filter P
  have hp := Finset.card_filter_add_card_filter_not (s := U) (fun t => t < M)
  have hpre : (U.filter (fun t => t < M)).card ≤ M := by
    calc
      _ ≤ (Finset.range M).card :=
        Finset.card_le_card (fun _ ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
      _ = M := Finset.card_range _
  have htail : (U.filter (fun t => ¬ t < M)).card ≤ ((Finset.range N).filter Q).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hu, hm⟩ := Finset.mem_filter.mp ht
    obtain ⟨hn, ht⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hn, h t (Finset.mem_range.mp hn) ht (le_of_not_gt hm)⟩
  have hc : U.card ≤ ((Finset.range N).filter Q).card + M := by omega
  have hc' : (U.card : ℝ) ≤ (((Finset.range N).filter Q).card : ℝ) + M := by
    exact_mod_cast hc
  unfold frequency
  rw [← add_div]
  exact div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)

private theorem diagonal_frequency (B : ℕ → ℕ → Prop) (ε : ℝ) (hε : 0 < ε)
    (hB : ∀ k, ∃ᶠ N : ℕ in atTop, ε / 2 < frequency (B k) N)
    (hanti : ∀ j k, j ≤ k → ∀ t, B k t → B j t) :
    ∃ P : ℕ → Prop, (∀ t, P t → 0 < t) ∧
      (∃ᶠ N : ℕ in atTop, ε / 4 < frequency P N) ∧
      (∀ j, ∃ M, ∀ t ≥ M, P t → B j t) := by
  classical
  let Good (k m N : ℕ) : Prop :=
    m < N ∧ ε / 2 < frequency (B k) N ∧ (m : ℝ) / N < ε / 4
  have pickExists (k m : ℕ) : ∃ N : ℕ, Good k m N := by
    obtain ⟨l, hl⟩ := exists_nat_gt ((m : ℝ) / (ε / 4))
    have hquarter : 0 < ε / 4 := by positivity
    obtain ⟨N, hN, hf⟩ := frequently_atTop.mp (hB k) (max (m + 1) l)
    have hm : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) ((le_max_left _ _).trans hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hm)
    have hlN : (l : ℝ) ≤ N := by exact_mod_cast (le_max_right (m + 1) l).trans hN
    refine ⟨N, hm, hf, (div_lt_iff₀ hNpos).2 ?_⟩
    have hm' := (div_lt_iff₀ hquarter).1 (hl.trans_le hlN)
    simpa only [mul_comm] using hm'
  let pick := fun k m => Classical.choose (pickExists k m)
  let H : ℕ → ℕ := Nat.rec 1 fun k prev => pick k prev
  have hstep (k : ℕ) : Good k (H k) (H (k + 1)) := by
    change Good k (H k) (pick k (H k))
    exact Classical.choose_spec (pickExists k (H k))
  have hH : StrictMono H := strictMono_nat_of_lt_succ (fun k => (hstep k).1)
  let P : ℕ → Prop := fun t => 0 < t ∧ ∀ j, H j ≤ t → B j t
  refine ⟨P, fun _ ht => ht.1, ?_, fun j => ⟨H j, fun t ht hp => hp.2 j ht⟩⟩
  have hs (k : ℕ) : ε / 4 < frequency P (H (k + 1)) := by
    have hc := frequency_le_frequency_add_initial (B k) P (H k) (H (k + 1))
      (fun t ht hb hk => by
        have h0 : 1 ≤ H k := hH.monotone (Nat.zero_le k)
        refine ⟨by omega, fun j hj => hanti j k ?_ t hb⟩
        have hn : ¬ k + 1 ≤ j := fun hj' => (not_le_of_gt ht) ((hH.monotone hj').trans hj)
        omega)
    obtain ⟨_, hf, hr⟩ := hstep k
    linarith
  have hHs : StrictMono (fun k : ℕ => H (k + 1)) := by
    intro i j hij
    exact hH (Nat.add_lt_add_right hij 1)
  exact hHs.tendsto_atTop.frequently (Eventually.of_forall hs).frequently

private theorem log_rank_mul {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t) :
    Nat.log q (q * t) = Nat.log q t + 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ']
    exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q (by omega))
  · rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by omega) t) (by omega)

private theorem exists_matching_color {q : ℕ} (hq : 2 ≤ q) (P : ℕ → Prop)
    (hpositive : ∀ t, P t → 0 < t) (δ : ℝ)
    (hP : ∃ᶠ N : ℕ in atTop, δ < frequency P N) :
    ∃ S : ℕ → Prop, (∀ t, S t → P t) ∧ (∀ t, S t → ¬ S (q * t)) ∧
      (∃ᶠ N : ℕ in atTop, δ / 2 ≤ frequency S N) := by
  classical
  let A : ℕ → Prop := fun t => P t ∧ Nat.log q t % 2 = 0
  let B : ℕ → Prop := fun t => P t ∧ Nat.log q t % 2 ≠ 0
  let : DecidablePred A := fun t => Classical.propDecidable (A t)
  let : DecidablePred B := fun t => Classical.propDecidable (B t)
  have hpart (N : ℕ) : frequency A N + frequency B N = frequency P N := by
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.range N).filter P)
      (fun t => Nat.log q t % 2 = 0)
    have ha : ((Finset.range N).filter P).filter (fun t => Nat.log q t % 2 = 0) =
        (Finset.range N).filter A := by ext t; simp [A, and_assoc]
    have hb : ((Finset.range N).filter P).filter (fun t => Nat.log q t % 2 ≠ 0) =
        (Finset.range N).filter B := by ext t; simp [B, and_assoc]
    rw [ha, hb] at hc
    unfold frequency
    rw [← add_div, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ℝ) / (N : ℝ)) hc
  by_cases hA : ∃ᶠ N : ℕ in atTop, δ / 2 ≤ frequency A N
  · refine ⟨A, fun _ ha => ha.1, ?_, hA⟩
    intro t ha hqa
    have ht : Nat.log q t % 2 = 0 := ha.2
    have hqt : Nat.log q (q * t) % 2 = 0 := hqa.2
    rw [log_rank_mul hq (hpositive t ha.1)] at hqt
    omega
  · by_cases hB : ∃ᶠ N : ℕ in atTop, δ / 2 ≤ frequency B N
    · refine ⟨B, fun _ hb => hb.1, ?_, hB⟩
      intro t hb hqb
      have ht : Nat.log q t % 2 ≠ 0 := hb.2
      have hqt : Nat.log q (q * t) % 2 ≠ 0 := hqb.2
      rw [log_rank_mul hq (hpositive t hb.1)] at hqt
      omega
    · have ha : ∀ᶠ N : ℕ in atTop, ¬ δ / 2 ≤ frequency A N := not_not.mp hA
      have hb : ∀ᶠ N : ℕ in atTop, ¬ δ / 2 ≤ frequency B N := not_not.mp hB
      obtain ⟨N, hN, hnA, hnB⟩ := (hP.and_eventually (ha.and hb)).exists
      rw [← hpart N] at hN
      exfalso
      linarith only [hN, lt_of_not_ge hnA, lt_of_not_ge hnB]

private def rankEquations (k : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (Finset.Icc 1 k).product ((Finset.Icc 1 k).product (Finset.Icc (-(k : ℤ)) (k : ℤ)))

private theorem rankEquations_mem_iff (k : ℕ) (v : ℕ × ℕ × ℤ) :
    v ∈ rankEquations k ↔ (1 ≤ v.1 ∧ v.1 ≤ k) ∧ (1 ≤ v.2.1 ∧ v.2.1 ≤ k) ∧
      (-(k : ℤ) ≤ v.2.2 ∧ v.2.2 ≤ (k : ℤ)) := by
  unfold rankEquations
  constructor
  · intro h
    obtain ⟨h₁, h⟩ := Finset.mem_product.mp h
    obtain ⟨h₂, h₃⟩ := Finset.mem_product.mp h
    exact ⟨Finset.mem_Icc.mp h₁, Finset.mem_Icc.mp h₂, Finset.mem_Icc.mp h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h₁,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h₂, Finset.mem_Icc.mpr h₃⟩⟩

private theorem rankEquations_mono : Monotone rankEquations := by
  intro j k hjk v hv
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hl, hu⟩ := (rankEquations_mem_iff j v).mp hv
  exact (rankEquations_mem_iff k v).mpr ⟨⟨ha, ha'.trans hjk⟩, ⟨hb, hb'.trans hjk⟩, by omega, by omega⟩

private theorem rankEquations_pos {k : ℕ} {v : ℕ × ℕ × ℤ} (hv : v ∈ rankEquations k) :
    0 < v.1 ∧ 0 < v.2.1 :=
  ⟨((rankEquations_mem_iff k v).mp hv).1.1, ((rankEquations_mem_iff k v).mp hv).2.1.1⟩

private theorem mem_rankEquations {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℤ) :
    (a, b, c) ∈ rankEquations (a + b + c.natAbs) := by
  apply (rankEquations_mem_iff _ _).mpr
  change (1 ≤ a ∧ a ≤ a+b+c.natAbs) ∧ (1 ≤ b ∧ b ≤ a+b+c.natAbs) ∧
    (-((a+b+c.natAbs : ℕ) : ℤ) ≤ c ∧ c ≤ ((a+b+c.natAbs : ℕ) : ℤ))
  have H : |c| ≤ ((a+b+c.natAbs : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show c.natAbs ≤ a+b+c.natAbs by omega)
  exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, abs_le.mp H⟩

/-- A failed comparability condition gives a matching with positive
upper density of starts and finite intersection with each affine equation. -/
theorem exists_rank_matching_of_not_comparable {e : ℕ → ℕ} (h : ¬ ComparableRanks e) :
    ∃ q : ℕ, 2 ≤ q ∧ ∃ S : ℕ → Prop,
      (∀ t, S t → 0 < t) ∧ (∀ t, S t → ¬ S (q * t)) ∧
      0 < limsup (frequency S) atTop ∧
      (∀ a b : ℕ, 0 < a → 0 < b → ∀ c : ℤ, ∃ M : ℕ, ∀ t ≥ M,
        S t → (a : ℤ) * e (q * t) - b * (e t : ℤ) ≠ c) := by
  classical
  unfold ComparableRanks at h
  obtain ⟨q, hq'⟩ := not_forall.mp h
  obtain ⟨hq, hqfail⟩ := Classical.not_imp.mp hq'
  obtain ⟨ε, hε'⟩ := not_forall.mp hqfail
  obtain ⟨hε, hfail⟩ := Classical.not_imp.mp hε'
  let B (k t : ℕ) : Prop := ∀ v ∈ rankEquations k,
    (v.1 : ℤ) * e (q * t) - v.2.1 * (e t : ℤ) ≠ v.2.2
  have H (k : ℕ) : ∃ᶠ N : ℕ in atTop, ε / 2 < frequency (B k) N := by
    have hlim : ε ≤ limsup (frequency (B k)) atTop :=
      le_of_not_gt (fun hlt => hfail ⟨rankEquations k, fun _ hv => rankEquations_pos hv, hlt⟩)
    have hlo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (frequency (B k)) :=
      Filter.isBoundedUnder_of ⟨0, fun N => (frequency_mem_unitInterval (B k) N).1⟩
    have hh : ε / 2 < ε := by linarith
    exact frequently_lt_of_lt_limsup hlo.isCobounded_flip (hh.trans_le hlim)
  obtain ⟨P, hp, hpFreq, hpAvoid⟩ := diagonal_frequency B ε hε H
    (fun j k hjk t ht v hv => ht v (rankEquations_mono hjk hv))
  obtain ⟨S, hSP, hmatch, hsfreq⟩ := exists_matching_color hq P hp (ε / 4) hpFreq
  have hup : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (frequency S) :=
    Filter.isBoundedUnder_of ⟨1, fun N => (frequency_mem_unitInterval S N).2⟩
  have hpos : 0 < (ε / 4) / 2 := by positivity
  refine ⟨q, hq, S, fun t ht => hp t (hSP t ht), hmatch,
    hpos.trans_le (le_limsup_of_frequently_le hsfreq hup), ?_⟩
  intro a b ha hb c
  obtain ⟨M, hM⟩ := hpAvoid (a + b + c.natAbs)
  exact ⟨M, fun t ht hs => hM t ht (hSP t hs) (a, b, c) (mem_rankEquations ha hb c)⟩

/-- Eventually every fixed affine query family avoids the two endpoints
of any edge of the matching. -/
theorem eventually_no_rank_edge_in_affine_queries {e : ℕ → ℕ} (he : StrictMono e)
    (q : ℕ) (S : ℕ → Prop)
    (havoid : ∀ a b : ℕ, 0 < a → 0 < b → ∀ c : ℤ, ∃ M : ℕ, ∀ t ≥ M,
      S t → (a : ℤ) * e (q * t) - b * (e t : ℤ) ≠ c)
    {I : Type*} [Finite I] (f : I → AffineForm) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : I, ∀ t, S t →
      ¬ ((f i).cell n = e t ∧ (f j).cell n = e (q * t)) := by
  have hn0 := eventually_nonnegative_slope_bases
    (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)
  have hpair : ∀ i j : I, ∀ᶠ n : ℕ in atTop, ∀ t, S t →
      ¬ ((f i).cell n = e t ∧ (f j).cell n = e (q * t)) := by
    intro i j
    obtain ⟨M, hM⟩ := havoid (f i).slope (f j).slope (f i).positive (f j).positive
      ((f i).slope * (f j).offset - (f j).slope * (f i).offset)
    have hlarge : ∀ᶠ n : ℕ in atTop, e M ≤ (f i).cell n := by
      filter_upwards [eventually_nonnegative_slope_bases
        (fun _ : Unit => (f i).slope) (fun _ => (f i).offset - (e M : ℤ))
        (fun _ => (f i).positive)] with n hn
      have hh := hn ()
      change 0 ≤ ((f i).slope : ℤ) * n + ((f i).offset - (e M : ℤ)) at hh
      unfold AffineForm.cell
      omega
    filter_upwards [hn0, hlarge] with n hn hbig t ht hedge
    obtain ⟨hi, hj⟩ := hedge
    rw [hi] at hbig
    have hMt : M ≤ t := he.le_iff_le.mp hbig
    apply hM t hMt ht
    have hi' := congrArg (fun n : ℕ => (n : ℤ)) hi
    have hj' := congrArg (fun n : ℕ => (n : ℤ)) hj
    simp only [AffineForm.cell, Int.toNat_of_nonneg (hn i)] at hi'
    simp only [AffineForm.cell, Int.toNat_of_nonneg (hn j)] at hj'
    rw [← hi', ← hj']
    ring
  simpa only [eventually_all] using hpair

end

end Agafonov.Algthermo.Order
