module
public import Agafonov.Algthermo.AffineSelection
public import Agafonov.Algthermo.PairProfileObservations
public import Agafonov.Algthermo.SelectionRanks
public import Agafonov.Algthermo.Affine.BiasedAffineSource
public import Agafonov.Algthermo.Affine.RankMatching
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# The affine rank-cover obstruction

KN Theorem 3.2 uses failure of finite affine covers to find a positive
upper-density matching of ranks that eventually escapes each rational line.
Both endpoints of an edge share one tape label, and every fixed family of
distinct affine probes eventually sees distinct labels. The rank equality
test of the selected binary tape detects the copied letters.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter MeasureTheory Topology
open scoped BigOperators

/-- The finite set of positive-coefficient lines with codes below the cutoff. -/
private def rankLineFamily (j : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  ((Finset.range j).image
    (fun i => (Encodable.decode (α := ℕ × ℕ × ℤ) i).getD (1, 1, 0))).filter
    (fun v => 0 < v.1 ∧ 0 < v.2.1)

private theorem mem_rankLineFamily {v : ℕ × ℕ × ℤ} (hv₁ : 0 < v.1)
    (hv₂ : 0 < v.2.1) {j : ℕ} (hj : Encodable.encode v < j) :
    v ∈ rankLineFamily j := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨Encodable.encode v, Finset.mem_range.mpr hj, ?_⟩, hv₁, hv₂⟩
  exact congrArg (fun o : Option (ℕ × ℕ × ℤ) => o.getD (1, 1, 0)) (Encodable.encodek v)

private theorem exists_rank_set_avoiding_lines {e : ℕ → ℕ} (h : ¬ ComparableRanks e) :
    ∃ q : ℕ, 2 ≤ q ∧ ∃ P : Set ℕ, 0 ∉ P ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ frequency (· ∈ P) n) ∧
      ∀ v : ℕ × ℕ × ℤ, 0 < v.1 → 0 < v.2.1 →
        ∀ᶠ m in atTop, m ∈ P → ¬ rankLine e q v m := by
  classical
  unfold ComparableRanks at h
  push Not at h
  obtain ⟨q, hq, ε, hε, h⟩ := h
  let avoids (j : ℕ) (m : ℕ) := ∀ v ∈ rankLineFamily j, ¬ rankLine e q v m
  have hlarge (j : ℕ) : ∃ᶠ n in atTop, ε / 2 < frequency (avoids j) n := by
    have hlim : ε ≤ limsup (frequency (avoids j)) atTop :=
      h (rankLineFamily j) (fun v hv => (Finset.mem_filter.mp hv).2)
    have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (frequency (avoids j)) :=
      isBoundedUnder_of ⟨0, fun n => (frequency_mem_unitInterval (avoids j) n).1⟩
    exact frequently_lt_of_lt_limsup hlower.isCobounded_flip
      ((by linarith : ε / 2 < ε).trans_le hlim)
  have hstep (j k : ℕ) :
      ∃ n : ℕ, k < n ∧ (k : ℝ) ≤ ε / 4 * n ∧ ε / 2 < frequency (avoids j) n := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((k : ℝ) / (ε / 4))
    obtain ⟨n, hn, hf⟩ := frequently_atTop.mp (hlarge j) (max (k + 1) K)
    have hKn : (K : ℝ) ≤ n := by
      exact_mod_cast (le_max_right (k + 1) K).trans hn
    have hk : (k : ℝ) < (n : ℝ) * (ε / 4) :=
      (div_lt_iff₀ (by linarith : 0 < ε / 4)).mp (hK.trans_le hKn)
    refine ⟨n, lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_left (k + 1) K).trans hn), ?_, hf⟩
    simpa only [mul_comm (n : ℝ) (ε / 4)] using hk.le
  choose next hnext using hstep
  let cut : ℕ → ℕ := fun j => Nat.rec 1 (fun i k => next i k) j
  let asReal : ℕ → ℝ := Nat.cast
  have hsucc (j : ℕ) : cut (j + 1) = next j (cut j) := rfl
  have hcut (j : ℕ) :
      cut j < cut (j + 1) ∧ asReal (cut j) ≤ ε / 4 * asReal (cut (j + 1)) ∧
        ε / 2 < frequency (avoids j) (cut (j + 1)) := by
    obtain ⟨hst, hsc, hfreq⟩ := hnext j (cut j)
    have heq : asReal (next j (cut j)) = asReal (cut (j + 1)) :=
      congrArg asReal (hsucc j).symm
    refine ⟨hst.trans_eq (hsucc j).symm, ?_, ?_⟩
    · calc
        asReal (cut j) ≤ ε / 4 * asReal (next j (cut j)) := hsc
        _ = ε / 4 * asReal (cut (j + 1)) := congrArg (fun x : ℝ => ε / 4 * x) heq
    · exact hfreq.trans_eq (congrArg (frequency (avoids j)) (hsucc j).symm)
  have hmono : StrictMono cut := strictMono_nat_of_lt_succ fun j => (hcut j).1
  have hidx (j : ℕ) : j ≤ cut j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hcut j).1)
  let P : Set ℕ := {m | ∃ j, cut j ≤ m ∧ m < cut (j + 1) ∧ avoids j m}
  refine ⟨q, hq, P, ?_, ⟨ε / 4, by linarith, ?_⟩, ?_⟩
  · rintro ⟨j, hj, _, _⟩
    have h1 : 1 ≤ cut j := hmono.monotone (Nat.zero_le j)
    omega
  · apply frequently_atTop.mpr
    intro j
    let n := cut (j + 1)
    refine ⟨n, (hidx j).trans (hcut j).1.le, ?_⟩
    let sDec : DecidablePred (avoids j) := Classical.decPred _
    let s : Finset ℕ := @Finset.filter ℕ (avoids j) sDec (Finset.range n)
    let below (m : ℕ) : Prop := m < cut j
    let lowDec : DecidablePred below := Classical.decPred below
    let highDec : DecidablePred (fun m => ¬ below m) := Classical.decPred _
    let lo : Finset ℕ := @Finset.filter ℕ below lowDec s
    let hi : Finset ℕ := @Finset.filter ℕ (fun m => ¬ below m) highDec s
    have hpart : lo.card + hi.card = s.card :=
      @Finset.card_filter_add_card_filter_not ℕ s below lowDec highDec
    have hlo : lo.card ≤ cut j := by
      calc
        lo.card ≤ (Finset.range (cut j)).card :=
          Finset.card_le_card fun m hm =>
            Finset.mem_range.mpr ((@Finset.mem_filter ℕ below lowDec s m).mp hm).2
        _ = cut j := Finset.card_range _
    let pDec : DecidablePred (fun m : ℕ => m ∈ P) := Classical.decPred _
    let kept : Finset ℕ := @Finset.filter ℕ (fun m => m ∈ P) pDec (Finset.range n)
    have hhi : hi.card ≤ kept.card := by
      apply Finset.card_le_card
      intro m hm
      obtain ⟨hms, hml⟩ := (@Finset.mem_filter ℕ (fun k => ¬ below k) highDec s m).mp hm
      obtain ⟨hmn, hma⟩ := (@Finset.mem_filter ℕ (avoids j) sDec (Finset.range n) m).mp hms
      exact (@Finset.mem_filter ℕ (fun k => k ∈ P) pDec (Finset.range n) m).mpr
        ⟨hmn, j, le_of_not_gt hml, Finset.mem_range.mp hmn, hma⟩
    have hn : (0 : ℝ) < n := by
      exact_mod_cast ((Nat.zero_le (cut j)).trans_lt (hcut j).1)
    have hs : frequency (avoids j) n = (s.card : ℝ) / n := by
      unfold frequency
      apply congrArg (fun T : Finset ℕ => (T.card : ℝ) / n)
      ext m
      simp only [s, Finset.mem_filter]
    have hf : ε / 2 < frequency (avoids j) n := (hcut j).2.2
    rw [hs] at hf
    have hcount : ε / 2 * (n : ℝ) < s.card := (lt_div_iff₀ hn).mp hf
    have hpart' : (lo.card : ℝ) + (hi.card : ℝ) = s.card := by exact_mod_cast hpart
    have hlo' : (lo.card : ℝ) ≤ asReal (cut j) := Nat.cast_le.mpr hlo
    have hhi' : (hi.card : ℝ) ≤ (kept.card : ℝ) := Nat.cast_le.mpr hhi
    have hsmall : asReal (cut j) ≤ ε / 4 * (n : ℝ) := (hcut j).2.1
    have hkept : frequency (· ∈ P) n = (kept.card : ℝ) / n := by
      unfold frequency
      apply congrArg (fun T : Finset ℕ => (T.card : ℝ) / n)
      ext m
      simp only [kept, Finset.mem_filter]
    rw [hkept]
    apply (le_div_iff₀ hn).mpr
    nlinarith only [hpart', hlo', hhi', hsmall, hcount]
  · intro v hv₁ hv₂
    let i := Encodable.encode v + 1
    refine eventually_atTop.mpr ⟨cut i, ?_⟩
    rintro m hm ⟨j, _, hj, ha⟩
    have hij : i ≤ j := by
      by_contra! ht
      exact (not_lt_of_ge hm) (hj.trans_le (hmono.monotone (Nat.succ_le_of_lt ht)))
    exact ha v (mem_rankLineFamily hv₁ hv₂ ((Nat.lt_succ_self _).trans_le hij))

/-- Multiplying by the base raises its valuation by one, including for a composite base. -/
private theorem rank_valuation_mul {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) :
    padicValNat q (q * m) = padicValNat q m + 1 := by
  simp only [Nat.padicValNat_def]
  have hq₁ : q ≠ 1 := by omega
  have hq₀ : 0 < q := by omega
  have ha : q ^ multiplicity q m ∣ m :=
    (Nat.pow_dvd_iff_le_multiplicity hq₁ hm.ne').mpr le_rfl
  have hb : q ^ (multiplicity q m + 1) ∣ q * m := by
    rw [pow_succ', Nat.mul_dvd_mul_iff_left hq₀]
    exact ha
  have hle := (Nat.pow_dvd_iff_le_multiplicity hq₁ (Nat.mul_pos hq₀ hm).ne').mp hb
  apply le_antisymm _ hle
  by_contra! ht
  have hc : q ^ ((multiplicity q m + 1) + 1) ∣ q * m :=
    (Nat.pow_dvd_iff_le_multiplicity hq₁ (Nat.mul_pos hq₀ hm).ne').mpr
      (Nat.succ_le_of_lt ht)
  rw [pow_succ', Nat.mul_dvd_mul_iff_left hq₀] at hc
  have hd := (Nat.pow_dvd_iff_le_multiplicity hq₁ hm.ne').mp hc
  omega

private theorem frequency_partition (P C : ℕ → Prop) (n : ℕ) :
    frequency (fun m => P m ∧ C m) n + frequency (fun m => P m ∧ ¬ C m) n =
      frequency P n := by
  classical
  let s := (Finset.range n).filter P
  have hP : frequency P n = (s.card : ℝ) / n := by
    unfold frequency
    apply congrArg (fun I : Finset ℕ => (I.card : ℝ) / n)
    ext m
    simp only [s, Finset.mem_filter]
  have hsub (D : ℕ → Prop) [DecidablePred D] :
      frequency (fun m => P m ∧ D m) n = ((s.filter D).card : ℝ) / n := by
    unfold frequency
    apply congrArg (fun I : Finset ℕ => (I.card : ℝ) / n)
    ext m
    simp only [s, Finset.mem_filter, and_assoc]
  rw [hsub C, hsub (fun m => ¬ C m), hP, ← add_div, ← Nat.cast_add,
    Finset.card_filter_add_card_filter_not]

/-- A positive-upper-density set that avoids each fixed line eventually and
whose dilation edges `{m, q * m}` are disjoint. The frequency lower bound
holds cofinally in the rank cutoff. -/
theorem exists_rank_matching_of_not_comparable {e : ℕ → ℕ} (h : ¬ ComparableRanks e) :
    ∃ q : ℕ, 2 ≤ q ∧ ∃ B : Set ℕ, 0 ∉ B ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ frequency (· ∈ B) n) ∧
      (∀ m ∈ B, q * m ∉ B) ∧
      ∀ v : ℕ × ℕ × ℤ, 0 < v.1 → 0 < v.2.1 →
        ∀ᶠ m in atTop, m ∈ B → ¬ rankLine e q v m := by
  obtain ⟨q, hq, P, hP₀, ⟨δ, hδ, hfreq⟩, hP⟩ := exists_rank_set_avoiding_lines h
  let C (m : ℕ) := padicValNat q m % 2 = 0
  have hflip (m : ℕ) (hm : m ∈ P) : C (q * m) ↔ ¬ C m := by
    have hm' : 0 < m := Nat.pos_of_ne_zero fun he => hP₀ (he ▸ hm)
    dsimp only [C]
    rw [rank_valuation_mul hq hm']
    omega
  have hf := hfreq.mono fun n hn => show
      δ / 2 ≤ frequency (fun m => m ∈ P ∧ C m) n ∨
      δ / 2 ≤ frequency (fun m => m ∈ P ∧ ¬ C m) n from by
    have hp := frequency_partition (· ∈ P) C n
    by_contra! H
    linarith only [hp, hn, H.1, H.2]
  rcases frequently_or_distrib.mp hf with he | ho
  · refine ⟨q, hq, {m | m ∈ P ∧ C m}, fun h => hP₀ h.1,
      ⟨δ / 2, by linarith, he⟩, ?_, ?_⟩
    · intro m hm hn
      exact (hflip m hm.1).mp hn.2 hm.2
    · intro v hv hw
      exact (hP v hv hw).mono fun _ hm hb => hm hb.1
  · refine ⟨q, hq, {m | m ∈ P ∧ ¬ C m}, fun h => hP₀ h.1,
      ⟨δ / 2, by linarith, ho⟩, ?_, ?_⟩
    · intro m hm hn
      exact hn.2 ((hflip m hm.1).mpr hm.2)
    · intro v hv hw
      exact (hP v hv hw).mono fun _ hm hb => hm hb.1

/-- The label of a matched right endpoint is the corresponding left endpoint.
All other physical positions label themselves. -/
noncomputable def rankLabel (e : ℕ → ℕ) (q : ℕ) (B : Set ℕ) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ m ∈ B, e (q * m) = t then e h.choose else t

/-- The label of the right endpoint of a matching edge. -/
theorem rankLabel_right {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 0 < q) {B : Set ℕ} {m : ℕ} (hm : m ∈ B) :
    rankLabel e q B (e (q * m)) = e m := by
  classical
  let h : ∃ r ∈ B, e (q * r) = e (q * m) := ⟨m, hm, rfl⟩
  unfold rankLabel
  rw [dite_eq_left h]
  exact congrArg e (Nat.mul_left_cancel hq (he.injective h.choose_spec.2))

/-- The left endpoint labels itself because no selected base rank is
also the dilated endpoint of another edge. -/
theorem rankLabel_left {e : ℕ → ℕ} (he : StrictMono e) {q : ℕ} {B : Set ℕ}
    (hB : ∀ m ∈ B, q * m ∉ B) {m : ℕ} (hm : m ∈ B) :
    rankLabel e q B (e m) = e m := by
  classical
  unfold rankLabel
  rw [dite_eq_right]
  rintro ⟨k, hk, ht⟩
  exact hB k hk (by rwa [he.injective ht])

/-- Two distinct physical positions share a label precisely when they are
the two endpoints of a matching edge. -/
theorem rankLabel_eq_iff_edge {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 0 < q) {B : Set ℕ} (hB : ∀ m ∈ B, q * m ∉ B)
    {x y : ℕ} (hxy : x ≠ y) :
    rankLabel e q B x = rankLabel e q B y ↔
      ∃ m ∈ B, (x = e m ∧ y = e (q * m)) ∨ (y = e m ∧ x = e (q * m)) := by
  classical
  constructor
  · intro h
    by_cases hx : ∃ m ∈ B, e (q * m) = x
    · by_cases hy : ∃ m ∈ B, e (q * m) = y
      · unfold rankLabel at h
        rw [dite_eq_left hx, dite_eq_left hy] at h
        have hm := he.injective h
        have heq := congrArg (fun m => e (q * m)) hm
        exact (hxy (hx.choose_spec.2.symm.trans (heq.trans hy.choose_spec.2))).elim
      · unfold rankLabel at h
        rw [dite_eq_left hx, dite_eq_right hy] at h
        exact ⟨hx.choose, hx.choose_spec.1, Or.inr ⟨h.symm, hx.choose_spec.2.symm⟩⟩
    · by_cases hy : ∃ m ∈ B, e (q * m) = y
      · unfold rankLabel at h
        rw [dite_eq_right hx, dite_eq_left hy] at h
        exact ⟨hy.choose, hy.choose_spec.1, Or.inl ⟨h, hy.choose_spec.2.symm⟩⟩
      · unfold rankLabel at h
        rw [dite_eq_right hx, dite_eq_right hy] at h
        exact (hxy h).elim
  · rintro ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rankLabel_left he hB hm, rankLabel_right he hq hm]
    · rw [rankLabel_left he hB hm, rankLabel_right he hq hm]

/-- All positions with a given label lie in a set of at most two positions. -/
theorem rankLabel_fiber {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} {B : Set ℕ} (u : ℕ) :
    ∃ v : ℕ, ∀ t : ℕ, rankLabel e q B t = u → t = u ∨ t = v := by
  classical
  by_cases hu : ∃ m ∈ B, e m = u
  · refine ⟨e (q * hu.choose), fun t ht => ?_⟩
    unfold rankLabel at ht
    split at ht
    · rename_i h
      have hm := he.injective (ht.trans hu.choose_spec.2.symm)
      exact Or.inr (h.choose_spec.2.symm.trans (congrArg (fun m => e (q * m)) hm))
    · exact Or.inl ht
  · refine ⟨u, fun t ht => ?_⟩
    unfold rankLabel at ht
    split at ht
    · rename_i h
      exact (hu ⟨h.choose, h.choose_spec.1, ht⟩).elim
    · exact Or.inl ht

/-- Pulling a label back along an injective query preserves the bound of
two on each fiber. -/
theorem card_rankLabel_comp_fiber_le {e : ℕ → ℕ} (he : StrictMono e)
    (q : ℕ) (B : Set ℕ) {f : ℕ → ℕ} (I : Finset ℕ)
    (hf : Set.InjOn f (I : Set ℕ)) (u : ℕ) :
    (I.filter (fun n => rankLabel e q B (f n) = u)).card ≤ 2 := by
  classical
  obtain ⟨v, hv⟩ := rankLabel_fiber (q := q) (B := B) he u
  calc
    _ ≤ ({u, v} : Finset ℕ).card := by
      apply Finset.card_le_card_of_injOn f
      · intro n hn
        change f n ∈ ({u, v} : Finset ℕ)
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          hv (f n) (Finset.mem_filter.mp hn).2
      · intro m hm n hn heq
        exact hf (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hn).1 heq
    _ ≤ 2 := Finset.card_le_two

private theorem lt_mul_rank {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) :
    m < q * m := by
  have h := Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) hm
  simpa only [one_mul] using h

/-- The rank-pair test sees a common label at exactly the matched base
ranks, together with rank zero where the two addresses coincide. -/
theorem rankLabel_output_eq_iff {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 2 ≤ q) {B : Set ℕ} (h₀ : 0 ∉ B)
    (hB : ∀ m ∈ B, q * m ∉ B) (m : ℕ) :
    rankLabel e q B (e m) = rankLabel e q B (e (q * m)) ↔ m = 0 ∨ m ∈ B := by
  have hq' : 0 < q := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [rankLabel_eq_iff_edge he hq' hB (he (lt_mul_rank hq hm)).ne]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact Or.inr (by rwa [he.injective h.1])
    · have hj' : 0 < j := Nat.pos_of_ne_zero fun h => h₀ (h ▸ hj)
      have h₁ := he.injective h.1
      have h₂ := he.injective h.2
      have hm' := lt_mul_rank hq hm
      have hj'' := lt_mul_rank hq hj'
      omega
  · rintro (h | h)
    · omega
    · exact ⟨m, h, Or.inl ⟨rfl, rfl⟩⟩

/-- Every fixed lower bound on physical addresses holds eventually along
a positive-slope affine test. -/
theorem eventually_le_affineCell (a : AffineForm) (K : ℕ) :
    ∀ᶠ n in atTop, K ≤ a.cell n := by
  filter_upwards [eventually_cell_cast a, eventually_ge_atTop (K + a.offset.natAbs)]
    with n ha hn
  have hs : (1 : ℤ) ≤ a.slope := by exact_mod_cast a.positive
  have hmul : (n : ℤ) ≤ (a.slope : ℤ) * (n : ℤ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg n)
  have hn' : (K : ℤ) + (a.offset.natAbs : ℤ) ≤ n := by exact_mod_cast hn
  have ho : -(a.offset.natAbs : ℤ) ≤ a.offset := by omega
  have h : (K : ℤ) ≤ (a.cell n : ℤ) := by
    rw [ha, integerAddress]
    omega
  exact_mod_cast h

/-- Each affine form meets any one label a uniformly bounded number of times,
including the initial parameters where its address may be clipped. -/
theorem exists_card_rankLabel_affineCell_fiber_le {e : ℕ → ℕ} (he : StrictMono e)
    (q : ℕ) (B : Set ℕ) (a : AffineForm) :
    ∃ C : ℕ, ∀ (I : Finset ℕ) (u : ℕ),
      (I.filter (fun n => rankLabel e q B (a.cell n) = u)).card ≤ C := by
  classical
  obtain ⟨K, hK⟩ := exists_strictMonoOn_affineCell a
  refine ⟨K + 2, fun I u => ?_⟩
  obtain ⟨v, hv⟩ := rankLabel_fiber (q := q) (B := B) he u
  let s := I.filter (fun n => rankLabel e q B (a.cell n) = u)
  let lo := s.filter (· < K)
  let hi := s.filter (fun n => ¬ n < K)
  have hpart : lo.card + hi.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) (· < K)
  have hlo : lo.card ≤ K := by
    calc
      lo.card ≤ (Finset.range K).card :=
        Finset.card_le_card fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      _ = K := Finset.card_range K
  have hhi : hi.card ≤ ({u, v} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn a.cell
    · intro n hn
      have hn' := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      change a.cell n ∈ ({u, v} : Finset ℕ)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv (a.cell n) hn'
    · intro m hm n hn heq
      exact hK.injOn (le_of_not_gt (Finset.mem_filter.mp hm).2)
        (le_of_not_gt (Finset.mem_filter.mp hn).2) heq
  have hpair : ({u, v} : Finset ℕ).card ≤ 2 :=
    Finset.card_le_two
  change s.card ≤ K + 2
  omega

private theorem rankLine_of_affineCells {e : ℕ → ℕ} {q m n : ℕ} {a b : AffineForm}
    (ha : (a.cell n : ℤ) = integerAddress a n)
    (hb : (b.cell n : ℤ) = integerAddress b n)
    (h₁ : a.cell n = e m) (h₂ : b.cell n = e (q * m)) :
    rankLine e q (a.slope, b.slope,
      (a.slope : ℤ) * b.offset - (b.slope : ℤ) * a.offset) m := by
  change (a.slope : ℤ) * (e (q * m) : ℤ) - (b.slope : ℤ) * (e m : ℤ) =
    (a.slope : ℤ) * b.offset - (b.slope : ℤ) * a.offset
  rw [← h₁, ← h₂, ha, hb, integerAddress, integerAddress]
  ring

/-- A fixed pair of distinct affine forms eventually sees distinct labels. -/
theorem eventually_rankLabel_ne {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 0 < q) {B : Set ℕ} (hB : ∀ m ∈ B, q * m ∉ B)
    (havoid : ∀ v : ℕ × ℕ × ℤ, 0 < v.1 → 0 < v.2.1 →
      ∀ᶠ m in atTop, m ∈ B → ¬ rankLine e q v m)
    {a b : AffineForm} (hab : a ≠ b) :
    ∀ᶠ n in atTop, rankLabel e q B (a.cell n) ≠ rankLabel e q B (b.cell n) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (havoid
    (a.slope, b.slope, (a.slope : ℤ) * b.offset - (b.slope : ℤ) * a.offset)
    a.positive b.positive)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (havoid
    (b.slope, a.slope, (b.slope : ℤ) * a.offset - (a.slope : ℤ) * b.offset)
    b.positive a.positive)
  filter_upwards [eventually_affineCell_ne hab, eventually_cell_cast a,
    eventually_cell_cast b, eventually_le_affineCell a (e K),
    eventually_le_affineCell b (e L)] with n hne ha hb hKa hLb
  intro h
  obtain ⟨m, hm, h₁ | h₂⟩ := (rankLabel_eq_iff_edge he hq hB hne).mp h
  · exact hK m (he.le_iff_le.mp (by rwa [← h₁.1])) hm
      (rankLine_of_affineCells ha hb h₁.1 h₁.2)
  · exact hL m (he.le_iff_le.mp (by rwa [← h₂.1])) hm
      (rankLine_of_affineCells hb ha h₂.1 h₂.2)

/-- Every finite family of distinct affine forms eventually queries
pairwise different labels at its common parameter. -/
theorem eventually_rankLabel_injective {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 0 < q) {B : Set ℕ} (hB : ∀ m ∈ B, q * m ∉ B)
    (havoid : ∀ v : ℕ × ℕ × ℤ, 0 < v.1 → 0 < v.2.1 →
      ∀ᶠ m in atTop, m ∈ B → ¬ rankLine e q v m)
    {ι : Type*} [Finite ι] {a : ι → AffineForm} (ha : Function.Injective a) :
    ∀ᶠ n in atTop, Function.Injective (fun i => rankLabel e q B ((a i).cell n)) := by
  have h : ∀ᶠ n in atTop, ∀ i j,
      i ≠ j → rankLabel e q B ((a i).cell n) ≠ rankLabel e q B ((a j).cell n) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact (eventually_rankLabel_ne he hq hB havoid (fun h => hij (ha h))).mono
        fun _ hn _ => hn
  exact h.mono fun _ hn i j hij => by
    by_contra hne
    exact hn i j hne hij

private theorem tendsto_equal_rank_letter_frequency {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    {y : ℕ → Fin 2} (hy : JointNormal k y) (a : Fin 2) :
    Tendsto (frequency fun n => y n = a ∧ y (q * n) = a) atTop (𝓝 (1 / 4 : ℝ)) := by
  let s (i : Fin 2) : ℕ := if i = 0 then 1 else q
  let w (_ : Fin 2) : List (Fin 2) := [a]
  let E (n : ℕ) : Prop := ∀ i : Fin 2,
    ∃ m : ℕ, (m : ℤ) = (s i : ℤ) * (n : ℤ) + 0 ∧
      Agafonov.prefixList (fun j => y (m + j)) (w i).length = w i
  have hs₀ : s 0 = 1 := by simp [s]
  have hs₁ : s 1 = q := by simp [s]
  have hqpos : 0 < q := by omega
  have hpos (i : Fin 2) : 0 < s i := by
    by_cases hi : i = 0
    · simpa only [hi, hs₀] using Nat.zero_lt_one
    · simpa only [s, ite_eq_right hi] using hqpos
  have hmono : StrictMono s := by
    intro i j hij
    have hi₂ := i.isLt
    have hj₂ := j.isLt
    change i.val < j.val at hij
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    rw [hi, hj, hs₀, hs₁]
    omega
  have hsamp (n : ℕ) (i : Fin 2) :
      (∃ m : ℕ, (m : ℤ) = (s i : ℤ) * (n : ℤ) + 0 ∧
        Agafonov.prefixList (fun j => y (m + j)) (w i).length = w i) ↔
      y (s i * n) = a := by
    constructor
    · rintro ⟨m, hm, hw⟩
      have hm' : (m : ℤ) = ((s i * n : ℕ) : ℤ) := by
        simpa only [add_zero, Nat.cast_mul] using hm
      have he : m = s i * n := by exact_mod_cast hm'
      simpa [w, Agafonov.prefixList, he] using hw
    · intro hm
      exact ⟨s i * n, by simp, by simpa [w, Agafonov.prefixList] using hm⟩
  have hobs : Tendsto (frequency E) atTop (𝓝 (((2 : ℝ) ^ (∑ i, (w i).length))⁻¹)) :=
    hy 2 (by decide) hk s hpos hmono (fun _ => 0) w (fun _ => by simp [w])
  have hpred : E = (fun n => y n = a ∧ y (q * n) = a) := by
    funext n
    apply propext
    simp only [E, hsamp, Fin.forall_fin_two, hs₀, hs₁, one_mul]
  have hmass : (((2 : ℝ) ^ (∑ i, (w i).length))⁻¹) = 1 / 4 := by
    norm_num [w, Fin.sum_univ_two]
  rw [hpred, hmass] at hobs
  exact hobs

/-- On a jointly normal binary tape, equality at two different rank
dilations has limiting frequency one half. -/
theorem tendsto_rankEquality_frequency_of_jointNormal {k q : ℕ}
    (hk : 2 ≤ k) (hq : 2 ≤ q) {y : ℕ → Fin 2} (hy : JointNormal k y) :
    Tendsto (frequency fun n => y n = y (q * n)) atTop (𝓝 (1 / 2 : ℝ)) := by
  classical
  have hzero := tendsto_equal_rank_letter_frequency hk hq hy 0
  have hone := tendsto_equal_rank_letter_frequency hk hq hy 1
  have hsum (N : ℕ) : frequency (fun n => y n = y (q * n)) N =
      frequency (fun n => y n = 0 ∧ y (q * n) = 0) N +
        frequency (fun n => y n = 1 ∧ y (q * n) = 1) N := by
    simp only [event_frequency_eq_sum]
    rw [← add_div, ← Finset.sum_add_distrib]
    apply congrArg (fun r : ℝ => r / (N : ℝ))
    apply Finset.sum_congr rfl
    intro n _
    generalize y n = b
    generalize y (q * n) = c
    fin_cases b <;> fin_cases c <;> norm_num
  have hfun := funext hsum
  rw [hfun]
  convert hzero.add hone using 1
  norm_num

/-- A cofinal positive excess in the rank-equality frequency rules out
every order of joint normality at least two. -/
theorem not_jointNormal_of_rankEquality_frequency {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    {y : ℕ → Fin 2} {δ : ℝ} (hδ : 0 < δ)
    (hfreq : ∃ᶠ n in atTop, 1 / 2 + δ ≤ frequency (fun m => y m = y (q * m)) n) :
    ¬ JointNormal k y := by
  intro hy
  have hx := tendsto_rankEquality_frequency_of_jointNormal hk hq hy
  have he : ∀ᶠ n in atTop, frequency (fun m => y m = y (q * m)) n < 1 / 2 + δ :=
    hx.eventually (Iio_mem_nhds (by linarith only [hδ]))
  obtain ⟨_, hbig, hsmall⟩ := (hfreq.and_eventually he).exists
  exact (not_lt_of_ge hbig) hsmall

/-- A positive cofinal excess in the predicted equality frequency gives the
same obstruction whenever the normalized centered count tends to zero. -/
theorem not_jointNormal_of_rankEquality_centered {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    {y : ℕ → Fin 2} {μ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hfreq : ∃ᶠ n in atTop, 1 / 2 + δ ≤ μ n)
    (hcentered : Tendsto (fun n => frequency (fun m => y m = y (q * m)) n - μ n)
      atTop (𝓝 0)) :
    ¬ JointNormal k y := by
  have hδ' : 0 < δ / 2 := by linarith only [hδ]
  apply not_jointNormal_of_rankEquality_frequency hk hq hδ'
  have he : ∀ᶠ n in atTop, -(δ / 2) <
      frequency (fun m => y m = y (q * m)) n - μ n :=
    hcentered.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ'))
  exact (hfreq.and_eventually he).mono fun _ ⟨h₁, h₂⟩ => by linarith only [h₁, h₂]

/-- The product of uniform binary letter laws on the label tape. -/
noncomputable abbrev rankLabelMeasure : Measure (ℕ → Fin 2) :=
  Kamae1973.randomFillMeasure (LetterDistribution.uniform 2 (by decide))

private theorem integral_binary_labelEquality (u v : ℕ) :
    (∫ ω : ℕ → Fin 2, (if ω u = ω v then (1 : ℝ) else 0) ∂rankLabelMeasure) =
      if u = v then 1 else 1 / 2 := by
  classical
  by_cases huv : u = v
  · subst v
    simp
  let p (i : Fin 2) : ℕ := if i = 0 then u else v
  have hp₀ : p 0 = u := by simp [p]
  have hp₁ : p 1 = v := by simp [p]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p, Ne.symm huv]
  let addr : Fin 2 ↪ ℕ := ⟨p, hp⟩
  let hit (a : Fin 2) (ω : ℕ → Fin 2) : ℝ :=
    if ω u = a ∧ ω v = a then 1 else 0
  have hm (a : Fin 2) : (∫ ω, hit a ω ∂rankLabelMeasure) = 1 / 4 := by
    have h := integral_letterPattern
      (fun _ => LetterDistribution.uniform 2 (by decide)) addr (fun _ => a)
    have hmass : (∏ _i : Fin 2, (LetterDistribution.uniform 2 (by decide)).prob a) =
        1 / 4 := by
      rw [Fin.prod_univ_two]
      norm_num [LetterDistribution.uniform]
    rw [hmass] at h
    simpa [hit, addr, hp₀, hp₁, Fin.forall_fin_two] using h
  have hi (a : Fin 2) : Integrable (hit a) rankLabelMeasure := by
    have hU : MeasurableSet ((fun ω : ℕ → Fin 2 => ω u) ⁻¹' ({a} : Set (Fin 2))) :=
      (measurable_pi_apply u) (measurableSet_singleton a)
    have hV : MeasurableSet ((fun ω : ℕ → Fin 2 => ω v) ⁻¹' ({a} : Set (Fin 2))) :=
      (measurable_pi_apply v) (measurableSet_singleton a)
    have hset : MeasurableSet {ω : ℕ → Fin 2 | ω u = a ∧ ω v = a} := by
      convert hU.inter hV using 1
      ext ω
      simp
    have hmeas : Measurable (hit a) :=
      Measurable.ite hset measurable_const measurable_const
    apply Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      by_cases h : ω u = a ∧ ω v = a <;> simp [hit, h]
  have heq : (fun ω : ℕ → Fin 2 => if ω u = ω v then (1 : ℝ) else 0) =
      (fun ω => hit 0 ω + hit 1 ω) := by
    funext ω
    unfold hit
    generalize ω u = a
    generalize ω v = b
    fin_cases a <;> fin_cases b <;> norm_num
  rw [heq, integral_add (hi 0) (hi 1), hm 0, hm 1, ite_eq_right huv]
  norm_num

/-- Almost every assignment of independent uniform symbols to the labels
of a positive-density matching produces a tape whose selected output fails
joint normality at every order at least two. -/
theorem ae_not_jointNormal_rankLabel_output {e : ℕ → ℕ} (he : StrictMono e)
    {q : ℕ} (hq : 2 ≤ q) {B : Set ℕ} (hB : ∀ m ∈ B, q * m ∉ B)
    (hfreq : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ frequency (· ∈ B) n) :
    ∀ᵐ ω ∂rankLabelMeasure,
      ∀ k, 2 ≤ k → ¬ JointNormal k (fun m => ω (rankLabel e q B (e m))) := by
  classical
  have hqpos : 0 < q := by omega
  let f (a : Fin 2) (m : ℕ) : ℕ := if a = 0 then e m else e (q * m)
  let A (a : Fin 2) (m : ℕ) : ℕ := rankLabel e q B (f a m)
  let F (_ : ℕ) (x : Fin 2 → Fin 2) : ℝ := if x 0 = x 1 then 1 else 0
  have hf (a : Fin 2) : Function.Injective (f a) := by
    intro m n h
    by_cases ha : a = 0
    · exact he.injective (by simpa only [f, ite_eq_left ha] using h)
    · exact Nat.mul_left_cancel hqpos
        (he.injective (by simpa only [f, ite_eq_right ha] using h))
  have hfiber (a : Fin 2) : ∃ C : ℕ, ∀ N u,
      ((Finset.range N).filter (fun m => A a m = u)).card ≤ C :=
    ⟨2, fun N u => card_rankLabel_comp_fiber_le he q B (Finset.range N) (hf a).injOn u⟩
  have hF (n : ℕ) (x : Fin 2 → Fin 2) : F n x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : x 0 = x 1 <;> simp [F, h]
  let u (m : ℕ) := rankLabel e q B (e m)
  let v (m : ℕ) := rankLabel e q B (e (q * m))
  have hA₀ (m : ℕ) : A 0 m = u m := by simp [A, f, u]
  have hA₁ (m : ℕ) : A 1 m = v m := by simp [A, f, v]
  let M (m : ℕ) : ℝ :=
    ∫ ω : ℕ → Fin 2, (if ω (u m) = ω (v m) then (1 : ℝ) else 0) ∂rankLabelMeasure
  let avg (N : ℕ) : ℝ := (∑ m ∈ Finset.range N, M m) / (N : ℝ)
  have hlower (m : ℕ) : 1 / 2 + (if m ∈ B then (1 : ℝ) else 0) / 2 ≤ M m := by
    unfold M
    rw [integral_binary_labelEquality]
    by_cases hm : m ∈ B
    · have huv : u m = v m := by
        dsimp only [u, v]
        rw [rankLabel_left he hB hm, rankLabel_right he hqpos hm]
      norm_num [hm, huv]
    · by_cases huv : u m = v m <;> norm_num [hm, huv]
  have havg : ∀ᶠ N in atTop, 1 / 2 + frequency (· ∈ B) N / 2 ≤ avg N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
    have hav :
        (∑ m ∈ Finset.range N, (1 / 2 + (if m ∈ B then (1 : ℝ) else 0) / 2)) /
          (N : ℝ) = 1 / 2 + frequency (· ∈ B) N / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
        ← Finset.sum_div, event_frequency_eq_sum]
      field_simp [hpos.ne']
    rw [← hav]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hlower m) hpos.le
  obtain ⟨δ, hδ, hδfreq⟩ := hfreq
  have havgfreq : ∃ᶠ N in atTop, 1 / 2 + δ / 2 ≤ avg N :=
    (hδfreq.and_eventually havg).mono fun _ ⟨hd, ha⟩ => by linarith only [hd, ha]
  let ν (_n : ℕ) := Kamae1973.letterMeasure (LetterDistribution.uniform 2 (by decide))
  let (n : ℕ) : IsProbabilityMeasure (ν n) := Kamae1973.letterMeasure_isProbabilityMeasure _
  have hsample := ae_centered_query_average_tendsto ν A hfiber F hF
  filter_upwards [hsample] with ω hω
  intro k hk
  apply not_jointNormal_of_rankEquality_centered hk hq (by linarith : 0 < δ / 2) havgfreq
  have hcenter :
      (fun N : ℕ => frequency (fun m => ω (u m) = ω (v m)) N - avg N) =
      (fun N : ℕ => (∑ m ∈ Finset.range N,
        ((if ω (u m) = ω (v m) then (1 : ℝ) else 0) - M m)) / (N : ℝ)) := by
    funext N
    have hs :
        (∑ m ∈ Finset.range N, @ite ℝ (ω (u m) = ω (v m))
          (Classical.propDecidable _) 1 0) =
          ∑ m ∈ Finset.range N, if ω (u m) = ω (v m) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : ω (u m) = ω (v m) <;> simp [h]
    rw [event_frequency_eq_sum, Finset.sum_sub_distrib, sub_div, hs]
  change Tendsto (fun N => frequency (fun m => ω (u m) = ω (v m)) N - avg N) atTop _
  rw [hcenter]
  simpa only [F, hA₀, hA₁, M] using hω

/-- Failure of the finite affine covers admits a binary jointly normal input
whose selected output fails joint normality at every order at least two.
This is the matching construction of KN Theorem 3.2. -/
theorem exists_jointAll_not_jointNormal_of_not_comparable {e : ℕ → ℕ}
    (he : StrictMono e) (h : ¬ ComparableRanks e) :
    ∃ x : ℕ → Fin 2, JointAll x ∧ ∀ k, 2 ≤ k → ¬ JointNormal k (x ∘ e) := by
  obtain ⟨q, hq, B, _, hfreq, hB, havoid⟩ := exists_rank_matching_of_not_comparable h
  have hqpos : 0 < q := by omega
  let P (_ : ℕ) : LetterDistribution 2 := LetterDistribution.uniform 2 (by decide)
  let label := rankLabel e q B
  have hfiber (f : AffineForm) : ∃ C : ℕ, ∀ N u,
      ((Finset.range N).filter (fun t => label (f.cell t) = u)).card ≤ C := by
    obtain ⟨C, hC⟩ := exists_card_rankLabel_affineCell_fiber_le he q B f
    exact ⟨C, fun N u => hC (Finset.range N) u⟩
  have hmean {I : Type} [Fintype I] (f : I → AffineForm) (_ : Function.Injective f)
      (w : I → Fin 2) :
      Tendsto (scalarCesaro fun t => ∏ i, (P (label ((f i).cell t))).prob (w i))
        atTop (𝓝 (((2 : ℝ) ^ Fintype.card I)⁻¹)) := by
    have hconst : (fun t => ∏ i, (P (label ((f i).cell t))).prob (w i)) =
        fun _ => ((2 : ℝ) ^ Fintype.card I)⁻¹ := by
      funext t
      change (∏ _i : I, (2 : ℝ)⁻¹) = _
      simp only [Finset.prod_const, Finset.card_univ, inv_pow]
    rw [hconst]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
    simp only [scalarCesaro, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hpos.ne']
  have hin : ∀ᵐ ω ∂rankLabelMeasure, JointAll (ω ∘ label) :=
    ae_jointAll_of_affine_letter_marginals P label hfiber
      (fun hne => eventually_rankLabel_ne he hqpos hB havoid hne) (@hmean)
  have hout := ae_not_jointNormal_rankLabel_output he hq hB hfreq
  obtain ⟨ω, h₁, h₂⟩ := (hin.and hout).exists
  exact ⟨ω ∘ label, h₁, h₂⟩

end Agafonov.Algthermo.Affine
