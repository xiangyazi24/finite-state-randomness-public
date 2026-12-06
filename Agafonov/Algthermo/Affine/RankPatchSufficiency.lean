module
public import Agafonov.Algthermo.Affine.ClockOrthogonality
public import Agafonov.Algthermo.Affine.RankMatching
public import Agafonov.Algthermo.Affine.RankPatchValidity
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-!
# Joint normality from affine rank covers and clock orthogonality

In KR §3.2 a line for a dilated rank is enlarged by finitely many offsets.
The packing bound for long selected windows controls both signs of a fixed
rank shift. A zero test of the corresponding counting clock checks each
candidate address on an anchor residue. Choosing the first valid patch
leaves one centered source discrepancy per covered rank.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The physical displacement from the unshifted dilation of a query. -/
def rankCellDifference (e : ℕ → ℕ) (a : AffineForm) (t : ℕ) : ℤ :=
  (e (a.cell t) : ℤ) - (e (a.slope * t) : ℤ)

/-- An exact affine equation for a physical query in terms of the anchor. -/
def rankCellLine (e : ℕ → ℕ) (a : AffineForm) (v : ℕ × ℕ × ℤ) (t : ℕ) : Prop :=
  (v.1 : ℤ) * (e (a.cell t) : ℤ) - (v.2.1 : ℤ) * (e t : ℤ) = v.2.2

private theorem rankPatch_frequency_eq_card_filter (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    frequency P N = (((Finset.range N).filter P).card : ℝ) / (N : ℝ) := by
  unfold frequency
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ))
  ext t
  simp only [Finset.mem_filter]

private theorem frequency_le_sum_of_cover {I : Type*} [Fintype I]
    (P : ℕ → Prop) (Q : I → ℕ → Prop) (h : ∀ t, P t → ∃ i, Q i t) (N : ℕ) :
    frequency P N ≤ ∑ i, frequency (Q i) N := by
  classical
  simp only [event_frequency_eq_sum, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : P t
  · obtain ⟨i, hi⟩ := h t ht
    rw [ite_eq_left ht]
    let hit (j : I) : ℝ := @ite ℝ (Q j t) (Classical.propDecidable _) 1 0
    change (1 : ℝ) ≤ ∑ j : I, hit j
    calc
      (1 : ℝ) = hit i := (ite_eq_left hi).symm
      _ ≤ ∑ j : I, hit j := by
        apply Finset.single_le_sum (f := hit) _ (Finset.mem_univ i)
        intro j _
        unfold hit
        split <;> norm_num
  · rw [ite_eq_right ht]
    exact Finset.sum_nonneg (fun j _ => by by_cases hj : Q j t <;> simp [hj])

private theorem lower_affineRank_bounds (a : AffineForm) :
    ∃ K : ℕ, ∀ t ≥ K,
      let l : AffineForm := ⟨a.slope, a.positive, min a.offset 0⟩
      l.cell t ≤ a.cell t ∧ l.cell t ≤ a.slope * t ∧
        a.cell t ≤ l.cell t + a.offset.natAbs ∧
        a.slope * t ≤ l.cell t + a.offset.natAbs := by
  let l : AffineForm := ⟨a.slope, a.positive, min a.offset 0⟩
  have H : ∀ᶠ t in atTop,
      l.cell t ≤ a.cell t ∧ l.cell t ≤ a.slope * t ∧
        a.cell t ≤ l.cell t + a.offset.natAbs ∧ a.slope * t ≤ l.cell t + a.offset.natAbs := by
    filter_upwards [eventually_cell_cast a, eventually_cell_cast l] with t ha hl
    change (a.cell t : ℤ) = (a.slope : ℤ) * (t : ℤ) + a.offset at ha
    change (l.cell t : ℤ) = (a.slope : ℤ) * (t : ℤ) + min a.offset 0 at hl
    have habs : -(a.offset.natAbs : ℤ) ≤ a.offset ∧ a.offset ≤ (a.offset.natAbs : ℤ) := by
      omega
    have hmul : ((a.slope * t : ℕ) : ℤ) = (a.slope : ℤ) * (t : ℤ) :=
      Nat.cast_mul _ _
    rcases le_total a.offset 0 with h | h
    · have hmin := min_eq_left h
      omega
    · have hmin := min_eq_right h
      omega
  exact eventually_atTop.mp H

private theorem rankCellDifference_bad_card_le {e : ℕ → ℕ} (he : StrictMono e)
    (a : AffineForm) :
    ∃ K : ℕ, ∀ (L N : ℕ), 0 < L →
      ((Finset.range N).filter (fun t => L ≤ (rankCellDifference e a t).natAbs)).card ≤
        K + a.offset.natAbs * (e (a.slope * N) / L + 1) := by
  classical
  let l : AffineForm := ⟨a.slope, a.positive, min a.offset 0⟩
  obtain ⟨K₁, hK₁⟩ := lower_affineRank_bounds a
  obtain ⟨K₂, hK₂⟩ := exists_strictMonoOn_affineCell l
  let K := max K₁ K₂
  refine ⟨K, fun L N hL => ?_⟩
  let S := (Finset.range N).filter (fun t => L ≤ (rankCellDifference e a t).natAbs)
  let S₀ := S.filter (· < K)
  let S₁ := S.filter (fun t => ¬ t < K)
  let T := (Finset.range (a.slope * N)).filter
    (fun m => ¬ e (m + a.offset.natAbs) < e m + L)
  have hsum : S₀.card + S₁.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (· < K)
  have h₀ : S₀.card ≤ K := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card (t := Finset.range K)
        (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2) :
        S₀.card ≤ (Finset.range K).card)
  have h₁ : S₁.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn l.cell
    · intro t ht
      obtain ⟨hS, hK⟩ := Finset.mem_filter.mp ht
      obtain ⟨hN, hbad⟩ := Finset.mem_filter.mp hS
      have htK := le_of_not_gt hK
      have hbounds : l.cell t ≤ a.cell t ∧ l.cell t ≤ a.slope * t ∧
          a.cell t ≤ l.cell t + a.offset.natAbs ∧
          a.slope * t ≤ l.cell t + a.offset.natAbs :=
        hK₁ t ((le_max_left K₁ K₂).trans htK)
      obtain ⟨hlo₁, hlo₂, hhi₁, hhi₂⟩ := hbounds
      have hlt : l.cell t < a.slope * N :=
        hlo₂.trans_lt (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hN) a.positive)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
      intro hshort
      have h₁ := he.monotone hlo₁
      have h₂ := he.monotone hlo₂
      have h₃ := he.monotone hhi₁
      have h₄ := he.monotone hhi₂
      unfold rankCellDifference at hbad
      omega
    · intro x hx y hy hxy
      exact hK₂.injOn ((le_max_right K₁ K₂).trans (le_of_not_gt (Finset.mem_filter.mp hx).2))
        ((le_max_right K₁ K₂).trans (le_of_not_gt (Finset.mem_filter.mp hy).2)) hxy
  have hT : T.card ≤ a.offset.natAbs * (e (a.slope * N) / L + 1) :=
    longSelectedRank_card_le he a.offset.natAbs L (a.slope * N) hL
  change S.card ≤ _
  omega

/-- Every fixed signed rank offset has a bounded physical displacement
outside arbitrarily small eventual exceptional rank frequency. -/
theorem exists_rankCellDifference_frequency_lt {e : ℕ → ℕ} (he : StrictMono e)
    (hg : Kamae1973.HasLinearGrowth e) (a : AffineForm) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧
      ∀ᶠ N in atTop, frequency (fun t => L ≤ (rankCellDifference e a t).natAbs) N < ε := by
  classical
  obtain ⟨K, hcount⟩ := rankCellDifference_bad_card_le he a
  obtain ⟨C, hC⟩ := hg
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hC
  let k := a.offset.natAbs
  let B : ℝ := (k : ℝ) * C * (a.slope : ℝ)
  let A : ℝ := (K : ℝ) + (k : ℝ)
  have hhalf : 0 < ε / 2 := by linarith only [hε]
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (B / (ε / 2))
  let L := max 1 L₀
  have hL : 0 < L := Nat.zero_lt_one.trans_le (le_max_left 1 L₀)
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hBL : B / (L : ℝ) < ε / 2 := by
    have hle : (L₀ : ℝ) ≤ L := Nat.cast_le.mpr (le_max_right 1 L₀)
    apply (div_lt_iff₀ hLR).mpr
    exact ((div_lt_iff₀ hhalf).mp (hL₀.trans_le hle)).trans_eq (mul_comm _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt (A / (ε / 2))
  refine ⟨L, hL, ?_⟩
  filter_upwards [eventually_ge_atTop J, eventually_ge_atTop M,
    eventually_ge_atTop (1 : ℕ)] with N hNJ hNM hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hN)
  have hAN : A / (N : ℝ) < ε / 2 := by
    have hle : (M : ℝ) ≤ N := Nat.cast_le.mpr hNM
    apply (div_lt_iff₀ hNR).mpr
    exact ((div_lt_iff₀ hhalf).mp (hM.trans_le hle)).trans_eq (mul_comm _ _)
  have hle : J ≤ a.slope * N := by
    calc
      J ≤ N := hNJ
      _ = 1 * N := (one_mul N).symm
      _ ≤ a.slope * N := Nat.mul_le_mul_right N (show 1 ≤ a.slope from a.positive)
  have hG : (e (a.slope * N) : ℝ) ≤ C * ((a.slope : ℝ) * (N : ℝ)) := by
    simpa only [Nat.cast_mul] using hJ (a.slope * N) hle
  have hdiv : ((e (a.slope * N) / L : ℕ) : ℝ) ≤
      C * ((a.slope : ℝ) * (N : ℝ)) / (L : ℝ) := by
    apply (le_div_iff₀ hLR).mpr
    exact (by exact_mod_cast Nat.div_mul_le_self (e (a.slope * N)) L :
      ((e (a.slope * N) / L : ℕ) : ℝ) * (L : ℝ) ≤ e (a.slope * N)).trans hG
  have hcard :
      (((Finset.range N).filter (fun t => L ≤ (rankCellDifference e a t).natAbs)).card : ℝ) ≤
        (K : ℝ) + (k : ℝ) * (((e (a.slope * N) / L : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcount L N hL
  rw [rankPatch_frequency_eq_card_filter]
  calc
    _ ≤ ((K : ℝ) + (k : ℝ) * (((e (a.slope * N) / L : ℕ) : ℝ) + 1)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcard hNR.le
    _ ≤ ((K : ℝ) + (k : ℝ) * (C * ((a.slope : ℝ) * (N : ℝ)) / (L : ℝ) + 1)) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl)
          (Nat.cast_nonneg k))) hNR.le
    _ = A / (N : ℝ) + B / (L : ℝ) := by
      dsimp only [A, B]
      field_simp [hNR.ne', hLR.ne']
      ring
    _ < ε := by linarith only [hAN, hBL]

private theorem exists_rankLine_eventual_cover {e : ℕ → ℕ} (hc : ComparableRanks e)
    {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (ℕ × ℕ × ℤ), (∀ v ∈ F, 0 < v.1 ∧ 0 < v.2.1) ∧
      ∀ᶠ N in atTop, frequency (fun t => ∀ v ∈ F, ¬ rankLine e a v t) N < ε := by
  classical
  by_cases h₁ : a = 1
  · subst a
    let v : ℕ × ℕ × ℤ := (1, 1, 0)
    let F : Finset (ℕ × ℕ × ℤ) := {v}
    have hnot (t : ℕ) : ¬ (∀ x ∈ F, ¬ rankLine e 1 x t) := by
      intro h
      exact h v (Finset.mem_singleton_self v) (by simp [v, rankLine])
    refine ⟨F, ?_, Eventually.of_forall fun N => ?_⟩
    · intro x hx
      have hv : x = v := Finset.mem_singleton.mp hx
      subst x
      exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
    · have hz : frequency (fun t => ∀ x ∈ F, ¬ rankLine e 1 x t) N = 0 := by
        rw [event_frequency_eq_sum]
        have hsum :
            (∑ t ∈ Finset.range N, @ite ℝ (∀ x ∈ F, ¬ rankLine e 1 x t)
              (Classical.propDecidable _) 1 0) = 0 :=
          Finset.sum_eq_zero fun t _ => ite_eq_right (hnot t)
        rw [hsum, zero_div]
      simpa only [hz] using hε
  · obtain ⟨F, hF, hf⟩ := hc a (by omega) ε hε
    let bad := fun t => ∀ v ∈ F, ¬ rankLine e a v t
    have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (frequency bad) :=
      isBoundedUnder_of ⟨1, fun N => (frequency_mem_unitInterval bad N).2⟩
    exact ⟨F, hF, eventually_lt_of_limsup_lt hf hb⟩

/-- A fixed affine output query is covered by finitely many exact physical
lines up to arbitrarily small exceptional frequency. -/
theorem exists_rankCellLine_eventual_cover {e : ℕ → ℕ} (he : StrictMono e)
    (hg : Kamae1973.HasLinearGrowth e) (hc : ComparableRanks e) (a : AffineForm)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (ℕ × ℕ × ℤ), (∀ v ∈ F, 0 < v.1 ∧ 0 < v.2.1) ∧
      ∀ᶠ N in atTop, frequency (fun t => ∀ v ∈ F, ¬ rankCellLine e a v t) N < ε := by
  classical
  have hε' : 0 < ε / 2 := by linarith only [hε]
  obtain ⟨G, hG, hbad⟩ := exists_rankLine_eventual_cover hc a.positive hε'
  obtain ⟨L, _, hgap⟩ := exists_rankCellDifference_frequency_lt he hg a hε'
  let shift (p : (ℕ × ℕ × ℤ) × ℤ) : ℕ × ℕ × ℤ :=
    (p.1.1, p.1.2.1, p.1.2.2 + (p.1.1 : ℤ) * p.2)
  let F := (G.product (Finset.Icc (-(L : ℤ)) (L : ℤ))).image shift
  let Q (i : Fin 2) (t : ℕ) : Prop :=
    if i = 0 then ∀ v ∈ G, ¬ rankLine e a.slope v t
    else L ≤ (rankCellDifference e a t).natAbs
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact hG p.1 (Finset.mem_product.mp hp).1
  · have hpoint (t : ℕ) (ht : ∀ v ∈ F, ¬ rankCellLine e a v t) : ∃ i, Q i t := by
      by_cases hbad : ∀ v ∈ G, ¬ rankLine e a.slope v t
      · exact ⟨0, by simpa only [Q, ite_eq_left rfl] using hbad⟩
      by_cases hgap : L ≤ (rankCellDifference e a t).natAbs
      · exact ⟨1, by simpa [Q] using hgap⟩
      exfalso
      push Not at hbad
      obtain ⟨v, hv, hline⟩ := hbad
      let d := rankCellDifference e a t
      have hd : d ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
        change ¬ L ≤ d.natAbs at hgap
        exact Finset.mem_Icc.mpr (by omega)
      have hmem : shift (v, d) ∈ F :=
        Finset.mem_image.mpr ⟨(v, d), Finset.mem_product.mpr ⟨hv, hd⟩, rfl⟩
      apply ht _ hmem
      unfold rankLine at hline
      unfold rankCellLine
      dsimp only [shift, d, rankCellDifference]
      linear_combination hline
    filter_upwards [hbad, hgap] with N h₁ h₂
    have hle := frequency_le_sum_of_cover _ Q hpoint N
    have hsum :
        (∑ i : Fin 2, frequency (Q i) N) =
          frequency (fun t => ∀ v ∈ G, ¬ rankLine e a.slope v t) N +
            frequency (fun t => L ≤ (rankCellDifference e a t).natAbs) N := by
      rw [Fin.sum_univ_two]
      have hq₀ : Q 0 = (fun t => ∀ v ∈ G, ¬ rankLine e a.slope v t) := by
        funext t
        simp [Q]
      have hq₁ : Q 1 = (fun t => L ≤ (rankCellDifference e a t).natAbs) := by
        funext t
        simp [Q]
      rw [hq₀, hq₁]
    linarith only [hle, hsum, h₁, h₂]

/-- The coordinatewise finite line families cover an entire fixed window
up to arbitrarily small exceptional frequency in its rank parameter. -/
theorem exists_rankWindow_eventual_cover {e : ℕ → ℕ} (he : StrictMono e)
    (hg : Kamae1973.HasLinearGrowth e) (hc : ComparableRanks e)
    {I : Type*} [Fintype I] (a : I → AffineForm) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : I → Finset (ℕ × ℕ × ℤ),
      (∀ i v, v ∈ F i → 0 < v.1 ∧ 0 < v.2.1) ∧
      ∀ᶠ N in atTop, frequency (fun t => ¬ ∃ p : I → ℕ × ℕ × ℤ,
        ∀ i, p i ∈ F i ∧ rankCellLine e (a i) (p i) t) N < ε := by
  classical
  let η := ε / ((Fintype.card I : ℝ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hco (i : I) := exists_rankCellLine_eventual_cover he hg hc (a i) hη
  choose F hF using hco
  refine ⟨F, fun i v hv => (hF i).1 v hv, ?_⟩
  let Q (i : I) (t : ℕ) := ∀ v ∈ F i, ¬ rankCellLine e (a i) v t
  have hpoint (t : ℕ) (ht : ¬ ∃ p : I → ℕ × ℕ × ℤ,
      ∀ i, p i ∈ F i ∧ rankCellLine e (a i) (p i) t) : ∃ i, Q i t := by
    by_contra! h
    have hl (i : I) : ∃ v ∈ F i, rankCellLine e (a i) v t := by
      have hh := h i
      change ¬ (∀ v ∈ F i, ¬ rankCellLine e (a i) v t) at hh
      push Not at hh
      exact hh
    choose p hp hline using hl
    exact ht ⟨p, fun i => ⟨hp i, hline i⟩⟩
  have hlarge : ∀ᶠ N in atTop, ∀ i : I, frequency (Q i) N < η :=
    eventually_all.mpr fun i => (hF i).2
  filter_upwards [hlarge] with N hN
  calc
    _ ≤ ∑ i, frequency (Q i) N := frequency_le_sum_of_cover _ Q hpoint N
    _ ≤ ∑ _i : I, η := Finset.sum_le_sum fun i _ => (hN i).le
    _ = (Fintype.card I : ℝ) * η := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < ε := by
      dsimp only [η]
      have hpos : (0 : ℝ) < (Fintype.card I : ℝ) + 1 := by positivity
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hpos).mpr
      nlinarith only [hε]

/-- One positive modulus clears the denominators of every line in the
finite coordinatewise patch families. -/
theorem exists_rankPatch_common_denominator {I : Type*} [Fintype I]
    (F : I → Finset (ℕ × ℕ × ℤ))
    (hF : ∀ i v, v ∈ F i → 0 < v.1) :
    ∃ D : ℕ, 0 < D ∧ ∀ i v, v ∈ F i → v.1 ∣ D := by
  classical
  let S := Finset.univ.biUnion F
  let D := ∏ v ∈ S, v.1
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact hF i v hi
  exact ⟨D, hD, fun i v hv => Finset.dvd_prod_of_mem Prod.fst
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)⟩

/-- On a fixed anchor residue, a rational line is equivalent to an integer
affine form whose intercept satisfies the cleared equation. The positive
integer slope is independent of the sample parameter. -/
theorem rankCellLine_iff_integerized {e : ℕ → ℕ} (a : AffineForm)
    (v : ℕ × ℕ × ℤ) (hu : 0 < v.1) (hv : 0 < v.2.1)
    {D : ℕ} (hD : 0 < D) (hd : v.1 ∣ D) (r : ℕ) :
    ∃ α : ℕ, 0 < α ∧ ∀ t j : ℕ, e t = D * j + r →
      (rankCellLine e a v t ↔ ∃ β : ℤ,
        (v.1 : ℤ) * β = (v.2.1 : ℤ) * (r : ℤ) + v.2.2 ∧
          (e (a.cell t) : ℤ) = (α : ℤ) * (j : ℤ) + β) := by
  let α := v.2.1 * (D / v.1)
  have hquot : 0 < D / v.1 := Nat.div_pos (Nat.le_of_dvd hD hd) hu
  have hα : 0 < α := Nat.mul_pos hv hquot
  have hcast : ((D / v.1 : ℕ) : ℤ) * (v.1 : ℤ) = (D : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have heq : (v.1 : ℤ) * (α : ℤ) = (v.2.1 : ℤ) * (D : ℤ) := by
    calc
      _ = (v.2.1 : ℤ) * (((D / v.1 : ℕ) : ℤ) * (v.1 : ℤ)) := by
        dsimp only [α]
        push_cast
        ring
      _ = _ := by rw [hcast]
  refine ⟨α, hα, fun t j ht => ?_⟩
  have ht' : (e t : ℤ) = (D : ℤ) * (j : ℤ) + (r : ℤ) := by exact_mod_cast ht
  unfold rankCellLine
  rw [ht']
  constructor
  · intro h
    refine ⟨(e (a.cell t) : ℤ) - (α : ℤ) * (j : ℤ), ?_, ?_⟩
    · linear_combination h - (j : ℤ) * heq
    · ring
  · rintro ⟨β, hβ, haddr⟩
    rw [haddr]
    linear_combination hβ + (j : ℤ) * heq

private theorem clock_increment_integral_eventually_eq {I : Type*} [Finite I]
    (X inc : I → ℕ → ℤ)
    (h : ∀ i, ∀ᶠ n in atTop, X i (n + 1) - X i n = inc i n) :
    ∃ Y : I → ℕ → ℤ,
      (∀ i n, Y i (n + 1) - Y i n = inc i n) ∧
      ∀ᶠ n in atTop, ∀ i, Y i n = X i n := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_all.mpr h)
  let Y (i : I) (n : ℕ) := X i K - (∑ t ∈ Finset.range K, inc i t) +
    ∑ t ∈ Finset.range n, inc i t
  refine ⟨Y, fun i n => ?_, eventually_atTop.mpr ⟨K, ?_⟩⟩
  · unfold Y
    rw [Finset.sum_range_succ]
    ring
  · intro n hn i
    have hreach (m : ℕ) : Y i (K + m) = X i (K + m) := by
      induction m with
      | zero => simp [Y]
      | succ m ih =>
          have H := hK (K + m) (Nat.le_add_right K m) i
          have E : Y i (K + m + 1) = Y i (K + m) + inc i (K + m) := by
            unfold Y
            rw [Finset.sum_range_succ]
            ring
          rw [← Nat.add_assoc, E, ih]
          omega
    simpa only [Nat.add_sub_of_le hn] using hreach (n - K)

/-- Finitely many exceptional initial increments do not affect the
clock orthogonality conclusion. Reintegrating the increments chooses
a new initial value that agrees with the original clock on the tail. -/
theorem affine_clock_zero_tests_orthogonal_eventually
    {α I : Type*} [Fintype α] [Fintype I] {b r s : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (z : ℕ → α) (hz : AffineOrthogonal z)
    (f : Fin r → AffineForm) (hf : Function.Injective f) (g : Fin s → AffineForm)
    (X : I → ℕ → ℤ) (step : I → (Fin s → α) → ℤ)
    (hstep : ∀ i, ∀ᶠ t in atTop,
      X i (t + 1) - X i t = step i (fun a => z ((g a).cell t)))
    (u : (Fin r → Fin b) → ℝ) (v : (Fin s → α) → (I → Bool) → ℝ)
    (hu : ∑ a, u a = 0) (hU : ∀ a, |u a| ≤ 1) (hV : ∀ a q, |v a q| ≤ 1) :
    Tendsto (scalarCesaro (fun t => u (fun i => x ((f i).cell t)) *
      v (fun i => z ((g i).cell t)) (fun i => decide (X i t = 0)))) atTop (𝓝 0) := by
  classical
  let inc (i : I) (t : ℕ) := step i (fun a => z ((g a).cell t))
  obtain ⟨Y, hY, hEq⟩ := clock_increment_integral_eventually_eq X inc hstep
  let D (i : I) := ∑ a : Fin s → α, (step i a).natAbs
  have hD (i : I) (t : ℕ) : |Y i (t + 1) - Y i t| ≤ (D i : ℤ) := by
    rw [hY]
    have H : (inc i t).natAbs ≤ D i :=
      Finset.single_le_sum (fun a _ => Nat.zero_le (step i a).natAbs)
        (Finset.mem_univ (fun a => z ((g a).cell t)))
    have H' : ((inc i t).natAbs : ℤ) ≤ (D i : ℤ) := by exact_mod_cast H
    rcases le_total 0 (inc i t) with hp | hp
    · simpa only [Int.ofNat_natAbs_of_nonneg hp, abs_of_nonneg hp] using H'
    · simpa only [Int.ofNat_natAbs_of_nonpos hp, abs_of_nonpos hp] using H'
  apply scalarCesaro_eventually_congr
    (affine_clock_zero_tests_orthogonal hb x hx z hz f hf g D Y step hD hY u v hu hU hV)
  filter_upwards [hEq] with t ht
  have hdec : (fun i => decide (Y i t = 0)) = (fun i => decide (X i t = 0)) := by
    funext i
    rw [ht i]
  rw [hdec]

private def validRankPatch {P : Type*} {m : ℕ}
    (e : ℕ → ℕ) (anchor : AffineForm) (a : Fin m → AffineForm)
    (target : P → Fin m → AffineForm) (enabled : P → Prop) (n : ℕ) (p : P) : Prop :=
  enabled p ∧ Kamae1973.rangeIndicator e (anchor.cell n) = true ∧
    ∀ i, Kamae1973.rangeIndicator e ((target p i).cell n) = true ∧
      rankCountClock e anchor (target p i) (a i) n = 0

private theorem rankPatch_score_tendsto {P : Type*} [Fintype P] [LinearOrder P]
    {e : ℕ → ℕ} {b m : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    (anchor : AffineForm) (a : Fin m → AffineForm) (target : P → Fin m → AffineForm)
    (enabled : P → Prop) (hinj : ∀ p, enabled p → Function.Injective (target p))
    (U : (Fin m → Fin b) → ℝ) (hU₀ : ∑ w, U w = 0) (hU₁ : ∀ w, |U w| ≤ 1)
    (S : Finset P) (p : P) :
    Tendsto (scalarCesaro (fun n =>
      @ite ℝ (firstValidRankPatch S (validRankPatch e anchor a target enabled n) p)
        (Classical.propDecidable _) (U (fun i => x ((target p i).cell n))) 0)) atTop (𝓝 0) := by
  classical
  by_cases hp : enabled p
  · let I := P × Fin m
    let X (i : I) := rankCountClock e anchor (target i.1 i.2) (a i.2)
    have hX (i : I) := eventually_rankCountClock_step_mask e anchor (target i.1 i.2) (a i.2)
    choose k f H hH using hX
    let M := Option I ⊕ (Σ i : I, Fin (k i))
    let forms : M → AffineForm
      | Sum.inl none => anchor
      | Sum.inl (some i) => target i.1 i.2
      | Sum.inr i => f i.1 i.2
    let idx := Fintype.equivFin M
    let g := forms ∘ idx.symm
    let step (i : I) (m : Fin (Fintype.card M) → Bool) :=
      H i (fun j => m (idx (Sum.inr ⟨i, j⟩)))
    let valid (m : Fin (Fintype.card M) → Bool) (zz : I → Bool) (q : P) :=
      enabled q ∧ m (idx (Sum.inl none)) = true ∧
        ∀ i, m (idx (Sum.inl (some (q, i)))) = true ∧ zz (q, i) = true
    let V (m : Fin (Fintype.card M) → Bool) (zz : I → Bool) : ℝ :=
      if firstValidRankPatch S (valid m zz) p then 1 else 0
    let z := Kamae1973.rangeIndicator e
    have hs (i : I) : ∀ᶠ n in atTop,
        X i (n + 1) - X i n = step i (fun j => z ((g j).cell n)) := by
      apply (hH i).mono
      intro n hn
      simpa only [X, step, g, Function.comp_apply, Equiv.symm_apply_apply, forms, z] using hn
    have hV (m : Fin (Fintype.card M) → Bool) (zz : I → Bool) : |V m zz| ≤ 1 := by
      unfold V
      split <;> norm_num
    have hvan := affine_clock_zero_tests_orthogonal_eventually hb x hx z hz
      (target p) (hinj p hp) g X step hs U V hU₀ hU₁ hV
    have hsame (n : ℕ) (q : P) :
        valid (fun j => z ((g j).cell n)) (fun i => decide (X i n = 0)) q ↔
          validRankPatch e anchor a target enabled n q := by
      simp only [valid, g, Function.comp_apply, Equiv.symm_apply_apply, forms, X, z,
        decide_eq_true_eq, validRankPatch]
    apply scalarCesaro_eventually_congr hvan
    exact Eventually.of_forall fun n => by
      have Hfirst : firstValidRankPatch S
          (valid (fun j => z ((g j).cell n)) (fun i => decide (X i n = 0))) p ↔
          firstValidRankPatch S (validRankPatch e anchor a target enabled n) p := by
        simp only [firstValidRankPatch, hsame]
      by_cases hval : firstValidRankPatch S (validRankPatch e anchor a target enabled n) p
      · simp only [V, ite_eq_left (Hfirst.mpr hval), ite_eq_left hval, mul_one]
      · have hfalse : ¬ firstValidRankPatch S
            (valid (fun j => z ((g j).cell n)) (fun i => decide (X i n = 0))) p :=
          fun h => hval (Hfirst.mp h)
        simp only [V, ite_eq_right hfalse, ite_eq_right hval, mul_zero]
  · have hfalse (n : ℕ) :
        ¬ firstValidRankPatch S (validRankPatch e anchor a target enabled n) p :=
      fun h => hp h.2.1.1
    have hfun :
        (fun n => @ite ℝ (firstValidRankPatch S (validRankPatch e anchor a target enabled n) p)
          (Classical.propDecidable _) (U (fun i => x ((target p i).cell n))) 0) = fun _ => 0 :=
      funext fun n => ite_eq_right (hfalse n)
    rw [hfun]
    change Tendsto (fun N : ℕ => (∑ _n ∈ Finset.range N, (0 : ℝ)) / (N : ℝ))
      atTop (𝓝 0)
    simp only [Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds

/-- A bounded centered test of a fixed finite family of distinct output
affine forms has vanishing mean under finite affine rank covers and
orthogonality of the range mask. -/
theorem rankPatch_centered_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hg : Kamae1973.HasLinearGrowth e) (hc : ComparableRanks e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b m : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (a : Fin m → AffineForm) (ha : Function.Injective a)
    (U : (Fin m → Fin b) → ℝ) (hU₀ : ∑ w, U w = 0) (hU₁ : ∀ w, |U w| ≤ 1) :
    Tendsto (scalarCesaro fun t => U (fun i => x (e ((a i).cell t)))) atTop (𝓝 0) := by
  classical
  let Z (t : ℕ) := U (fun i => x (e ((a i).cell t)))
  apply scalarCesaro_tendsto_of_rankPatch_approximations Z (by norm_num : (0 : ℝ) < 1)
    (fun t => hU₁ _)
  intro ε hε
  obtain ⟨F, hF, hcover⟩ := exists_rankWindow_eventual_cover he hg hc a hε
  obtain ⟨D, hD, hdiv⟩ := exists_rankPatch_common_denominator F
    (fun i v hv => (hF i v hv).1)
  let Choices := (i : Fin m) → {v // v ∈ F i}
  let P := Fin (Fintype.card Choices)
  let code := Fintype.equivFin Choices
  let line (p : P) (i : Fin m) : ℕ × ℕ × ℤ := (code.symm p i).val
  have hmem (p : P) (i : Fin m) : line p i ∈ F i := (code.symm p i).property
  let good (t : ℕ) := ∃ v : Fin m → ℕ × ℕ × ℤ,
    ∀ i, v i ∈ F i ∧ rankCellLine e (a i) (v i) t
  have hline (r : Fin D) (p : P) (i : Fin m) :=
    rankCellLine_iff_integerized (e := e) (a i) (line p i) (hF i _ (hmem p i)).1
      (hF i _ (hmem p i)).2 hD (hdiv i _ (hmem p i)) r.val
  choose α hα using hline
  let intercept (r : Fin D) (p : P) (i : Fin m) : Prop :=
    ∃ β : ℤ, ((line p i).1 : ℤ) * β =
      ((line p i).2.1 : ℤ) * (r.val : ℤ) + (line p i).2.2
  let β (r : Fin D) (p : P) (i : Fin m) : ℤ :=
    if h : intercept r p i then h.choose else 0
  let anchor (r : Fin D) : AffineForm := ⟨D, hD, r.val⟩
  let target (r : Fin D) (p : P) (i : Fin m) : AffineForm :=
    ⟨α r p i, (hα r p i).1, β r p i⟩
  let enabled (r : Fin D) (p : P) : Prop :=
    (∀ i, intercept r p i) ∧ Function.Injective (target r p)
  have hanchor (r : Fin D) (j : ℕ) : (anchor r).cell j = D * j + r.val := by
    change ((D : ℤ) * (j : ℤ) + (r.val : ℤ)).toNat = _
    rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
  have hhit (r : Fin D) (p : P) (i : Fin m) (t j : ℕ)
      (ht : e t = (anchor r).cell j) (h : rankCellLine e (a i) (line p i) t) :
      intercept r p i ∧ (target r p i).cell j = e ((a i).cell t) := by
    obtain ⟨β₀, hβ₀, haddr⟩ := ((hα r p i).2 t j (by rwa [hanchor] at ht)).mp h
    have hβ : intercept r p i := ⟨β₀, hβ₀⟩
    have hβeq : β r p i = β₀ := by
      dsimp only [β]
      rw [dite_eq_left hβ]
      have hpos := (hF i _ (hmem p i)).1
      have hne : ((line p i).1 : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact (Int.mul_eq_mul_left_iff hne).mp (hβ.choose_spec.trans hβ₀.symm)
    refine ⟨hβ, ?_⟩
    change (((α r p i : ℕ) : ℤ) * (j : ℤ) + β r p i).toNat = _
    rw [hβeq, ← haddr, Int.toNat_natCast]
  let valid (r : Fin D) (j : ℕ) :=
    validRankPatch e (anchor r) a (target r) (enabled r) j
  let raw (r : Fin D) (p : P) (j : ℕ) : ℝ :=
    @ite ℝ (firstValidRankPatch Finset.univ (valid r j) p) (Classical.propDecidable _)
      (U (fun i => x ((target r p i).cell j))) 0
  let physical (p : Fin D × P) : ℕ → ℝ := rankPatchResidueLift D p.1.val (raw p.1 p.2)
  have hraw (r : Fin D) (p : P) : Tendsto (scalarCesaro (raw r p)) atTop (𝓝 0) :=
    rankPatch_score_tendsto hb x hx hz (anchor r) a (target r) (enabled r)
      (fun q h => h.2) U hU₀ hU₁ Finset.univ p
  have hrawabs (r : Fin D) (p : P) (j : ℕ) : |raw r p j| ≤ 1 := by
    unfold raw
    split
    · exact hU₁ _
    · norm_num
  have hphys (p : Fin D × P) : Tendsto (scalarCesaro (physical p)) atTop (𝓝 0) :=
    rankPatchResidueLift_tendsto hD (hrawabs p.1 p.2) (hraw p.1 p.2)
  refine ⟨good, Classical.decPred good, ?_, hcover⟩
  apply covered_rankPatch_tendsto he hg (Finset.univ : Finset (Fin D × P)) physical Z good
    (fun p _ => hphys p)
  · intro n hn
    apply Finset.sum_eq_zero
    intro p _
    by_cases hmod : n % D = p.1.val
    · have hpos : (anchor p.1).cell (n / D) = n := by
        rw [hanchor, ← hmod, Nat.div_add_mod]
      unfold physical rankPatchResidueLift raw
      rw [ite_eq_left hmod]
      apply ite_eq_right
      intro hp
      have hv := (hp.2.1 : valid p.1 (n / D) p.2).2.1
      exact hn (by rwa [hpos] at hv)
    · simp only [physical, rankPatchResidueLift, ite_eq_right hmod]
  · have hcast : ∀ᶠ t in atTop, ∀ i, ((a i).cell t : ℤ) = integerAddress (a i) t :=
      eventually_all.mpr fun i => eventually_cell_cast (a i)
    have htarget : ∀ᶠ t in atTop, ∀ r p i,
        ((target r p i).cell (e t / D) : ℤ) = integerAddress (target r p i) (e t / D) := by
      refine eventually_all.mpr fun r => eventually_all.mpr fun p => eventually_all.mpr fun i => ?_
      exact ((Nat.tendsto_div_const_atTop hD.ne').comp he.tendsto_atTop).eventually
        (eventually_cell_cast (target r p i))
    have hinj : ∀ᶠ t in atTop, Function.Injective (fun i => (a i).cell t) := by
      have H : ∀ᶠ t in atTop, ∀ i j : Fin m, i ≠ j → (a i).cell t ≠ (a j).cell t := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => (h hij).elim
        · exact (eventually_affineCell_ne fun h => hij (ha h)).mono fun _ h _ => h
      exact H.mono fun _ h i j heq => Classical.byContradiction fun hn => h i j hn heq
    filter_upwards [hcast, hinj, htarget] with t hcastT hinjT htargetT
    let r : Fin D := ⟨e t % D, Nat.mod_lt _ hD⟩
    let j := e t / D
    have hrt : r.val = e t % D := rfl
    have hat : e t = (anchor r).cell j := by
      rw [hanchor, hrt]
      exact (Nat.div_add_mod (e t) D).symm
    have haddr (p : P) (hv : valid r j p) (i : Fin m) :
        (target r p i).cell j = e ((a i).cell t) :=
      (rankCountClock_valid_iff he (anchor r) (target r p i) (a i) hat (hcastT i)).mpr
        (hv.2.2 i)
    have hgood : (∃ p ∈ (Finset.univ : Finset P), valid r j p) ↔ good t := by
      constructor
      · rintro ⟨p, _, hv⟩
        refine ⟨line p, fun i => ⟨hmem p i, ?_⟩⟩
        have hβ : intercept r p i := hv.1.1 i
        have hconst : ((line p i).1 : ℤ) * β r p i =
            ((line p i).2.1 : ℤ) * (r.val : ℤ) + (line p i).2.2 := by
          dsimp only [β]
          rw [dite_eq_left hβ]
          exact hβ.choose_spec
        have hcastTarget : ((target r p i).cell j : ℤ) = integerAddress (target r p i) j :=
          htargetT r p i
        have htLine : (e ((a i).cell t) : ℤ) =
            (α r p i : ℤ) * (j : ℤ) + β r p i := by
          rw [← haddr p hv i, hcastTarget]
          rfl
        exact ((hα r p i).2 t j (by rwa [hanchor] at hat)).mpr ⟨β r p i, hconst, htLine⟩
      · rintro ⟨v, hv⟩
        let p := code (fun i => ⟨v i, (hv i).1⟩)
        have hp (i : Fin m) : line p i = v i := by simp [p, line]
        have hh (i : Fin m) := hhit r p i t j hat (by rw [hp]; exact (hv i).2)
        have h_inj : Function.Injective (target r p) := by
          intro i l heq
          apply hinjT
          apply he.injective
          rw [← (hh i).2, ← (hh l).2, heq]
        refine ⟨p, Finset.mem_univ _, ⟨fun i => (hh i).1, h_inj⟩, ?_, ?_⟩
        · exact (Kamae1973.rangeIndicator_eq_true_iff e _).mpr ⟨t, hat⟩
        · intro i
          exact (rankCountClock_valid_iff he (anchor r) (target r p i) (a i) hat (hcastT i)).mp
            (hh i).2
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · have hmatch : (∑ p : P, physical (r, p) (e t)) = ∑ p : P, raw r p j := by
        apply Finset.sum_congr rfl
        intro p _
        exact ite_eq_left hrt.symm
      rw [hmatch]
      have hscore :=
        sum_firstValidRankPatch_eq (Finset.univ : Finset P) (valid r j)
          (fun p => U (fun i => x ((target r p i).cell j))) (Z t)
          (fun p _ hp => by
            have hm : (fun i => x ((target r p i).cell j)) =
                (fun i => x (e ((a i).cell t))) := funext fun i => congrArg x (haddr p hp i)
            rw [hm])
      simpa only [raw, hgood] using hscore
    · intro s _ hs
      apply Finset.sum_eq_zero
      intro p _
      have hn : e t % D ≠ s.val := fun h => hs (Fin.ext (h.symm.trans hrt.symm))
      simp only [physical, rankPatchResidueLift, ite_eq_right hn]
    · simp

private theorem rankPatch_pattern_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hg : Kamae1973.HasLinearGrowth e) (hc : ComparableRanks e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b m : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : JointAll x)
    (a : Fin m → AffineForm) (ha : Function.Injective a) (w : Fin m → Fin b) :
    Tendsto (frequency fun t => (fun i => x (e ((a i).cell t))) = w)
      atTop (𝓝 (((b : ℝ) ^ m)⁻¹)) := by
  classical
  let B := (b : ℝ) ^ m
  have hB : 1 ≤ B := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let U (v : Fin m → Fin b) := centeredSourceWord w v / B
  have hU₀ : (∑ v, U v) = 0 := by
    unfold U
    rw [← Finset.sum_div, centeredSourceWord_sum, zero_div]
  have hUf (v : Fin m → Fin b) :
      U v = @ite ℝ (v = w) (Classical.propDecidable _) 1 0 - B⁻¹ := by
    unfold U centeredSourceWord
    rw [sub_div, one_div]
    by_cases hv : v = w
    · simp only [ite_eq_left hv]
      change B / B - B⁻¹ = 1 - B⁻¹
      rw [div_self hBpos.ne']
    · simp only [ite_eq_right hv, zero_div]
  have hU₁ (v : Fin m → Fin b) : |U v| ≤ 1 := by
    rw [hUf]
    have hlo := inv_nonneg.mpr hBpos.le
    have hhi := inv_le_one_of_one_le₀ hB
    by_cases hv : v = w
    · rw [ite_eq_left hv]
      exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
    · rw [ite_eq_right hv]
      exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  have h := rankPatch_centered_tendsto he hg hc hz hb x hx a ha U hU₀ hU₁
  have hsum := h.add_const B⁻¹
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_one.trans_le hN)
  simp only [scalarCesaro, hUf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, event_frequency_eq_sum]
  field_simp [hpos.ne', hBpos.ne']
  ring

/-- Finite affine covers and orthogonality of the selector's range mask
preserve all orders of joint affine normality. -/
theorem preservesOrder_none_none_of_comparableRanks_of_AO {e : ℕ → ℕ}
    (he : StrictMono e) (hg : Kamae1973.HasLinearGrowth e) (hc : ComparableRanks e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e)) :
    PreservesOrder e none none := by
  intro b hb x hx h _ r _ _ s hs hmono c W _
  let J := Σ i : Fin r, Fin (W i).length
  let v (i : J) := (W i.1).get i.2
  let g (i : J) : AffineForm := ⟨s i.1, hs i.1, c i.1 + (i.2.val : ℤ)⟩
  let idx := Fintype.equivFin J
  let a := g ∘ idx.symm
  let w := v ∘ idx.symm
  have hgInj : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hh
    have hi : i = i' := hmono.injective (congrArg AffineForm.slope hh)
    subst i'
    have hj : (j.val : ℤ) = (j'.val : ℤ) := add_left_cancel (congrArg AffineForm.offset hh)
    have heq : j = j' := Fin.ext (by exact_mod_cast hj)
    subst j'
    rfl
  have hpat := rankPatch_pattern_tendsto he hg hc hz hb x hx a
    (hgInj.comp idx.symm.injective) w
  have hcard : Fintype.card J = ∑ i, (W i).length := by
    simp only [J, Fintype.card_sigma, Fintype.card_fin]
  rw [← hcard]
  apply event_frequency_limit_of_eventually_iff _ _ ?_ hpat
  filter_upwards [eventually_nonnegative_slope_bases s c hs] with t ht
  have hcell (j : J) :
      (g j).cell t = ((s j.1 : ℤ) * (t : ℤ) + c j.1).toNat + j.2.val :=
    rectangle_cell_add (s j.1) (c j.1) t j.2.val (ht j.1)
  have hgroup := grouped_word_event s c (fun i => (W i).length) (x ∘ e) t v ht
  have hform :
      ((fun i => x (e ((a i).cell t))) = w) ↔
        (fun j : J => (x ∘ e) (((s j.1 : ℤ) * (t : ℤ) + c j.1).toNat + j.2.val)) = v := by
    constructor
    · intro hh
      funext j
      have H := congrFun hh (idx j)
      simpa only [a, w, Function.comp_apply, Equiv.symm_apply_apply, hcell] using H
    · intro hh
      funext i
      have H := congrFun hh (idx.symm i)
      simpa only [a, w, Function.comp_apply, hcell] using H
  exact hform.trans
    (by simpa only [v, List.ofFn_get, Agafonov.prefixList, Fin.val_cast] using hgroup.symm)

end Agafonov.Algthermo.Affine
