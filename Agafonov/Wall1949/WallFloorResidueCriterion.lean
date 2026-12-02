import Agafonov.Wall1949.WallRationalOperations
import Agafonov.Wall1949.WallFloorResidues
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-!
# Floor residues and Class IV corollaries

Wall, *Normal Numbers* (1949), Section 3, the floor-residue criterion and its
Class IV corollaries. A real is in Class III for the radix `r` exactly when, for
every step `a ≥ 1` and modulus `c ≥ 2`, the floor residues of `x r^(a j)` modulo
`c` are equidistributed. The printed argument that two auxiliary sequences
"differ only in the first n values" is repaired by the index-shift identity
`B_(N+n) = B_n + A_N` (erratum E-PREFIX-INDEX). Class IV versions of Theorem 6,
the rational operations and the criterion follow by quantifying over all radices.
-/

noncomputable section

/-- Count the occurrences of an event among observations at positions 1 through N.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
def wallEventCount (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => P (j + 1))).card

/-- Count floor residues along Wall's one-based power-step orbit.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
def wallFloorResidueCount
    (r a c : ℕ) (x : ℝ) (b : ZMod c) (N : ℕ) : ℕ :=
  wallEventCount
    (fun j : ℕ =>
      (Int.floor (x * (r : ℝ) ^ (a * j)) : ZMod c) = b) N

private theorem wallEventCount_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    wallEventCount P (N + 1) =
      wallEventCount P N + (if P (N + 1) then 1 else 0) := by
  unfold wallEventCount
  simp only [Finset.card_filter, Finset.sum_range_succ]
  convert rfl

/-- Inserting a fixed prefix gives the exact identity
B_(N+n) = B_n + A_N for one-based event counts.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
private theorem wallEventCount_prefixInsertion
    (P Q : ℕ → Prop) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → (P j ↔ Q (j + n))) (N : ℕ) :
    wallEventCount Q (N + n) =
      wallEventCount Q n + wallEventCount P N := by
  classical
  induction N with
  | zero =>
      simp [wallEventCount]
  | succ N ih =>
      have hindex : N + 1 + n = (N + n) + 1 := by omega
      have hp : Q (N + n + 1) ↔ P (N + 1) := by
        have heq : N + n + 1 = (N + 1) + n := by omega
        rw [heq]
        exact (h (N + 1) (by omega)).symm
      calc
        wallEventCount Q ((N + 1) + n) =
            wallEventCount Q ((N + n) + 1) :=
          congrArg (wallEventCount Q) hindex
        _ = wallEventCount Q (N + n) +
              (if Q (N + n + 1) then 1 else 0) :=
          wallEventCount_succ Q (N + n)
        _ = wallEventCount Q n + wallEventCount P N +
              (if P (N + 1) then 1 else 0) := by
          rw [ih, hp]
        _ = wallEventCount Q n + wallEventCount P (N + 1) := by
          rw [wallEventCount_succ P N]
          omega

private theorem wallPrefixFrequency_iff
    (A B : ℕ → ℕ) (n : ℕ)
    (h : ∀ N : ℕ, B (N + n) = B n + A N) (L : ℝ) :
    Tendsto (fun N : ℕ => (A N : ℝ) / (N : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => (B N : ℝ) / (N : ℝ)) atTop (𝓝 L) := by
  have hsmall :
      Tendsto (fun N : ℕ => (B n : ℝ) / ((N + n : ℕ) : ℝ))
        atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (B n : ℝ)).comp
      (tendsto_add_atTop_nat n)
  have hratio :
      Tendsto (fun N : ℕ => (N : ℝ) / ((N + n : ℕ) : ℝ))
        atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using
      (tendsto_natCast_div_add_atTop (n : ℝ))
  have hratioBack :
      Tendsto (fun N : ℕ => ((N + n : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 1) := by
    have hlim :
        Tendsto (fun N : ℕ => (1 : ℝ) + (n : ℝ) / (N : ℝ))
          atTop (𝓝 1) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have heq :
        ((N + n : ℕ) : ℝ) / (N : ℝ) =
          1 + (n : ℝ) / (N : ℝ) := by
      rw [Nat.cast_add]
      field_simp [hN0]
    exact heq.symm
  have hcount (N : ℕ) (hN : 0 < N) :
      (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) =
        (B n : ℝ) / ((N + n : ℕ) : ℝ) +
          ((A N : ℝ) / (N : ℝ)) *
            ((N : ℝ) / ((N + n : ℕ) : ℝ)) := by
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have hNn0 : ((N + n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt
        (show 0 < N + n by omega))
    rw [h N, Nat.cast_add]
    field_simp [hN0, hNn0]
  constructor
  · intro hA
    have hlim :
        Tendsto
          (fun N : ℕ =>
            (B n : ℝ) / ((N + n : ℕ) : ℝ) +
              ((A N : ℝ) / (N : ℝ)) *
                ((N : ℝ) / ((N + n : ℕ) : ℝ)))
          atTop (𝓝 L) := by
      simpa only [zero_add, mul_one] using
        hsmall.add (hA.mul hratio)
    have hshift :
        Tendsto
          (fun N : ℕ => (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ))
          atTop (𝓝 L) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact (hcount N hN).symm
    exact (tendsto_add_atTop_iff_nat n).mp hshift
  · intro hB
    have hshift :
        Tendsto
          (fun N : ℕ => (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ))
          atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat n).mpr hB
    have hdiff :
        Tendsto
          (fun N : ℕ =>
            (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) -
              (B n : ℝ) / ((N + n : ℕ) : ℝ))
          atTop (𝓝 L) := by
      simpa only [sub_zero] using hshift.sub hsmall
    have hlim :
        Tendsto
          (fun N : ℕ =>
            ((B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) -
                (B n : ℝ) / ((N + n : ℕ) : ℝ)) *
              (((N + n : ℕ) : ℝ) / (N : ℝ)))
          atTop (𝓝 L) := by
      simpa only [mul_one] using hdiff.mul hratioBack
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have hNn0 : ((N + n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt
        (show 0 < N + n by omega))
    have heq :
        ((B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) -
            (B n : ℝ) / ((N + n : ℕ) : ℝ)) *
          (((N + n : ℕ) : ℝ) / (N : ℝ)) =
            (A N : ℝ) / (N : ℝ) := by
      rw [h N, Nat.cast_add]
      field_simp [hN0, hNn0]
      ring
    exact heq

/-- Deleting or inserting a fixed finite prefix preserves every limiting
one-based event frequency, with the exact shift v_(j+n) = u_j.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
theorem wallEvent_frequency_prefixShift_iff
    (P Q : ℕ → Prop) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → (P j ↔ Q (j + n))) (L : ℝ) :
    Tendsto
      (fun N : ℕ => (wallEventCount P N : ℝ) / (N : ℝ))
      atTop (𝓝 L) ↔
    Tendsto
      (fun N : ℕ => (wallEventCount Q N : ℝ) / (N : ℝ))
      atTop (𝓝 L) := by
  exact wallPrefixFrequency_iff
    (wallEventCount P) (wallEventCount Q) n
    (wallEventCount_prefixInsertion P Q n h) L

/-- A signed integer floor has residue b modulo a positive modulus c
exactly on the half-open fractional-part cell with endpoints
b.val/c and (b.val+1)/c.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
theorem wall_floor_mod_iff_fract_cell
    (c : ℕ) (hc : 0 < c) (b : ZMod c) (y : ℝ) :
    ((Int.floor y : ZMod c) = b) ↔
      (b.val : ℝ) / (c : ℝ) ≤ Int.fract (y / (c : ℝ)) ∧
        Int.fract (y / (c : ℝ)) <
          ((b.val : ℝ) + 1) / (c : ℝ) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcne : (c : ℝ) ≠ 0 := ne_of_gt hcR
  have hbval : b.val < c := ZMod.val_lt b
  constructor
  · intro heq
    obtain ⟨k, hk⟩ :=
      (ZMod.intCast_eq_iff c (Int.floor y) b).mp heq
    have hrep :
        y = (c : ℝ) * (k : ℝ) + (b.val : ℝ) + Int.fract y := by
      calc
        y = (Int.floor y : ℝ) + Int.fract y :=
          (Int.floor_add_fract y).symm
        _ = _ := by
          rw [hk]
          push_cast
          ring
    have hbR : (b.val : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hbval)
    have hlow : (k : ℝ) ≤ y / (c : ℝ) := by
      apply (le_div_iff₀ hcR).2
      rw [hrep]
      nlinarith [Int.fract_nonneg y]
    have hhigh : y / (c : ℝ) < (k : ℝ) + 1 := by
      apply (div_lt_iff₀ hcR).2
      rw [hrep]
      nlinarith [hbR, Int.fract_lt_one y]
    have hkfloor : Int.floor (y / (c : ℝ)) = k :=
      Int.floor_eq_iff.mpr ⟨hlow, hhigh⟩
    have hdecomp :
        y / (c : ℝ) = (k : ℝ) + Int.fract (y / (c : ℝ)) := by
      calc
        y / (c : ℝ) =
            (Int.floor (y / (c : ℝ)) : ℝ) +
              Int.fract (y / (c : ℝ)) :=
          (Int.floor_add_fract _).symm
        _ = _ := by rw [hkfloor]
    have hfract :
        Int.fract (y / (c : ℝ)) =
          ((b.val : ℝ) + Int.fract y) / (c : ℝ) := by
      calc
        Int.fract (y / (c : ℝ)) =
            y / (c : ℝ) - (k : ℝ) := by linarith
        _ = _ := by
          conv_lhs => rw [hrep]
          (field_simp [hcne]; ring)
    rw [hfract]
    exact ⟨div_le_div_of_nonneg_right
        (by linarith [Int.fract_nonneg y]) hcR.le,
      div_lt_div_of_pos_right
        (by linarith [Int.fract_lt_one y]) hcR⟩
  · rintro ⟨hlo, hhi⟩
    have hleft :
        (b.val : ℝ) ≤
          (c : ℝ) * Int.fract (y / (c : ℝ)) := by
      have h := (div_le_iff₀ hcR).mp hlo
      nlinarith
    have hright :
        (c : ℝ) * Int.fract (y / (c : ℝ)) <
          (b.val : ℝ) + 1 := by
      have h := (lt_div_iff₀ hcR).mp hhi
      nlinarith
    have hrep :
        y = (c : ℝ) * (Int.floor (y / (c : ℝ)) : ℝ) +
          (c : ℝ) * Int.fract (y / (c : ℝ)) := by
      calc
        y = (y / (c : ℝ)) * (c : ℝ) :=
          (div_mul_cancel₀ y hcne).symm
        _ = (c : ℝ) *
            ((Int.floor (y / (c : ℝ)) : ℝ) +
              Int.fract (y / (c : ℝ))) := by
          rw [Int.floor_add_fract]
          ring
        _ = _ := by ring
    have hfloor :
        Int.floor y =
          (c : ℤ) * Int.floor (y / (c : ℝ)) + (b.val : ℤ) := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have hle :
            (c : ℝ) * (Int.floor (y / (c : ℝ)) : ℝ) +
              (b.val : ℝ) ≤ y := by
          nlinarith [hrep, hleft]
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hle
      · have hlt :
            y < (c : ℝ) * (Int.floor (y / (c : ℝ)) : ℝ) +
              (b.val : ℝ) + 1 := by
          nlinarith [hrep, hright]
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hlt
    rw [hfloor]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, zero_add]
    exact ZMod.natCast_zmod_val b

private theorem wallIntervalCount_split
    (f : ℕ → ℝ) (N : ℕ) (u v w : ℝ)
    (huv : u ≤ v) (hvw : v ≤ w) :
    wallIntervalCount f N u w =
      wallIntervalCount f N u v + wallIntervalCount f N v w := by
  classical
  unfold wallIntervalCount
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let y := Int.fract (f (j + 1))
  change (if u ≤ y ∧ y < w then (1 : ℕ) else 0) =
    (if u ≤ y ∧ y < v then 1 else 0) +
      (if v ≤ y ∧ y < w then 1 else 0)
  by_cases ha : u ≤ y
  · by_cases hb : y < v
    · have hc : y < w := lt_of_lt_of_le hb hvw
      have hn : ¬ v ≤ y := not_le_of_gt hb
      simp [ha, hb, hc, hn]
    · by_cases hc : y < w
      · have hd : v ≤ y := le_of_not_gt hb
        simp [ha, hb, hc, hd]
      · simp [hb, hc]
  · have hn : ¬ v ≤ y := by
      intro hv
      exact ha (huv.trans hv)
    simp [ha, hn]

private theorem wallIntervalCount_zero (f : ℕ → ℝ) (N : ℕ) :
    wallIntervalCount f N 0 0 = 0 := by
  classical
  simp [wallIntervalCount]

private theorem wallGrid_prefix_sum
    (f : ℕ → ℝ) (c : ℕ) (hc : 0 < c) :
    ∀ B N : ℕ, B ≤ c →
      wallIntervalCount f N 0 ((B : ℝ) / (c : ℝ)) =
        ∑ i ∈ Finset.range B,
          wallIntervalCount f N
            ((i : ℝ) / (c : ℝ))
            (((i : ℝ) + 1) / (c : ℝ)) := by
  intro B
  induction B with
  | zero =>
      intro N _hB
      simpa only [Nat.cast_zero, zero_div, Finset.range_zero,
        Finset.sum_empty] using wallIntervalCount_zero f N
  | succ B ih =>
      intro N hB
      have hB' : B ≤ c := by omega
      have hcR : (0 : ℝ) < c := by exact_mod_cast hc
      have hzero : (0 : ℝ) ≤ (B : ℝ) / (c : ℝ) :=
        div_nonneg (Nat.cast_nonneg B) hcR.le
      have hstep : (B : ℝ) / (c : ℝ) ≤
          ((B : ℝ) + 1) / (c : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hcR.le
      calc
        wallIntervalCount f N 0 (((B + 1 : ℕ) : ℝ) / (c : ℝ)) =
            wallIntervalCount f N 0 ((B : ℝ) / (c : ℝ)) +
              wallIntervalCount f N ((B : ℝ) / (c : ℝ))
                (((B : ℝ) + 1) / (c : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact wallIntervalCount_split f N 0 _ _ hzero hstep
        _ = (∑ i ∈ Finset.range B,
                wallIntervalCount f N
                  ((i : ℝ) / (c : ℝ))
                  (((i : ℝ) + 1) / (c : ℝ))) +
              wallIntervalCount f N ((B : ℝ) / (c : ℝ))
                (((B : ℝ) + 1) / (c : ℝ)) := by
          rw [ih N hB']
        _ = ∑ i ∈ Finset.range (B + 1),
              wallIntervalCount f N
                ((i : ℝ) / (c : ℝ))
                (((i : ℝ) + 1) / (c : ℝ)) := by
          rw [Finset.sum_range_succ]

private theorem wallGrid_prefix_frequency
    (f : ℕ → ℝ) (c : ℕ) (hc : 0 < c)
    (hcell : ∀ b : ZMod c,
      Tendsto
        (fun N : ℕ =>
          (wallIntervalCount f N
            ((b.val : ℝ) / (c : ℝ))
            (((b.val : ℝ) + 1) / (c : ℝ)) : ℝ) /
              (N : ℝ))
        atTop (𝓝 ((c : ℝ)⁻¹)))
    (B : ℕ) (hB : B ≤ c) :
    Tendsto
      (fun N : ℕ =>
        (wallIntervalCount f N 0 ((B : ℝ) / (c : ℝ)) : ℝ) /
          (N : ℝ))
      atTop (𝓝 ((B : ℝ) / (c : ℝ))) := by
  letI : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hterm (i : ℕ) (hi : i ∈ Finset.range B) :
      Tendsto
        (fun N : ℕ =>
          (wallIntervalCount f N
            ((i : ℝ) / (c : ℝ))
            (((i : ℝ) + 1) / (c : ℝ)) : ℝ) /
              (N : ℝ))
        atTop (𝓝 ((c : ℝ)⁻¹)) := by
    have hiB : i < B := Finset.mem_range.mp hi
    have hic : i < c := lt_of_lt_of_le hiB hB
    simpa only [ZMod.val_natCast_of_lt hic] using
      hcell (i : ZMod c)
  have hsum :=
    tendsto_finsetSum (Finset.range B) hterm
  have hlimit :
      (∑ _i ∈ Finset.range B, (c : ℝ)⁻¹) =
        (B : ℝ) / (c : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_eq_mul_inv]
  rw [hlimit] at hsum
  have hcount (N : ℕ) :
      (wallIntervalCount f N 0 ((B : ℝ) / (c : ℝ)) : ℝ) /
          (N : ℝ) =
        ∑ i ∈ Finset.range B,
          (wallIntervalCount f N
            ((i : ℝ) / (c : ℝ))
            (((i : ℝ) + 1) / (c : ℝ)) : ℝ) /
              (N : ℝ) := by
    rw [wallGrid_prefix_sum f c hc B N hB, Nat.cast_sum,
      div_eq_mul_inv, Finset.sum_mul]
    simp only [div_eq_mul_inv]
  exact hsum.congr' (.of_forall (fun N => (hcount N).symm))

private theorem wallGrid_lower_le_cdf
    (f : ℕ → ℝ) (N : ℕ) {u t : ℝ} (hut : u ≤ t) :
    wallIntervalCount f N 0 u ≤ wallCDFCount f N t := by
  classical
  unfold wallIntervalCount wallCDFCount
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, (hj.2.2.le.trans hut)⟩

private theorem wallGrid_cdf_le_upper
    (f : ℕ → ℝ) (N : ℕ) {t v : ℝ} (htv : t < v) :
    wallCDFCount f N t ≤ wallIntervalCount f N 0 v := by
  classical
  unfold wallIntervalCount wallCDFCount
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, Int.fract_nonneg _, lt_of_le_of_lt hj.2 htv⟩

private theorem wallFloorCDF_one (f : ℕ → ℝ) (N : ℕ) :
    wallCDFCount f N 1 = N := by
  classical
  have hpred (j : ℕ) : Int.fract (f (j + 1)) ≤ 1 :=
    (Int.fract_lt_one _).le
  simp [wallCDFCount, hpred]

/-- Frequencies of every cell on arbitrarily fine complete equal grids
force the literal closed Wall CDF to converge at each threshold.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
private theorem wallUD_of_smallGrid_frequencies
    (f : ℕ → ℝ) (C : ℕ → ℕ)
    (hCpos : ∀ n : ℕ, 0 < C n)
    (hCsmall : ∀ δ : ℝ, 0 < δ →
      ∃ n : ℕ, 1 / (C n : ℝ) < δ)
    (hgrid : ∀ n : ℕ, ∀ b : ZMod (C n),
      Tendsto
        (fun N : ℕ =>
          (wallIntervalCount f N
            ((b.val : ℝ) / (C n : ℝ))
            (((b.val : ℝ) + 1) / (C n : ℝ)) : ℝ) /
              (N : ℝ))
        atTop (𝓝 ((C n : ℝ)⁻¹))) :
    WallUD f := by
  intro t ht ht1
  by_cases htone : t = 1
  · subst t
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [wallFloorCDF_one]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  · have htlt : t < 1 := lt_of_le_of_ne ht1 htone
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hmesh⟩ := hCsmall (ε / 4) (by linarith)
    let c : ℕ := C n
    have hc : 0 < c := hCpos n
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    change 1 / (c : ℝ) < ε / 4 at hmesh
    let B : ℕ := Nat.floor ((c : ℝ) * t)
    have hct0 : 0 ≤ (c : ℝ) * t :=
      mul_nonneg hcR.le ht
    have hct : (c : ℝ) * t < (c : ℝ) := by
      simpa only [mul_one] using
        (mul_lt_mul_of_pos_left htlt hcR)
    have hBlt : B < c :=
      (Nat.floor_lt hct0).mpr hct
    have hBcast : (B : ℝ) ≤ (c : ℝ) * t :=
      Nat.floor_le hct0
    have hBhi : (c : ℝ) * t < (B : ℝ) + 1 := by
      exact Nat.lt_floor_add_one _
    have hleft : (B : ℝ) / (c : ℝ) ≤ t := by
      apply (div_le_iff₀ hcR).2
      nlinarith [hBcast]
    have hright : t < (((B + 1 : ℕ) : ℝ) / (c : ℝ)) := by
      apply (lt_div_iff₀ hcR).2
      push_cast
      nlinarith [hBhi]
    have hstep :
        (((B + 1 : ℕ) : ℝ) / (c : ℝ)) =
          (B : ℝ) / (c : ℝ) + 1 / (c : ℝ) := by
      push_cast
      ring
    have happroxL : t - ε / 4 < (B : ℝ) / (c : ℝ) := by
      rw [hstep] at hright
      linarith
    have happroxU :
        (((B + 1 : ℕ) : ℝ) / (c : ℝ)) < t + ε / 4 := by
      rw [hstep]
      linarith
    have hcells : ∀ b : ZMod c,
        Tendsto
          (fun N : ℕ =>
            (wallIntervalCount f N
              ((b.val : ℝ) / (c : ℝ))
              (((b.val : ℝ) + 1) / (c : ℝ)) : ℝ) /
                (N : ℝ))
          atTop (𝓝 ((c : ℝ)⁻¹)) := hgrid n
    have hbelow :=
      wallGrid_prefix_frequency f c hc hcells B (le_of_lt hBlt)
    have habove :=
      wallGrid_prefix_frequency f c hc hcells (B + 1)
        (Nat.succ_le_of_lt hBlt)
    have hslowL := Metric.tendsto_nhds.mp hbelow
      (ε / 4) (by linarith)
    have hslowU := Metric.tendsto_nhds.mp habove
      (ε / 4) (by linarith)
    filter_upwards [hslowL, hslowU] with N hLN hUN
    have hlower :
        (B : ℝ) / (c : ℝ) - ε / 4 <
          (wallIntervalCount f N 0 ((B : ℝ) / (c : ℝ)) : ℝ) /
            (N : ℝ) := by
      have hd :
          |(wallIntervalCount f N 0 ((B : ℝ) / (c : ℝ)) : ℝ) /
            (N : ℝ) - (B : ℝ) / (c : ℝ)| < ε / 4 := by
        simpa only [Real.dist_eq] using hLN
      linarith [(abs_lt.mp hd).1]
    have hupper :
        (wallIntervalCount f N 0
          (((B + 1 : ℕ) : ℝ) / (c : ℝ)) : ℝ) / (N : ℝ) <
          (((B + 1 : ℕ) : ℝ) / (c : ℝ)) + ε / 4 := by
      have hd :
          |(wallIntervalCount f N 0
            (((B + 1 : ℕ) : ℝ) / (c : ℝ)) : ℝ) /
              (N : ℝ) -
                (((B + 1 : ℕ) : ℝ) / (c : ℝ))| < ε / 4 := by
        simpa only [Real.dist_eq] using hUN
      linarith [(abs_lt.mp hd).2]
    have hboundL :
        (wallIntervalCount f N 0
          ((B : ℝ) / (c : ℝ)) : ℝ) / (N : ℝ) ≤
        (wallCDFCount f N t : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (wallGrid_lower_le_cdf f N hleft))
        (Nat.cast_nonneg N)
    have hboundU :
        (wallCDFCount f N t : ℝ) / (N : ℝ) ≤
        (wallIntervalCount f N 0
          (((B + 1 : ℕ) : ℝ) / (c : ℝ)) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (wallGrid_cdf_le_upper f N hright))
        (Nat.cast_nonneg N)
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith

private theorem wallFloorResidueCount_eq_interval
    (c : ℕ) (hc : 0 < c) (b : ZMod c)
    (f : ℕ → ℝ) (N : ℕ) :
    wallEventCount (fun j : ℕ => (Int.floor (f j) : ZMod c) = b) N =
      wallIntervalCount (fun j : ℕ => f j / (c : ℝ)) N
        ((b.val : ℝ) / (c : ℝ))
        (((b.val : ℝ) + 1) / (c : ℝ)) := by
  classical
  unfold wallEventCount wallIntervalCount
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hj, hp⟩
    exact ⟨hj, (wall_floor_mod_iff_fract_cell c hc b (f (j + 1))).mp hp⟩
  · rintro ⟨hj, hp⟩
    exact ⟨hj, (wall_floor_mod_iff_fract_cell c hc b (f (j + 1))).mpr hp⟩

private theorem wall_orbit_div_power_shift
    (r a n : ℕ) (hr : 0 < r) (x : ℝ) (j : ℕ) :
    (x / ((r ^ (a * n) : ℕ) : ℝ)) *
        (r : ℝ) ^ (a * (j + n)) =
      x * (r : ℝ) ^ (a * j) := by
  have hrR : (r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hr)
  have hpow : (r : ℝ) ^ (a * n) ≠ 0 :=
    pow_ne_zero _ hrR
  rw [Nat.cast_pow, mul_add, pow_add]
  field_simp [hpow]


/-- Wall's floor-residue criterion for Class III: for every positive
power step and every modulus at least two, all signed floor residues
occur with limiting frequency 1/c.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
theorem wallClassIII_iff_floorResidueFrequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    WallClassIII r hr x ↔
      ∀ a c : ℕ, 0 < a → 2 ≤ c → ∀ b : ZMod c,
        Tendsto
          (fun N : ℕ =>
            (wallFloorResidueCount r a c x b N : ℝ) / (N : ℝ))
          atTop (𝓝 ((c : ℝ)⁻¹)) := by
  constructor
  · intro hx a c ha hc b
    have hcpos : 0 < c := by omega
    have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
    have hcne : (c : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcpos)
    letI : NeZero c := ⟨Nat.ne_of_gt hcpos⟩
    have hdiv : WallClassIII r hr (x / (c : ℝ)) := by
      simpa only [Int.cast_natCast] using
        (wallClassIII_div r hr x hx (c : ℤ) hcne)
    have hI :=
      (wallUD_iff_intervalUD _).mp (hdiv a ha)
    have hblt : b.val < c := ZMod.val_lt b
    have hbR : (b.val : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hblt)
    have hlow : 0 ≤ (b.val : ℝ) / (c : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hcR.le
    have hmid :
        (b.val : ℝ) / (c : ℝ) ≤
          ((b.val : ℝ) + 1) / (c : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hcR.le
    have hhigh : ((b.val : ℝ) + 1) / (c : ℝ) ≤ 1 :=
      (div_le_one hcR).mpr hbR
    have hlim := hI _ _ hlow hmid hhigh
    have hwidth :
        ((b.val : ℝ) + 1) / (c : ℝ) -
          (b.val : ℝ) / (c : ℝ) = (c : ℝ)⁻¹ := by
      ring
    rw [hwidth] at hlim
    have hcount (N : ℕ) :
        wallFloorResidueCount r a c x b N =
          wallIntervalCount
            (fun j : ℕ => (x / (c : ℝ)) * (r : ℝ) ^ (a * j))
            N ((b.val : ℝ) / (c : ℝ))
              (((b.val : ℝ) + 1) / (c : ℝ)) := by
      unfold wallFloorResidueCount
      calc
        _ = wallIntervalCount
            (fun j : ℕ =>
              (x * (r : ℝ) ^ (a * j)) / (c : ℝ))
            N ((b.val : ℝ) / (c : ℝ))
              (((b.val : ℝ) + 1) / (c : ℝ)) :=
          wallFloorResidueCount_eq_interval c hcpos b _ N
        _ = _ := by
          congr 1
          funext j
          ring
    exact hlim.congr' (.of_forall (fun N =>
      (congrArg (fun k : ℕ => (k : ℝ) / (N : ℝ))
        (hcount N)).symm))
  · intro hres a ha
    let f : ℕ → ℝ := fun j => x * (r : ℝ) ^ (a * j)
    let C : ℕ → ℕ := fun n => r ^ (a * (n + 1))
    have hCpos (n : ℕ) : 0 < C n := by
      dsimp [C]
      exact pow_pos (by omega : 0 < r) _
    have hCsmall : ∀ δ : ℝ, 0 < δ →
        ∃ n : ℕ, 1 / (C n : ℝ) < δ := by
      intro δ hδ
      have hpow : 1 < ((r ^ a : ℕ) : ℝ) := by
        have htwo := wall_two_le_pow r a hr (by omega)
        have htwoR : (2 : ℝ) ≤ ((r ^ a : ℕ) : ℝ) := by
          exact_mod_cast htwo
        linarith
      obtain ⟨m, hm⟩ :=
        pow_unbounded_of_one_lt (1 / δ) hpow
      have hstep :
          ((r ^ a : ℕ) : ℝ) ^ m ≤
            ((r ^ a : ℕ) : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hpow.le
      have heq :
          (C m : ℝ) =
            ((r ^ a : ℕ) : ℝ) ^ (m + 1) := by
        dsimp [C]
        rw [pow_mul, Nat.cast_pow]
      have hbig : 1 / δ < (C m : ℝ) := by
        calc
          1 / δ < ((r ^ a : ℕ) : ℝ) ^ m := hm
          _ ≤ (C m : ℝ) := by rw [heq]; exact hstep
      have hcR : (0 : ℝ) < (C m : ℝ) := by
        exact_mod_cast (hCpos m)
      refine ⟨m, (div_lt_iff₀ hcR).2 ?_⟩
      have hmul := (div_lt_iff₀ hδ).mp hbig
      nlinarith
    have hgrid (n : ℕ) (b : ZMod (C n)) :
        Tendsto
          (fun N : ℕ =>
            (wallIntervalCount f N
              ((b.val : ℝ) / (C n : ℝ))
              (((b.val : ℝ) + 1) / (C n : ℝ)) : ℝ) /
                (N : ℝ))
          atTop (𝓝 ((C n : ℝ)⁻¹)) := by
      let c : ℕ := C n
      have hc : 0 < c := hCpos n
      have hcTwo : 2 ≤ c := by
        dsimp [c, C]
        exact wall_two_le_pow r (a * (n + 1)) hr
          (Nat.one_le_iff_ne_zero.mpr
            (Nat.ne_of_gt (Nat.mul_pos ha (Nat.succ_pos n))))
      let v : ℕ → ℝ :=
        fun j => (x / (c : ℝ)) * (r : ℝ) ^ (a * j)
      have hcount (N : ℕ) :
          wallFloorResidueCount r a c x b N =
            wallIntervalCount v N
              ((b.val : ℝ) / (c : ℝ))
              (((b.val : ℝ) + 1) / (c : ℝ)) := by
        change wallEventCount
            (fun j : ℕ =>
              (Int.floor (x * (r : ℝ) ^ (a * j)) : ZMod c) = b) N = _
        calc
          _ = wallIntervalCount
              (fun j : ℕ =>
                (x * (r : ℝ) ^ (a * j)) / (c : ℝ))
              N ((b.val : ℝ) / (c : ℝ))
                (((b.val : ℝ) + 1) / (c : ℝ)) :=
            wallFloorResidueCount_eq_interval c hc b _ N
          _ = _ := by
            have heq :
                (fun j : ℕ =>
                  (x * (r : ℝ) ^ (a * j)) / (c : ℝ)) = v := by
              funext j
              dsimp [v]
              ring
            rw [heq]
      have hv :
          Tendsto
            (fun N : ℕ =>
              (wallIntervalCount v N
                ((b.val : ℝ) / (c : ℝ))
                (((b.val : ℝ) + 1) / (c : ℝ)) : ℝ) / (N : ℝ))
            atTop (𝓝 ((c : ℝ)⁻¹)) := by
        exact (hres a c ha hcTwo b).congr'
          (.of_forall (fun N =>
            congrArg (fun k : ℕ => (k : ℝ) / (N : ℝ))
              (hcount N)))
      have hvshift (j : ℕ) :
          v (j + (n + 1)) = f j := by
        change
          (x / ((r ^ (a * (n + 1)) : ℕ) : ℝ)) *
              (r : ℝ) ^ (a * (j + (n + 1))) =
            x * (r : ℝ) ^ (a * j)
        exact wall_orbit_div_power_shift r a (n + 1)
          (by omega) x j
      let P : ℕ → Prop := fun j =>
        (b.val : ℝ) / (c : ℝ) ≤ Int.fract (f j) ∧
          Int.fract (f j) < ((b.val : ℝ) + 1) / (c : ℝ)
      let Q : ℕ → Prop := fun j =>
        (b.val : ℝ) / (c : ℝ) ≤ Int.fract (v j) ∧
          Int.fract (v j) < ((b.val : ℝ) + 1) / (c : ℝ)
      have hpq : ∀ j : ℕ, 1 ≤ j →
          (P j ↔ Q (j + (n + 1))) := by
        intro j _hj
        change
          ((b.val : ℝ) / (c : ℝ) ≤ Int.fract (f j) ∧
            Int.fract (f j) < ((b.val : ℝ) + 1) / (c : ℝ)) ↔
          ((b.val : ℝ) / (c : ℝ) ≤
              Int.fract (v (j + (n + 1))) ∧
            Int.fract (v (j + (n + 1))) <
              ((b.val : ℝ) + 1) / (c : ℝ))
        rw [hvshift j]
      have hvEvent :
          Tendsto
            (fun N : ℕ => (wallEventCount Q N : ℝ) / (N : ℝ))
            atTop (𝓝 ((c : ℝ)⁻¹)) := by
        simpa only [Q, wallEventCount, wallIntervalCount] using hv
      have hfEvent :=
        (wallEvent_frequency_prefixShift_iff P Q (n + 1)
          hpq ((c : ℝ)⁻¹)).mpr hvEvent
      simpa only [P, wallEventCount, wallIntervalCount] using hfEvent
    change WallUD f
    exact wallUD_of_smallGrid_frequencies
      f C hCpos hCsmall hgrid

/-- Absolute normality is equivalent to Class III in every integer
radix at least two.
Wall (1949), Section 3, Corollary 3 to Theorem 6. -/
theorem wallClassIV_iff_forall_classIII (x : ℝ) :
    WallClassIV x ↔
      ∀ r : ℕ, ∀ hr : 2 ≤ r, WallClassIII r hr x := by
  constructor
  · intro hx r hr a ha
    have hp : 2 ≤ r ^ a :=
      wall_two_le_pow r a hr (by omega)
    have hu := hx (r ^ a) hp
    change WallUD (fun j : ℕ => x * (r : ℝ) ^ (a * j))
    convert hu using 1
    funext j
    simp only [Nat.cast_pow, pow_mul]
  · intro hx r hr
    have hu := hx r hr 1 (by omega)
    simpa only [one_mul] using hu

/-- Dividing an absolutely normal number by any nonzero signed
integer preserves absolute normality.
Wall (1949), Section 3, Theorem 6 and Corollary 3. -/
theorem wallClassIV_div
    (x : ℝ) (hx : WallClassIV x)
    (b : ℤ) (hb : b ≠ 0) :
    WallClassIV (x / (b : ℝ)) := by
  apply (wallClassIV_iff_forall_classIII _).2
  intro r hr
  exact wallClassIII_div r hr x
    ((wallClassIV_iff_forall_classIII x).1 hx r hr) b hb

/-- Nonzero rational scaling preserves absolute normality.
Wall (1949), Section 3, rational-operation corollary and Corollary 3. -/
theorem wallClassIV_rat_mul
    (x : ℝ) (hx : WallClassIV x)
    (p : ℚ) (hp : p ≠ 0) :
    WallClassIV ((p : ℝ) * x) := by
  apply (wallClassIV_iff_forall_classIII _).2
  intro r hr
  exact wallClassIII_rat_mul r hr x
    ((wallClassIV_iff_forall_classIII x).1 hx r hr) p hp

/-- Adding any rational number preserves absolute normality.
Wall (1949), Section 3, rational-operation corollary and Corollary 3. -/
theorem wallClassIV_add_rat
    (x : ℝ) (hx : WallClassIV x)
    (q : ℚ) :
    WallClassIV (x + (q : ℝ)) := by
  apply (wallClassIV_iff_forall_classIII _).2
  intro r hr
  exact wallClassIII_add_rat r hr x
    ((wallClassIV_iff_forall_classIII x).1 hx r hr) q

/-- A rational affine map of nonzero rational slope preserves
absolute normality.
Wall (1949), Section 3, rational-operation corollary and Corollary 3. -/
theorem wallClassIV_rat_affine
    (x : ℝ) (hx : WallClassIV x)
    (p q : ℚ) (hp : p ≠ 0) :
    WallClassIV ((p : ℝ) * x + (q : ℝ)) := by
  apply (wallClassIV_iff_forall_classIII _).2
  intro r hr
  exact wallClassIII_rat_affine r hr x
    ((wallClassIV_iff_forall_classIII x).1 hx r hr) p q hp

/-- Corollary 3: absolute normality is equivalent to equidistribution
of all floor residues in every integer radix, with exponent step one.
Wall (1949), Section 3, Corollary 3 to Theorem 6. -/
theorem wallClassIV_iff_floorResidueFrequency (x : ℝ) :
    WallClassIV x ↔
      ∀ r : ℕ, 2 ≤ r → ∀ c : ℕ, 2 ≤ c → ∀ b : ZMod c,
        Tendsto
          (fun N : ℕ =>
            (wallFloorResidueCount r 1 c x b N : ℝ) / (N : ℝ))
          atTop (𝓝 ((c : ℝ)⁻¹)) := by
  constructor
  · intro hx r hr c hc b
    have hclass :=
      ((wallClassIV_iff_forall_classIII x).1 hx) r hr
    exact (wallClassIII_iff_floorResidueFrequency r hr x).1
      hclass 1 c (by omega) hc b
  · intro hres
    apply (wallClassIV_iff_forall_classIII x).2
    intro r hr
    apply (wallClassIII_iff_floorResidueFrequency r hr x).2
    intro a c ha hc b
    have hp : 2 ≤ r ^ a :=
      wall_two_le_pow r a hr (by omega)
    have hsource := hres (r ^ a) hp c hc b
    have hcount (N : ℕ) :
        wallFloorResidueCount (r ^ a) 1 c x b N =
          wallFloorResidueCount r a c x b N := by
      classical
      unfold wallFloorResidueCount wallEventCount
      apply congrArg Finset.card
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter, one_mul, Nat.cast_pow, pow_mul]
    exact hsource.congr' (.of_forall (fun N =>
      congrArg (fun k : ℕ => (k : ℝ) / (N : ℝ)) (hcount N)))

end

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallEvent_frequency_prefixShift_iff
#print axioms Agafonov.Wall1949.wall_floor_mod_iff_fract_cell
#print axioms Agafonov.Wall1949.wallClassIII_iff_floorResidueFrequency
#print axioms Agafonov.Wall1949.wallClassIV_iff_forall_classIII
#print axioms Agafonov.Wall1949.wallClassIV_div
#print axioms Agafonov.Wall1949.wallClassIV_rat_mul
#print axioms Agafonov.Wall1949.wallClassIV_add_rat
#print axioms Agafonov.Wall1949.wallClassIV_rat_affine
#print axioms Agafonov.Wall1949.wallClassIV_iff_floorResidueFrequency
