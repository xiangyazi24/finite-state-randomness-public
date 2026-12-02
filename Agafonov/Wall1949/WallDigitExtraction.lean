import Agafonov.Wall1949.WallClassThree
import Agafonov.Wall1949.WallDigitGrouping
import Agafonov.Wall1949.WallSparseDigitSeries
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Digit extraction (Wall 1949, Section 3, Theorem 7: first steps)

D. D. Wall, *Normal numbers* (1949), Section 3, Theorem 7: extracting every
`k`-th base-`r` digit of a Class III number gives a Class III number. This
module proves the first two facts of that proof. `wallDigitsReal_digit` says
that a digit stream that is not eventually `r - 1` is the digit expansion of
its series. `wallEveryKthDigit_projectedCounts` is the exact finite count:
occurrences of a word in the extracted stream are sums of occurrences of
length `k L` superblocks of the original digits, over the residue phases and
the compatible filler words. The frequency limit and Theorem 7 itself build on
these counts.
-/

open Filter
open scoped BigOperators

namespace Agafonov.Wall1949

noncomputable section

/-- The positional real determined by a stream of radix digits.
Wall (1949), Section 3, Theorem 7. -/
def wallDigitsReal (r : ℕ) (_hr : 2 ≤ r) (d : ℕ → Fin r) : ℝ :=
  Real.ofDigits d

private theorem wallOfDigits_lt_one_of_nonmax
    (r : ℕ) (hr : 2 ≤ r) (d : ℕ → Fin r)
    (k : ℕ) (hk : (d k).val < r - 1) :
    Real.ofDigits d < 1 := by
  have hrOne : 1 < r := by omega
  let last : Fin r := ⟨r - 1, Nat.sub_one_lt_of_lt hrOne⟩
  have hrReal : (0 : ℝ) < r := by
    exact_mod_cast (by omega : 0 < r)
  have hpow (i : ℕ) : 0 < ((r : ℝ) ^ (i + 1))⁻¹ :=
    inv_pos.mpr (pow_pos hrReal _)
  have hle (i : ℕ) :
      Real.ofDigitsTerm d i ≤
        Real.ofDigitsTerm (fun _ : ℕ => last) i := by
    have hi : (d i).val ≤ last.val := by
      have hb := (d i).isLt
      dsimp [last]
      omega
    have hiReal : ((d i).val : ℝ) ≤ (last.val : ℝ) := by
      exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right hiReal (hpow i).le
  have hstrict :
      Real.ofDigitsTerm d k <
        Real.ofDigitsTerm (fun _ : ℕ => last) k := by
    have hkReal : ((d k).val : ℝ) < (last.val : ℝ) := by
      have hkNat : (d k).val < last.val := by
        simpa only [last] using hk
      exact_mod_cast hkNat
    exact mul_lt_mul_of_pos_right hkReal (hpow k)
  have hsum :
      (∑' i : ℕ, Real.ofDigitsTerm d i) <
        ∑' i : ℕ, Real.ofDigitsTerm (fun _ => last) i :=
    Summable.tsum_lt_tsum hle hstrict
      Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  have hmax : Real.ofDigits (fun _ : ℕ => last) = 1 :=
    Real.ofDigits_const_last_eq_one' hrOne
  calc
    Real.ofDigits d = ∑' i : ℕ, Real.ofDigitsTerm d i := rfl
    _ < ∑' i : ℕ, Real.ofDigitsTerm (fun _ => last) i := hsum
    _ = 1 := hmax

private def wallDigitPrefix (r : ℕ) (d : ℕ → Fin r) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((d i).val * r ^ (n - (i + 1)))

private theorem wallDigitPrefix_succ (r : ℕ) (d : ℕ → Fin r) (n : ℕ) :
    wallDigitPrefix r d (n + 1) =
      r * wallDigitPrefix r d n + (d n).val := by
  classical
  have hmain :
      (∑ i ∈ Finset.range n,
        ((d i).val * r ^ ((n + 1) - (i + 1)))) =
        r * (∑ i ∈ Finset.range n,
          ((d i).val * r ^ (n - (i + 1)))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hii : i < n := Finset.mem_range.mp hi
    have he : (n + 1) - (i + 1) = (n - (i + 1)) + 1 := by omega
    rw [he, pow_succ]
    ring
  unfold wallDigitPrefix
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [hmain]

private theorem wallOfDigits_scaled_prefix
    (r : ℕ) (hr : 2 ≤ r) (d : ℕ → Fin r) (n : ℕ) :
    (r : ℝ) ^ n * (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) =
      (wallDigitPrefix r d n : ℝ) := by
  have hrReal : (r : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    exact ne_of_gt h
  rw [Finset.mul_sum]
  change (∑ i ∈ Finset.range n,
      ((r : ℝ) ^ n * Real.ofDigitsTerm d i)) =
    ((∑ i ∈ Finset.range n,
      ((d i).val * r ^ (n - (i + 1)))) : ℕ)
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hie : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  have hpow :
      (r : ℝ) ^ (n - (i + 1)) =
        (r : ℝ) ^ n * ((r : ℝ) ^ (i + 1))⁻¹ :=
    pow_sub₀ (r : ℝ) hrReal hie
  change
    (r : ℝ) ^ n *
        (((d i).val : ℝ) * ((r : ℝ) ^ (i + 1))⁻¹) =
      (((d i).val * r ^ (n - (i + 1)) : ℕ) : ℝ)
  push_cast
  rw [hpow]
  ring

private theorem wallOfDigits_shift_lt_one
    (r : ℕ) (hr : 2 ≤ r) (d : ℕ → Fin r)
    (hnotlast : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (d j).val < r - 1)
    (n : ℕ) :
    Real.ofDigits (fun i => d (i + n)) < 1 := by
  obtain ⟨j, hj, hd⟩ := hnotlast n
  let q := j - n
  have hq : q + n = j := Nat.sub_add_cancel hj
  have hnonmaxShift : ((fun i => d (i + n)) q).val < r - 1 := by
    change (d (q + n)).val < r - 1
    rw [hq]
    exact hd
  exact wallOfDigits_lt_one_of_nonmax r hr _ q hnonmaxShift

private theorem wallOfDigits_scaled_floor
    (r : ℕ) (hr : 2 ≤ r) (d : ℕ → Fin r)
    (hnotlast : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (d j).val < r - 1)
    (n : ℕ) :
    Nat.floor ((r : ℝ) ^ n * Real.ofDigits d) =
      wallDigitPrefix r d n := by
  have hrReal : (r : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    exact ne_of_gt h
  have hnonneg : 0 ≤ Real.ofDigits (fun i => d (i + n)) :=
    Real.ofDigits_nonneg _
  have hlt : Real.ofDigits (fun i => d (i + n)) < 1 :=
    wallOfDigits_shift_lt_one r hr d hnotlast n
  have hscale :
      (r : ℝ) ^ n * Real.ofDigits d =
        (wallDigitPrefix r d n : ℝ) +
          Real.ofDigits (fun i => d (i + n)) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits d n, mul_add,
      wallOfDigits_scaled_prefix r hr d n, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hrReal), one_mul]
  have hnonnegReal : 0 ≤ (r : ℝ) ^ n * Real.ofDigits d := by
    rw [hscale]
    exact add_nonneg (Nat.cast_nonneg _) hnonneg
  apply (Nat.floor_eq_iff hnonnegReal).mpr
  rw [hscale]
  exact ⟨le_add_of_nonneg_right hnonneg,
    add_lt_add_of_le_of_lt le_rfl hlt⟩

/-- A radix series with arbitrarily late nonmaximal digits has exactly
its specified canonical digits, including at rational endpoints.
Wall (1949), Section 3, Theorem 7, positional realization. -/
theorem wallDigitsReal_digit
    (r : ℕ) (hr : 2 ≤ r) (d : ℕ → Fin r)
    (hnotlast : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (d j).val < r - 1)
    (q : ℕ) :
    wallDigit r hr (wallDigitsReal r hr d) q = d q := by
  apply Fin.ext
  obtain ⟨j, _hj, hd⟩ := hnotlast 0
  have hbound : 0 ≤ Real.ofDigits d ∧ Real.ofDigits d < 1 :=
    ⟨Real.ofDigits_nonneg _,
      wallOfDigits_lt_one_of_nonmax r hr d j hd⟩
  have hfract : Int.fract (Real.ofDigits d) = Real.ofDigits d :=
    Int.fract_eq_self.mpr hbound
  change Nat.floor ((r : ℝ) ^ (q + 1) *
      Int.fract (Real.ofDigits d)) % r = (d q).val
  rw [hfract, wallOfDigits_scaled_floor r hr d hnotlast (q + 1),
    wallDigitPrefix_succ, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (d q).isLt]

/-- Digit extraction along a zero-based arithmetic progression, interpreted
as a convergent positional series.
Wall (1949), Section 3, Theorem 7. -/
def wallEveryKthDigitReal (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (s k : ℕ) : ℝ :=
  wallDigitsReal r hr (fun j => wallDigit r hr x (s + k * j))

/-- The full input word observed in a radix block of length K.
Wall (1949), Section 3, Theorem 7, grouped observations. -/
def wallSuperblockCount (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A K : ℕ) (v : Fin K → Fin r) (Q : ℕ) : ℕ := by
  classical
  exact ((Finset.range Q).filter (fun t =>
    ∀ i : Fin K, wallDigit r hr x (A + K * t + i.val) = v i)).card

private def wallRetainPlace (k L : ℕ) (hk : 0 < k) (i : Fin L) :
    Fin (k * L) :=
  ⟨k * i.val, Nat.mul_lt_mul_of_pos_left i.isLt hk⟩

/-- All full blocks agreeing with a prescribed word at the selected
coordinates.
Wall (1949), Section 3, Theorem 7, filler decomposition. -/
def wallFillerWords (r k L : ℕ) (hk : 0 < k)
    (w : Fin L → Fin r) : Finset (Fin (k * L) → Fin r) := by
  classical
  exact Finset.univ.filter (fun v =>
    ∀ i : Fin L, v (wallRetainPlace k L hk i) = w i)

/-- Count Q aligned observations of an output word projected from
arithmetic-progression positions in source blocks.
Wall (1949), Section 3, Theorem 7. -/
def wallProjectedCount (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A k L : ℕ) (w : Fin L → Fin r) (Q : ℕ) : ℕ := by
  classical
  exact ((Finset.range Q).filter (fun t =>
    ∀ i : Fin L,
      wallDigit r hr x (A + k * (L * t + i.val)) = w i)).card

/-- A projected aligned count is exactly the sum of the counts
of all compatible full source superblocks, at any source offset.
Wall (1949), Section 3, Theorem 7, finite projection identity. -/
private theorem wallProjectedCount_eq_superblock_sum
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A k L : ℕ) (hk : 0 < k)
    (w : Fin L → Fin r) (Q : ℕ) :
    wallProjectedCount r hr x A k L w Q =
      ∑ v ∈ wallFillerWords r k L hk w,
        wallSuperblockCount r hr x A (k * L) v Q := by
  classical
  unfold wallProjectedCount wallSuperblockCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _ht
  let full : Fin (k * L) → Fin r :=
    fun j => wallDigit r hr x (A + (k * L) * t + j.val)
  have hpoint (i : Fin L) :
      wallDigit r hr x (A + k * (L * t + i.val)) =
        full (wallRetainPlace k L hk i) := by
    have hidx : A + k * (L * t + i.val) =
        A + (k * L) * t + k * i.val := by ring
    exact congrArg (wallDigit r hr x) hidx
  have hpred :
      (∀ i : Fin L,
        wallDigit r hr x (A + k * (L * t + i.val)) = w i) ↔
      full ∈ wallFillerWords r k L hk w := by
    simp only [wallFillerWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h i
      exact (hpoint i).symm.trans (h i)
    · intro h i
      exact (hpoint i).trans (h i)
  have hmatch (v : Fin (k * L) → Fin r) :
      (∀ j : Fin (k * L),
        wallDigit r hr x (A + (k * L) * t + j.val) = v j) ↔
        v = full := by
    constructor
    · intro h
      funext j
      exact (h j).symm
    · intro h j
      rw [h]
  calc
    (if ∀ i : Fin L,
        wallDigit r hr x (A + k * (L * t + i.val)) = w i
      then (1 : ℕ) else 0) =
        (if full ∈ wallFillerWords r k L hk w then (1 : ℕ) else 0) :=
      if_congr hpred rfl rfl
    _ = ∑ v ∈ wallFillerWords r k L hk w,
          if v = full then (1 : ℕ) else 0 := by
      rw [Finset.sum_ite_eq']
    _ = ∑ v ∈ wallFillerWords r k L hk w,
          if ∀ j : Fin (k * L),
            wallDigit r hr x (A + (k * L) * t + j.val) = v j
          then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      exact if_congr (hmatch v).symm rfl rfl


/-- The number of occurrences of a word at all output starts, where
each output digit is selected from a fixed source arithmetic progression.
Wall (1949), Section 3, Theorem 7. -/
def wallEveryKthStartCount (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (s k L : ℕ) (w : Fin L → Fin r) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j =>
    ∀ i : Fin L,
      wallDigit r hr x (s + k * (j + i.val)) = w i)).card

private theorem wallSum_range_split_mod
    (g : ℕ → ℕ) (L N : ℕ) :
    (∑ j ∈ Finset.range N, g j) =
      (∑ t ∈ Finset.range L, ∑ h ∈ Finset.range (N / L),
        g (L * h + t)) +
      (∑ t ∈ Finset.range (N % L),
        g (L * (N / L) + t)) := by
  have hN : N = (N / L) * L + N % L := by
    calc
      N = N % L + L * (N / L) := (Nat.mod_add_div N L).symm
      _ = (N / L) * L + N % L := by ac_rfl
  have hfull :
      (∑ j ∈ Finset.range ((N / L) * L), g j) =
        ∑ t ∈ Finset.range L, ∑ h ∈ Finset.range (N / L),
          g (L * h + t) := by
    calc
      _ = ∑ h ∈ Finset.range (N / L),
            ∑ t ∈ Finset.range L, g (h * L + t) :=
        Agafonov.sum_range_mul_eq_blocks g (N / L) L
      _ = ∑ t ∈ Finset.range L,
            ∑ h ∈ Finset.range (N / L), g (L * h + t) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro h _
        rw [Nat.mul_comm h L]
  calc
    (∑ j ∈ Finset.range N, g j) =
        (∑ j ∈ Finset.range ((N / L) * L), g j) +
          (∑ t ∈ Finset.range (N % L),
            g ((N / L) * L + t)) := by
      conv_lhs => rw [hN]
      rw [Finset.sum_range_add]
    _ = (∑ t ∈ Finset.range L, ∑ h ∈ Finset.range (N / L),
          g (L * h + t)) +
        (∑ t ∈ Finset.range (N % L),
          g (L * (N / L) + t)) := by
      rw [hfull, Nat.mul_comm (N / L) L]

/-- The exact all-start projected count is the sum of all compatible
full source blocks in each output-start phase, plus at most L-1
remaining starts. No independence hypothesis is used.
Wall (1949), Section 3, Theorem 7, projected finite counts. -/
theorem wallEveryKthDigit_projectedCounts
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k L N : ℕ) (hk : 0 < k) (_hL : 0 < L)
    (w : Fin L → Fin r) :
    wallEveryKthStartCount r hr x s k L w N =
      (∑ t ∈ Finset.range L,
        ∑ v ∈ wallFillerWords r k L hk w,
          wallSuperblockCount r hr x (s + k * t) (k * L) v (N / L)) +
      (∑ t ∈ Finset.range (N % L),
        if ∀ i : Fin L,
          wallDigit r hr x (s + k * (L * (N / L) + t + i.val)) = w i
        then 1 else 0) := by
  classical
  let g : ℕ → ℕ := fun j =>
    if ∀ i : Fin L,
      wallDigit r hr x (s + k * (j + i.val)) = w i
    then 1 else 0
  have hcount :
      wallEveryKthStartCount r hr x s k L w N =
        ∑ j ∈ Finset.range N, g j := by
    unfold wallEveryKthStartCount
    simp only [Finset.card_filter, g]
  rw [hcount, wallSum_range_split_mod g L N]
  have htail :
      (∑ t ∈ Finset.range (N % L), g (L * (N / L) + t)) =
        (∑ t ∈ Finset.range (N % L),
          if ∀ i : Fin L,
            wallDigit r hr x (s + k * (L * (N / L) + t + i.val)) = w i
          then 1 else 0) := rfl
  rw [htail]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have hphase :
      (∑ h ∈ Finset.range (N / L), g (L * h + t)) =
        wallProjectedCount r hr x (s + k * t) k L w (N / L) := by
    unfold wallProjectedCount
    simp only [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [g]
    apply if_congr
    · constructor
      · intro hp i
        have heq :
            s + k * (L * h + t + i.val) =
              (s + k * t) + k * (L * h + i.val) := by ring
        rw [← heq]
        exact hp i
      · intro hp i
        have heq :
            s + k * (L * h + t + i.val) =
              (s + k * t) + k * (L * h + i.val) := by ring
        rw [heq]
        exact hp i
    · rfl
    · rfl
  rw [hphase, wallProjectedCount_eq_superblock_sum r hr x
    (s + k * t) k L hk w (N / L)]

end

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallDigitsReal_digit
#print axioms Agafonov.Wall1949.wallEveryKthDigit_projectedCounts
