import Agafonov.Wall1949.WallClassTwo
import Agafonov.Wall1949.WallDigitExtraction
import Agafonov.UniformFrequency
import Agafonov.NivenBoundary
import Agafonov.WeightedNormality
import Agafonov.Normality
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic de Bruijn words and their prefix counts (Wall 1949, Section 5)

Toward the corrected form of D. D. Wall, *Normal numbers* (1949), Section 5:
the printed claim that concatenating the cycles `C_(n_i)` for any distinct
orders gives a Class II number fails for rapidly growing orders, and holds
under a growth condition. This module fixes the objects and proves the
counting steps that do not depend on the growth condition: cyclic de Bruijn
words (`IsCyclicDeBruijn`) and their wrapped windows, the exact count of full
windows and the presence of a zero digit, the boundary cost of moving averages
(`wallMovingMean_boundary`), the prefix bound from a first or second moment
of the moving average (`wallCyclic_prefix_bound_of_meanAbs`,
`wallCyclic_prefix_bound_of_secondMoment`), and the transfer from a normal
binary stream to a Class II real (`wallBinaryReal_classII_of_normal`).
The second-moment bound itself and the concatenation theorem are not here.
-/

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- Extend a finite binary period by reducing the position modulo
the prescribed length 2 ^ n. Wall (1949), Section 5. -/
def wallPeriodicCycle (n : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (t : ℕ) : Fin 2 :=
  c ⟨t % (2 ^ n), Nat.mod_lt _ (pow_pos (by decide) _)⟩

/-- The wrapped length-n word starting at a position of a binary
period of length 2 ^ n. Wall (1949), Section 5. -/
def wallCyclicWindow (n : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (t : Fin (2 ^ n)) : Fin n → Fin 2 :=
  fun j => wallPeriodicCycle n c (t.val + j.val)

/-- A binary de Bruijn cycle is a period of length 2 ^ n for which
each length-n binary word occurs at exactly one wrapped cyclic start.
Wall (1949), Section 5, cyclic-word characterization. -/
def IsCyclicDeBruijn (n : ℕ)
    (c : Fin (2 ^ n) → Fin 2) : Prop :=
  ∀ w : Fin n → Fin 2, ∃! t : Fin (2 ^ n),
    wallCyclicWindow n c t = w

/-- Adding a complete period leaves the periodic extension unchanged. -/
private theorem wallPeriodicCycle_add_period
    (n : ℕ) (c : Fin (2 ^ n) → Fin 2) (t : ℕ) :
    wallPeriodicCycle n c (t + 2 ^ n) =
      wallPeriodicCycle n c t := by
  simp [wallPeriodicCycle]

/-- The periodic extension agrees with the finite word at all
canonical period indices. -/
private theorem wallPeriodicCycle_at
    (n : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (t : Fin (2 ^ n)) :
    wallPeriodicCycle n c t.val = c t := by
  simp [wallPeriodicCycle, Nat.mod_eq_of_lt t.isLt]

/-- For each full length-n word, the finite set of its cyclic
occurrences has cardinality exactly one.
Wall (1949), Section 5, cyclic coverage. -/
theorem wallCyclic_fullWord_count
    (n : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c)
    (w : Fin n → Fin 2) :
    ((Finset.univ : Finset (Fin (2 ^ n))).filter
      (fun t => wallCyclicWindow n c t = w)).card = 1 := by
  classical
  obtain ⟨t, ht, hunique⟩ := hc w
  have hset :
      (Finset.univ : Finset (Fin (2 ^ n))).filter
        (fun s => wallCyclicWindow n c s = w) = {t} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · intro hs
      exact hunique s hs
    · intro hs
      rw [hs]
      exact ht
  rw [hset]
  simp

/-- A positive-order binary de Bruijn cycle contains both symbols,
irrespective of its rotation. -/
private theorem wallCyclic_has_digit
    (n : ℕ) (hn : 0 < n) (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c) (a : Fin 2) :
    ∃ t : Fin (2 ^ n), c t = a := by
  obtain ⟨t, ht, _⟩ := hc (fun _ => a)
  refine ⟨t, ?_⟩
  have hfirst := congrFun ht (⟨0, hn⟩ : Fin n)
  simpa [wallCyclicWindow, wallPeriodicCycle_at] using hfirst

/-- Every positive-order cyclic de Bruijn period contains a zero
digit; this is independent of the chosen cyclic rotation.
Wall (1949), Section 5, cyclic-word construction. -/
theorem wallCyclic_contains_zero
    (n : ℕ) (hn : 0 < n)
    (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c) :
    ∃ t : Fin (2 ^ n), c t = 0 :=
  wallCyclic_has_digit n hn c hc 0


/-- The zero-one indicator of a length-k word at a cyclic start. -/
noncomputable def wallCyclicIndicator
    (n k : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (t : ℕ) : ℝ :=
  if ∀ j : Fin k,
      wallPeriodicCycle n c (t + j.val) = w j
  then 1 else 0

/-- Number of wrapped cyclic occurrences starting before L. -/
def wallCyclicPrefixCount
    (n k : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter
    (fun t => ∀ j : Fin k,
      wallPeriodicCycle n c (t + j.val) = w j)).card

private theorem wallCyclicIndicator_bounds
    (n k : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (t : ℕ) :
    0 ≤ wallCyclicIndicator n k c w t ∧
      wallCyclicIndicator n k c w t ≤ 1 := by
  unfold wallCyclicIndicator
  split_ifs <;> constructor <;> norm_num

private theorem wallCyclicPrefixCount_cast
    (n k : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (L : ℕ) :
    (wallCyclicPrefixCount n k c w L : ℝ) =
      ∑ t ∈ Finset.range L, wallCyclicIndicator n k c w t := by
  classical
  unfold wallCyclicPrefixCount
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∀ j : Fin k,
      wallPeriodicCycle n c (t + j.val) = w j
  · simp [wallCyclicIndicator, ht]
  · simp [wallCyclicIndicator, ht]

/-- Shifting a sum of bounded observations by j positions changes
its value by at most j. -/
private theorem wallSum_shift_bound
    (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1)
    (L j : ℕ) :
    |(∑ t ∈ Finset.range L, a (t + j)) -
        ∑ t ∈ Finset.range L, a t| ≤ (j : ℝ) := by
  have hleft := Finset.sum_range_add a j L
  have hright := Finset.sum_range_add a L j
  rw [Nat.add_comm j L] at hleft
  have hcomm :
      (∑ t ∈ Finset.range L, a (t + j)) =
        ∑ t ∈ Finset.range L, a (j + t) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.add_comm t j]
  have hidentity :
      (∑ t ∈ Finset.range L, a (t + j)) -
          (∑ t ∈ Finset.range L, a t) =
        (∑ h ∈ Finset.range j, a (L + h)) -
          (∑ h ∈ Finset.range j, a h) := by
    rw [hcomm]
    linarith [hleft, hright]
  have hlo (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1) :
      0 ≤ (∑ t ∈ Finset.range j, b t) ∧
        (∑ t ∈ Finset.range j, b t) ≤ (j : ℝ) := by
    constructor
    · exact Finset.sum_nonneg (fun t _ => (hb t).1)
    · calc
        _ ≤ ∑ _t ∈ Finset.range j, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => (hb t).2)
        _ = (j : ℝ) := by simp
  rw [hidentity]
  have hfirst := hlo a ha
  have hsecond := hlo (fun t => a (L + t))
    (fun t => ha (L + t))
  apply abs_le.mpr
  constructor <;> linarith

/-- Mean of q consecutive zero-one observations beginning at t. -/
noncomputable def wallMovingMean (a : ℕ → ℝ)
    (q t : ℕ) : ℝ :=
  (∑ j ∈ Finset.range q, a (t + j)) / (q : ℝ)

/-- Gauss' finite-sum identity in real arithmetic. -/
private theorem wallSum_range_id_real (q : ℕ) :
    (∑ j ∈ Finset.range q, (j : ℝ)) * 2 =
      (q : ℝ) * ((q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith [ih]

/-- The moving-average boundary term is exactly (q - 1) / 2.
It does not depend on the length of the observed prefix.
Wall (1949), Section 5, repaired moving-average argument. -/
theorem wallMovingMean_boundary
    (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1)
    (q L : ℕ) (hq : 0 < q) :
    |(∑ t ∈ Finset.range L, wallMovingMean a q t) -
        ∑ t ∈ Finset.range L, a t| ≤
      ((q : ℝ) - 1) / 2 := by
  let D : ℕ → ℝ := fun j =>
    (∑ t ∈ Finset.range L, a (t + j)) -
      (∑ t ∈ Finset.range L, a t)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hsumD :
      (∑ j ∈ Finset.range q, D j) =
        (∑ j ∈ Finset.range q,
          ∑ t ∈ Finset.range L, a (t + j)) -
          (q : ℝ) * (∑ t ∈ Finset.range L, a t) := by
    dsimp only [D]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomm :
      (∑ t ∈ Finset.range L, wallMovingMean a q t) =
        (∑ j ∈ Finset.range q,
          ∑ t ∈ Finset.range L, a (t + j)) / (q : ℝ) := by
    simp only [wallMovingMean, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdiff :
      (∑ t ∈ Finset.range L, wallMovingMean a q t) -
        (∑ t ∈ Finset.range L, a t) =
      (∑ j ∈ Finset.range q, D j) / (q : ℝ) := by
    rw [hcomm, hsumD]
    field_simp [hqne]
  have hD (j : ℕ) : |D j| ≤ (j : ℝ) :=
    wallSum_shift_bound a ha L j
  have hbound :
      |∑ j ∈ Finset.range q, D j| ≤
        ∑ j ∈ Finset.range q, (j : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range q, |D j| :=
        Finset.abs_sum_le_sum_abs D (Finset.range q)
      _ ≤ ∑ j ∈ Finset.range q, (j : ℝ) :=
        Finset.sum_le_sum (fun j _ => hD j)
  have hformula :
      (∑ j ∈ Finset.range q, (j : ℝ)) / (q : ℝ) =
        ((q : ℝ) - 1) / 2 := by
    apply (div_eq_iff hqne).mpr
    nlinarith [wallSum_range_id_real q]
  calc
    _ = |∑ j ∈ Finset.range q, D j| / (q : ℝ) := by
      rw [hdiff, abs_div, abs_of_pos hqR]
    _ ≤ (∑ j ∈ Finset.range q, (j : ℝ)) / (q : ℝ) :=
      div_le_div_of_nonneg_right hbound hqR.le
    _ = ((q : ℝ) - 1) / 2 := hformula

/-- A full-period L1 bound for moving means implies an estimate
at every initial cyclic segment. This is the deterministic part of
the corrected de Bruijn concatenation proof.
Wall (1949), Section 5, repaired concatenation claim. -/
theorem wallCyclic_prefix_bound_of_meanAbs
    (n k L : ℕ) (hL : L ≤ 2 ^ n)
    (c : Fin (2 ^ n) → Fin 2)
    (w : Fin k → Fin 2) (ε : ℝ)
    (hmean :
      (∑ t ∈ Finset.range (2 ^ n),
        |wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹|) ≤
          ((2 ^ n : ℕ) : ℝ) * ε) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        ((L : ℝ) / (2 : ℝ) ^ k)| ≤
      ((2 ^ n : ℕ) : ℝ) * ε +
        ((n - k : ℕ) : ℝ) / 2 := by
  let M := 2 ^ n
  let q := n - k + 1
  let a := wallCyclicIndicator n k c w
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let U : ℕ → ℝ := wallMovingMean a q
  have hq : 0 < q := by dsimp [q]; omega
  have ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1 :=
    wallCyclicIndicator_bounds n k c w
  have hbound :
      |(∑ t ∈ Finset.range L, U t) -
          (∑ t ∈ Finset.range L, a t)| ≤
        ((q : ℝ) - 1) / 2 :=
    wallMovingMean_boundary a ha q L hq
  have hdiff :
      (∑ t ∈ Finset.range L, U t) -
          p * (L : ℝ) =
        ∑ t ∈ Finset.range L, (U t - p) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsubset :
      (∑ t ∈ Finset.range L, |U t - p|) ≤
        ∑ t ∈ Finset.range M, |U t - p| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hL)
      (fun t _ _ => abs_nonneg (U t - p))
  have hmeanFull :
      (∑ t ∈ Finset.range M, |U t - p|) ≤
        (M : ℝ) * ε := hmean
  have hphase :
      |(∑ t ∈ Finset.range L, U t) - p * (L : ℝ)| ≤
        (M : ℝ) * ε := by
    rw [hdiff]
    calc
      _ ≤ ∑ t ∈ Finset.range L, |U t - p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range M, |U t - p| := hsubset
      _ ≤ (M : ℝ) * ε := hmeanFull
  have hcounts := wallCyclicPrefixCount_cast n k c w L
  have hqreal : ((q : ℝ) - 1) / 2 =
      ((n - k : ℕ) : ℝ) / 2 := by
    dsimp [q]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hsplit :
      (wallCyclicPrefixCount n k c w L : ℝ) -
          ((L : ℝ) / (2 : ℝ) ^ k) =
        ((∑ t ∈ Finset.range L, a t) -
          (∑ t ∈ Finset.range L, U t)) +
          ((∑ t ∈ Finset.range L, U t) -
            p * (L : ℝ)) := by
    rw [hcounts]
    dsimp [p]
    rw [div_eq_mul_inv]
    ring
  rw [hsplit]
  calc
    _ ≤
        |(∑ t ∈ Finset.range L, a t) -
          (∑ t ∈ Finset.range L, U t)| +
        |(∑ t ∈ Finset.range L, U t) -
          p * (L : ℝ)| := abs_add_le _ _
    _ ≤ ((q : ℝ) - 1) / 2 + (M : ℝ) * ε := by
      apply add_le_add
      · calc
          _ = |(∑ t ∈ Finset.range L, U t) -
              (∑ t ∈ Finset.range L, a t)| := abs_sub_comm _ _
          _ ≤ ((q : ℝ) - 1) / 2 := hbound
      · exact hphase
    _ = (M : ℝ) * ε + ((n - k : ℕ) : ℝ) / 2 := by
      rw [hqreal]
      ring

/-- The finite Cauchy-Schwarz inequality converts a uniform
mean-square premise into the square-root cyclic prefix estimate.
The remaining de Bruijn-specific obligation is that premise:
the overlap covariance computation for uniform length-n words.
Wall (1949), Section 5, repaired concatenation argument. -/
theorem wallCyclic_prefix_bound_of_secondMoment
    (n k L : ℕ) (_hk : 0 < k) (_hkn : k ≤ n)
    (hL : L ≤ 2 ^ n)
    (c : Fin (2 ^ n) → Fin 2) (w : Fin k → Fin 2)
    (hsecond :
      (∑ t ∈ Finset.range (2 ^ n),
        (wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹) ^ 2) ≤
        ((2 ^ n : ℕ) : ℝ) *
          ((((2 * k - 1 : ℕ) : ℝ) /
            ((n - k + 1 : ℕ) : ℝ)))) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        ((L : ℝ) / (2 : ℝ) ^ k)| ≤
      ((2 ^ n : ℕ) : ℝ) *
        Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((n - k + 1 : ℕ) : ℝ)) +
        ((n - k : ℕ) : ℝ) / 2 := by
  let M := 2 ^ n
  let q := n - k + 1
  let a := wallCyclicIndicator n k c w
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let β : ℝ := (((2 * k - 1 : ℕ) : ℝ) / (q : ℝ))
  let V : ℕ → ℝ := fun t => wallMovingMean a q t - p
  have hq : 0 < q := by dsimp [q]; omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hβ : 0 ≤ β := by
    dsimp [β]
    exact div_nonneg (Nat.cast_nonneg _) hqR.le
  have hsecond' :
      (∑ t ∈ Finset.range M, (V t) ^ 2) ≤
        (M : ℝ) * β := hsecond
  have hcs :
      (∑ t ∈ Finset.range M, |V t|) ^ 2 ≤
        (M : ℝ) * ∑ t ∈ Finset.range M, (V t) ^ 2 := by
    simpa only [Finset.card_range, sq_abs] using
      (sq_sum_le_card_mul_sum_sq
        (s := Finset.range M) (f := fun t : ℕ => |V t|))
  have hsquared :
      (∑ t ∈ Finset.range M, |V t|) ^ 2 ≤
        ((M : ℝ) * Real.sqrt β) ^ 2 := by
    calc
      _ ≤ (M : ℝ) * ∑ t ∈ Finset.range M, (V t) ^ 2 := hcs
      _ ≤ (M : ℝ) * ((M : ℝ) * β) :=
        mul_le_mul_of_nonneg_left hsecond' (Nat.cast_nonneg M)
      _ = ((M : ℝ) * Real.sqrt β) ^ 2 := by
        (rw [mul_pow, Real.sq_sqrt hβ]; ring)
  have hnonneg :
      0 ≤ (∑ t ∈ Finset.range M, |V t|) :=
    Finset.sum_nonneg (fun t _ => abs_nonneg (V t))
  have hbound : 0 ≤ (M : ℝ) * Real.sqrt β :=
    mul_nonneg (Nat.cast_nonneg M) (Real.sqrt_nonneg β)
  have hmean :
      (∑ t ∈ Finset.range M, |V t|) ≤
        (M : ℝ) * Real.sqrt β := by
    nlinarith [hsquared]
  exact wallCyclic_prefix_bound_of_meanAbs n k L hL c w
    (Real.sqrt β) hmean

/-- Every normal binary digit stream contains zero arbitrarily far
to the right, so it is not an eventually all-ones representation. -/
private theorem wallNormal_late_zero
    (d : ℕ → Fin 2) (hd : Agafonov.IsNormal d) :
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ d j = 0 := by
  intro N
  let law := LetterDistribution.uniform 2 (by decide : 0 < 2)
  have hnormal : IsWeightedNormal law d :=
    (isWeightedNormal_uniform_iff (by decide : 0 < 2) d).mpr hd
  have htail : IsWeightedNormal law (fun j => d (N + j)) :=
    (isWeightedNormal_shift_iff law d N).mpr hnormal
  have hshift : Agafonov.IsNormal (fun j => d (N + j)) :=
    (isWeightedNormal_uniform_iff (by decide : 0 < 2) _).mp htail
  obtain ⟨j, hj⟩ := hshift.block_occurs [(0 : Fin 2)]
  have heq : d (N + j) = (0 : Fin 2) := by
    simpa [Agafonov.prefixList] using hj
  exact ⟨N + j, Nat.le_add_right N j, heq⟩

/-- Any normal binary stream defines a Class-II real by its
positional series. In a concatenation proof this is the final
transfer after symbolic normality has been established.
Wall (1949), Section 5, corrected concatenation conclusion. -/
theorem wallBinaryReal_classII_of_normal
    (d : ℕ → Fin 2) (hd : Agafonov.IsNormal d) :
    WallClassII 2 (by decide) (wallDigitsReal 2 (by decide) d) := by
  have hnotlast :
      ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (d j).val < 2 - 1 := by
    intro N
    obtain ⟨j, hj, hz⟩ := wallNormal_late_zero d hd N
    refine ⟨j, hj, ?_⟩
    simp [hz]
  have heq :
      wallDigit 2 (by decide) (wallDigitsReal 2 (by decide) d) = d := by
    funext j
    exact wallDigitsReal_digit 2 (by decide) d hnotlast j
  apply (wallClassII_iff_isNormal 2 (by decide) _).mpr
  rw [heq]
  exact hd

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallCyclic_contains_zero
#print axioms Agafonov.Wall1949.wallCyclic_fullWord_count
#print axioms Agafonov.Wall1949.wallMovingMean_boundary
#print axioms Agafonov.Wall1949.wallCyclic_prefix_bound_of_meanAbs
#print axioms Agafonov.Wall1949.wallCyclic_prefix_bound_of_secondMoment
#print axioms Agafonov.Wall1949.wallBinaryReal_classII_of_normal
