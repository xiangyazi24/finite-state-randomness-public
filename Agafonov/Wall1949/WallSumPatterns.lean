import Agafonov.Wall1949.WallDigitExtraction
import Agafonov.Wall1949.WallClassTwoDivision
import Agafonov.Wall1949.WallTranslationMetric
import Agafonov.WeightedNormalAlmostSure
import Agafonov.Normality
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wall 1949, end of Section 3: the six sum patterns

D. D. Wall, *Normal numbers* (1949), end of Section 3: writing `τ` for a
Class II number and `β` for a number outside Class II, each of
`τ + τ = τ`, `τ + τ = β`, `τ + β = τ`, `τ + β = β`, `β + β = τ`, `β + β = β`
occurs, for every radix `r ≥ 2` (`wallSum_normal_normal_normal` through
`wallSum_abnormal_abnormal_abnormal`). The closure facts used are nonzero
integer multiples, negation and integer translation of Class II numbers;
no rational is in Class II (`wallClassII_rat_not`). The pattern `β + β = τ`
comes from the stronger `wallClassII_two_nonClassII_sum`: every Class II real
is a sum of two reals outside Class II, by a carry-free digit split (the digit
`1` moved to one summand for `r ≥ 3`; for `r = 2`, which Wall leaves to "a
similar suitable construction", each digit `1` goes to the summand chosen by
the next digit, so both summands have digit-`1` frequency `1/4`).
-/

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- Normality is invariant under deletion of a fixed finite prefix. -/
private theorem wallNormal_shift {r : ℕ} (hr : 0 < r)
    (d : ℕ → Fin r) (hd : Agafonov.IsNormal d)
    (s : ℕ) : Agafonov.IsNormal (fun j => d (s + j)) := by
  let law := LetterDistribution.uniform r hr
  have hw : IsWeightedNormal law d :=
    (isWeightedNormal_uniform_iff hr d).mpr hd
  have hs : IsWeightedNormal law (fun j => d (s + j)) :=
    (isWeightedNormal_shift_iff law d s).mpr hw
  exact (isWeightedNormal_uniform_iff hr _).mp hs

/-- A normal radix stream contains zeros arbitrarily far to the right.
Wall (1949), Section 3, proof of the six sum patterns. -/
private theorem wallNormalDigits_late_zero (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r) (hd : Agafonov.IsNormal d) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (d n).val = 0 := by
  intro N
  let z : Fin r := ⟨0, by omega⟩
  have hshift := wallNormal_shift (by omega : 0 < r) d hd N
  obtain ⟨j, hj⟩ := hshift.block_occurs [z]
  have hz : d (N + j) = z := by
    simpa [Agafonov.prefixList] using hj
  exact ⟨N + j, Nat.le_add_right _ _, congrArg Fin.val hz⟩

/-- Each integer radix admits a Class-II real, obtained by interpreting
an existing normal digit stream as a positional real.
Wall (1949), Section 3, sum-pattern existence. -/
theorem wallClassII_exists (r : ℕ) (hr : 2 ≤ r) :
    ∃ x : ℝ, WallClassII r hr x := by
  obtain ⟨d, hd⟩ := Agafonov.exists_isNormal (by omega : 0 < r)
  have hnotlast :
      ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (d j).val < r - 1 := by
    intro N
    obtain ⟨j, hj, hz⟩ := wallNormalDigits_late_zero r hr d hd N
    refine ⟨j, hj, ?_⟩
    omega
  refine ⟨wallDigitsReal r hr d, ?_⟩
  apply (wallClassII_iff_isNormal r hr _).mpr
  have hdigits : wallDigit r hr (wallDigitsReal r hr d) = d := by
    funext j
    exact wallDigitsReal_digit r hr d hnotlast j
  rw [hdigits]
  exact hd

/-- Every nonzero integer multiplier preserves Class II.
Wall (1949), Section 3, sum-pattern discussion. -/
theorem wallClassII_int_mul (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (hx : WallClassII r hr x)
    (k : ℤ) (hk : k ≠ 0) :
    WallClassII r hr ((k : ℝ) * x) := by
  change WallUD (fun j : ℕ =>
    ((k : ℝ) * x) * (r : ℝ) ^ j)
  simpa only [mul_assoc] using
    (wallUD_int_mul (fun j : ℕ => x * (r : ℝ) ^ j) hx k hk)

/-- Class II and its complement are both stable under negation.
Wall (1949), Section 3, sum-pattern reductions. -/
theorem wallClassII_neg_iff (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) : WallClassII r hr (-x) ↔ WallClassII r hr x := by
  constructor
  · intro hx
    have h := wallClassII_int_mul r hr (-x) hx (-1) (by norm_num)
    simpa using h
  · intro hx
    have h := wallClassII_int_mul r hr x hx (-1) (by norm_num)
    simpa using h

/-- Adding an integer does not change Class-II membership.
Wall (1949), Section 3, sum-pattern reductions. -/
theorem wallClassII_add_int_iff (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (k : ℤ) :
    WallClassII r hr (x + (k : ℝ)) ↔ WallClassII r hr x :=
  wallUD_add_integer_for_integer_base r x k

/-- An integer-valued orbit cannot be Wall-uniformly distributed,
because its closed CDF at zero is identically one. -/
private theorem wallUD_integer_values_false (f : ℕ → ℤ) :
    ¬ WallUD (fun j : ℕ => (f j : ℝ)) := by
  intro hf
  have hz : Tendsto
      (fun N : ℕ =>
        (wallCDFCount (fun j : ℕ => (f j : ℝ)) N 0 : ℝ) / (N : ℝ))
      atTop (𝓝 (0 : ℝ)) := hf 0 le_rfl (by norm_num)
  have hcount (N : ℕ) :
      wallCDFCount (fun j : ℕ => (f j : ℝ)) N 0 = N := by
    simp [wallCDFCount]
  simp_rw [hcount] at hz
  have hone :
      Tendsto (fun N : ℕ => (N : ℝ) / (N : ℝ))
        atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simp [Nat.ne_of_gt hN]
  have hbad : (1 : ℝ) = 0 := tendsto_nhds_unique hone hz
  norm_num at hbad

/-- No rational number belongs to Class II, in any integer radix.
Wall (1949), Section 3, sum-pattern discussion. -/
theorem wallClassII_rat_not (r : ℕ) (hr : 2 ≤ r)
    (q : ℚ) : ¬ WallClassII r hr (q : ℝ) := by
  intro hq
  have hdenZ : (q.den : ℤ) ≠ 0 := by
    exact_mod_cast Rat.den_nz q
  have hdenR : (q.den : ℝ) ≠ 0 := by
    exact_mod_cast Rat.den_nz q
  have hcoef : ((q.den : ℤ) : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    simp only [Int.cast_natCast]
    field_simp [hdenR]
  have hscaled :
      WallUD (fun j : ℕ =>
        ((q.den : ℤ) : ℝ) * ((q : ℝ) * (r : ℝ) ^ j)) :=
    wallUD_int_mul (fun j : ℕ => (q : ℝ) * (r : ℝ) ^ j)
      hq (q.den : ℤ) hdenZ
  have hfun :
      (fun j : ℕ =>
        ((q.den : ℤ) : ℝ) * ((q : ℝ) * (r : ℝ) ^ j)) =
      (fun j : ℕ =>
        ((q.num * ((r ^ j : ℕ) : ℤ) : ℤ) : ℝ)) := by
    funext j
    calc
      ((q.den : ℤ) : ℝ) * ((q : ℝ) * (r : ℝ) ^ j) =
          (((q.den : ℤ) : ℝ) * (q : ℝ)) * (r : ℝ) ^ j := by ring
      _ = (q.num : ℝ) * (r : ℝ) ^ j := by rw [hcoef]
      _ = ((q.num * ((r ^ j : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
  rw [hfun] at hscaled
  exact wallUD_integer_values_false
    (fun j : ℕ => q.num * ((r ^ j : ℕ) : ℤ)) hscaled

/-- Digitwise sums without carries yield sums of positional reals.
Wall (1949), Section 3, last sum-pattern construction. -/
theorem wallDigitsReal_add_noCarry (r : ℕ) (hr : 2 ≤ r)
    (d e f : ℕ → Fin r)
    (hsplit : ∀ n, (e n).val + (f n).val = (d n).val) :
    wallDigitsReal r hr e + wallDigitsReal r hr f =
      wallDigitsReal r hr d := by
  change Real.ofDigits e + Real.ofDigits f = Real.ofDigits d
  unfold Real.ofDigits
  rw [← Summable.tsum_add
    (Real.summable_ofDigitsTerm (digits := e))
    (Real.summable_ofDigitsTerm (digits := f))]
  apply tsum_congr
  intro n
  change
    ((e n).val : ℝ) * ((r : ℝ) ^ (n + 1))⁻¹ +
      ((f n).val : ℝ) * ((r : ℝ) ^ (n + 1))⁻¹ =
        ((d n).val : ℝ) * ((r : ℝ) ^ (n + 1))⁻¹
  rw [← add_mul]
  have hs : ((e n).val : ℝ) + ((f n).val : ℝ) =
      ((d n).val : ℝ) := by exact_mod_cast hsplit n
  rw [hs]

/-- A normal stream has enough zero digits to ensure canonical
representations of both parts of any digitwise splitting. -/
private theorem wallSplit_nonmax {r : ℕ} (hr : 2 ≤ r)
    (d e f : ℕ → Fin r) (hd : Agafonov.IsNormal d)
    (hsplit : ∀ n, (e n).val + (f n).val = (d n).val) :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (e n).val < r - 1) ∧
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (f n).val < r - 1) := by
  have hz := wallNormalDigits_late_zero r hr d hd
  constructor
  · intro N
    obtain ⟨n, hn, hzero⟩ := hz N
    refine ⟨n, hn, ?_⟩
    have hs := hsplit n
    omega
  · intro N
    obtain ⟨n, hn, hzero⟩ := hz N
    refine ⟨n, hn, ?_⟩
    have hs := hsplit n
    omega

/-- If a canonical digit stream omits a symbol, its positional real
is not Class II, since a normal stream contains every symbol. -/
private theorem wallMissing_digit_not_classII (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r)
    (hnotlast : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (d j).val < r - 1)
    (a : Fin r) (hnever : ∀ n, d n ≠ a) :
    ¬ WallClassII r hr (wallDigitsReal r hr d) := by
  intro hclass
  have hd : Agafonov.IsNormal
      (wallDigit r hr (wallDigitsReal r hr d)) :=
    (wallClassII_iff_isNormal r hr _).mp hclass
  obtain ⟨j, hj⟩ := hd.block_occurs [a]
  have heq : wallDigit r hr (wallDigitsReal r hr d) j = a := by
    simpa [Agafonov.prefixList] using hj
  rw [wallDigitsReal_digit r hr d hnotlast j] at heq
  exact hnever j heq

/-- A normal stream in radix at least three splits into two streams
each omitting one digit, while retaining an exact no-carry sum. -/
private theorem wallSplit_ge_three (r : ℕ) (hr : 2 ≤ r)
    (hthree : 3 ≤ r) (d : ℕ → Fin r)
    (hd : Agafonov.IsNormal d) :
    ∃ e f : ℕ → Fin r,
      (∀ n, (e n).val + (f n).val = (d n).val) ∧
      ¬ WallClassII r hr (wallDigitsReal r hr e) ∧
      ¬ WallClassII r hr (wallDigitsReal r hr f) := by
  let one : Fin r := ⟨1, by omega⟩
  let last : Fin r := ⟨r - 1, by omega⟩
  let e : ℕ → Fin r := fun n =>
    if (d n).val = 1 then one else ⟨0, by omega⟩
  have he_val (n : ℕ) :
      (e n).val = if (d n).val = 1 then 1 else 0 := by
    dsimp only [e]
    split_ifs <;> rfl
  have he_le (n : ℕ) : (e n).val ≤ (d n).val := by
    rw [he_val n]
    split_ifs <;> omega
  let f : ℕ → Fin r := fun n =>
    ⟨(d n).val - (e n).val, by
      have hlt := (d n).isLt
      omega⟩
  have hs (n : ℕ) :
      (e n).val + (f n).val = (d n).val := by
    change (e n).val + ((d n).val - (e n).val) = (d n).val
    have hle := he_le n
    omega
  obtain ⟨hneE, hneF⟩ := wallSplit_nonmax hr d e f hd hs
  have heSmall (n : ℕ) : (e n).val < r - 1 := by
    rw [he_val n]
    split_ifs <;> omega
  have hfNoOne (n : ℕ) : (f n).val ≠ 1 := by
    change (d n).val - (e n).val ≠ 1
    rw [he_val n]
    split_ifs <;> omega
  have heNever (n : ℕ) : e n ≠ last := by
    intro heq
    have hh := congrArg Fin.val heq
    exact (Nat.ne_of_lt (heSmall n)) hh
  have hfNever (n : ℕ) : f n ≠ one := by
    intro heq
    exact hfNoOne n (congrArg Fin.val heq)
  exact ⟨e, f, hs,
    wallMissing_digit_not_classII r hr e hneE last heNever,
    wallMissing_digit_not_classII r hr f hneF one hfNever⟩

/-- The first part of a binary split keeps the current one precisely
when the following binary digit is also one. -/
private def wallBinaryLeft (d : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if d (n + 1) = 1 then d n else 0

/-- The second part keeps the current one precisely when the next
binary digit is zero. -/
private def wallBinaryRight (d : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if d (n + 1) = 0 then d n else 0

/-- The binary split is carry-free at every position. -/
private theorem wallBinary_split (d : ℕ → Fin 2) (n : ℕ) :
    (wallBinaryLeft d n).val + (wallBinaryRight d n).val =
      (d n).val := by
  have hnext : (d (n + 1)).val < 2 := (d (n + 1)).isLt
  by_cases hz : d (n + 1) = 0
  · simp [wallBinaryLeft, wallBinaryRight, hz]
  · have hone : d (n + 1) = (1 : Fin 2) := by
      apply Fin.ext
      have hnonzero : (d (n + 1)).val ≠ 0 := by
        intro h
        exact hz (Fin.ext h)
      omega
    simp [wallBinaryLeft, wallBinaryRight, hone]

/-- The indicator for a binary left-split one is the indicator of
the length-two input word 11, with the same sliding start index. -/
private theorem wallBinaryLeft_count (d : ℕ → Fin 2) (N : ℕ) :
    Agafonov.blockCount (wallBinaryLeft d) [1] N =
      Agafonov.blockCount d [1, 1] N := by
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro j _
  have hpoint :
      wallBinaryLeft d j = (1 : Fin 2) ↔
        d j = (1 : Fin 2) ∧ d (j + 1) = (1 : Fin 2) := by
    by_cases hnext : d (j + 1) = (1 : Fin 2)
    · simp [wallBinaryLeft, hnext]
    · simp [wallBinaryLeft, hnext]
  simpa [Agafonov.prefixList] using hpoint

/-- The indicator for a binary right-split one is the indicator
of the length-two input word 10. -/
private theorem wallBinaryRight_count (d : ℕ → Fin 2) (N : ℕ) :
    Agafonov.blockCount (wallBinaryRight d) [1] N =
      Agafonov.blockCount d [1, 0] N := by
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro j _
  have hpoint :
      wallBinaryRight d j = (1 : Fin 2) ↔
        d j = (1 : Fin 2) ∧ d (j + 1) = (0 : Fin 2) := by
    by_cases hnext : d (j + 1) = (0 : Fin 2)
    · simp [wallBinaryRight, hnext]
    · simp [wallBinaryRight, hnext]
  simpa [Agafonov.prefixList] using hpoint

/-- Normality gives frequency one quarter of each binary length-two
word, rather than the one-half frequency required for a normal digit. -/
private theorem wallBinary_pair_frequency
    (d : ℕ → Fin 2) (hd : Agafonov.IsNormal d)
    (a : Fin 2) :
    Tendsto (fun N : ℕ =>
      (Agafonov.blockCount d [1, a] N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hw := ((Agafonov.isNormal_iff_all_word_frequencies
    (by decide : 0 < 2) d).mp hd) 2
    (fun j : Fin 2 => if j.val = 0 then (1 : Fin 2) else a)
  have hword :
      List.ofFn (fun j : Fin 2 =>
        if j.val = 0 then (1 : Fin 2) else a) = [1, a] := by
    simp [List.ofFn_succ, List.ofFn_zero]
  have hlimit : ((((2 : ℕ) : ℝ) ^ 2)⁻¹) = (1 / 4 : ℝ) := by
    norm_num
  simpa only [hword, hlimit] using hw

/-- In base two, the 11/10 split realizes a normal stream as the
carry-free sum of two non-Class-II reals.
Wall (1949), Section 3, final sum-pattern construction. -/
private theorem wallSplit_binary
    (d : ℕ → Fin 2) (hd : Agafonov.IsNormal d) :
    ∃ e f : ℕ → Fin 2,
      (∀ n, (e n).val + (f n).val = (d n).val) ∧
      ¬ WallClassII 2 (by decide) (wallDigitsReal 2 (by decide) e) ∧
      ¬ WallClassII 2 (by decide) (wallDigitsReal 2 (by decide) f) := by
  let e := wallBinaryLeft d
  let f := wallBinaryRight d
  have hs (n : ℕ) : (e n).val + (f n).val = (d n).val :=
    wallBinary_split d n
  obtain ⟨hneE, hneF⟩ :=
    wallSplit_nonmax (by decide : 2 ≤ 2) d e f hd hs
  have hleft : ¬ WallClassII 2 (by decide)
      (wallDigitsReal 2 (by decide) e) := by
    intro he
    have hfreq := wallClassII_implies_classI 2 (by decide)
      (wallDigitsReal 2 (by decide) e) he (1 : Fin 2)
    have heq : wallDigit 2 (by decide) (wallDigitsReal 2 (by decide) e) = e := by
      funext n
      exact wallDigitsReal_digit 2 (by decide) e hneE n
    have hf : Tendsto (fun N : ℕ =>
        (Agafonov.blockCount d [1, 1] N : ℝ) / (N : ℝ))
        atTop (𝓝 (((2 : ℝ)⁻¹))) := by
      simpa only [heq, wallBinaryLeft_count, e, Nat.cast_ofNat] using hfreq
    have hp := wallBinary_pair_frequency d hd (1 : Fin 2)
    have hequal : ((2 : ℝ)⁻¹) = (1 / 4 : ℝ) :=
      tendsto_nhds_unique hf hp
    norm_num at hequal
  have hright : ¬ WallClassII 2 (by decide)
      (wallDigitsReal 2 (by decide) f) := by
    intro hfclass
    have hfreq := wallClassII_implies_classI 2 (by decide)
      (wallDigitsReal 2 (by decide) f) hfclass (1 : Fin 2)
    have heq : wallDigit 2 (by decide) (wallDigitsReal 2 (by decide) f) = f := by
      funext n
      exact wallDigitsReal_digit 2 (by decide) f hneF n
    have hf : Tendsto (fun N : ℕ =>
        (Agafonov.blockCount d [1, 0] N : ℝ) / (N : ℝ))
        atTop (𝓝 (((2 : ℝ)⁻¹))) := by
      simpa only [heq, wallBinaryRight_count, f, Nat.cast_ofNat] using hfreq
    have hp := wallBinary_pair_frequency d hd (0 : Fin 2)
    have hequal : ((2 : ℝ)⁻¹) = (1 / 4 : ℝ) :=
      tendsto_nhds_unique hf hp
    norm_num at hequal
  exact ⟨e, f, hs, hleft, hright⟩

/-- The canonical digit stream of a real reconstructs its fractional
part under the positional-series interpretation. -/
private theorem wallDigitsReal_of_wallDigit (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) :
    wallDigitsReal r hr (wallDigit r hr x) = Int.fract x := by
  letI : NeZero r := ⟨by omega⟩
  have hdigit :
      wallDigit r hr x = Real.digits (Int.fract x) r := by
    funext n
    apply Fin.ext
    change
      Nat.floor ((r : ℝ) ^ (n + 1) * Int.fract x) % r =
        Nat.floor (Int.fract x * (r : ℝ) ^ (n + 1)) % r
    rw [mul_comm ((r : ℝ) ^ (n + 1)) (Int.fract x)]
  change Real.ofDigits (wallDigit r hr x) = Int.fract x
  rw [hdigit]
  exact Real.ofDigits_digits (by omega : 1 < r)
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

/-- Every Class-II real is a sum of two reals outside Class II.
For higher radices use the digit-one split; for radix two split
ones according to whether the next digit is one or zero.
Wall (1949), Section 3, six sum patterns. -/
theorem wallClassII_two_nonClassII_sum (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (hx : WallClassII r hr x) :
    ∃ a b : ℝ, ¬ WallClassII r hr a ∧
      ¬ WallClassII r hr b ∧ a + b = x := by
  let d : ℕ → Fin r := wallDigit r hr x
  have hd : Agafonov.IsNormal d :=
    (wallClassII_iff_isNormal r hr x).mp hx
  have hsplit :
      ∃ e f : ℕ → Fin r,
        (∀ n, (e n).val + (f n).val = (d n).val) ∧
        ¬ WallClassII r hr (wallDigitsReal r hr e) ∧
        ¬ WallClassII r hr (wallDigitsReal r hr f) := by
    by_cases hthree : 3 ≤ r
    · exact wallSplit_ge_three r hr hthree d hd
    · have hr2 : r = 2 := by omega
      subst r
      exact wallSplit_binary d hd
  obtain ⟨e, f, hs, he, hf⟩ := hsplit
  let u : ℝ := wallDigitsReal r hr e
  let v : ℝ := wallDigitsReal r hr f
  have hsum : u + v = Int.fract x := by
    change wallDigitsReal r hr e + wallDigitsReal r hr f = Int.fract x
    rw [wallDigitsReal_add_noCarry r hr d e f hs]
    change wallDigitsReal r hr (wallDigit r hr x) = Int.fract x
    exact wallDigitsReal_of_wallDigit r hr x
  refine ⟨u + (Int.floor x : ℝ), v, ?_, hf, ?_⟩
  · intro hnormal
    exact he ((wallClassII_add_int_iff r hr u (Int.floor x)).mp hnormal)
  · calc
      (u + (Int.floor x : ℝ)) + v =
          (Int.floor x : ℝ) + (u + v) := by ring
      _ = (Int.floor x : ℝ) + Int.fract x := by rw [hsum]
      _ = x := Int.floor_add_fract x

/-- Two Class-II summands can have a Class-II sum.
Wall (1949), Section 3, first sum pattern. -/
theorem wallSum_normal_normal_normal (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c : ℝ, WallClassII r hr a ∧
      WallClassII r hr b ∧ WallClassII r hr c ∧ a + b = c := by
  obtain ⟨x, hx⟩ := wallClassII_exists r hr
  refine ⟨x, x, (2 : ℝ) * x, hx, hx, ?_, ?_⟩
  · exact wallClassII_int_mul r hr x hx 2 (by norm_num)
  · ring

/-- Two Class-II summands can have a non-Class-II sum.
Wall (1949), Section 3, second sum pattern. -/
theorem wallSum_normal_normal_abnormal (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c : ℝ, WallClassII r hr a ∧
      WallClassII r hr b ∧ ¬ WallClassII r hr c ∧ a + b = c := by
  obtain ⟨x, hx⟩ := wallClassII_exists r hr
  refine ⟨x, -x, 0, hx, ?_, ?_, ?_⟩
  · exact (wallClassII_neg_iff r hr x).mpr hx
  · simpa using wallClassII_rat_not r hr (0 : ℚ)
  · ring

/-- A Class-II and a non-Class-II summand can have a Class-II sum.
Wall (1949), Section 3, third sum pattern. -/
theorem wallSum_normal_abnormal_normal (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c : ℝ, WallClassII r hr a ∧
      ¬ WallClassII r hr b ∧ WallClassII r hr c ∧ a + b = c := by
  obtain ⟨x, hx⟩ := wallClassII_exists r hr
  refine ⟨x, 1, x + 1, hx, ?_, ?_, ?_⟩
  · simpa using wallClassII_rat_not r hr (1 : ℚ)
  · simpa using (wallClassII_add_int_iff r hr x (1 : ℤ)).mpr hx
  · ring

/-- A Class-II and a non-Class-II summand can have a non-Class-II sum.
Wall (1949), Section 3, fourth sum pattern. -/
theorem wallSum_normal_abnormal_abnormal (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c : ℝ, WallClassII r hr a ∧
      ¬ WallClassII r hr b ∧ ¬ WallClassII r hr c ∧ a + b = c := by
  obtain ⟨x, hx⟩ := wallClassII_exists r hr
  obtain ⟨u, v, hu, hv, hsum⟩ :=
    wallClassII_two_nonClassII_sum r hr x hx
  refine ⟨x, -v, u, hx, ?_, hu, ?_⟩
  · intro hnv
    exact hv ((wallClassII_neg_iff r hr v).mp hnv)
  · rw [← hsum]
    ring

/-- Two non-Class-II summands can have a Class-II sum.
Wall (1949), Section 3, fifth sum pattern. -/
theorem wallSum_abnormal_abnormal_normal (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c : ℝ, ¬ WallClassII r hr a ∧
      ¬ WallClassII r hr b ∧ WallClassII r hr c ∧ a + b = c := by
  obtain ⟨x, hx⟩ := wallClassII_exists r hr
  obtain ⟨u, v, hu, hv, hsum⟩ :=
    wallClassII_two_nonClassII_sum r hr x hx
  exact ⟨u, v, x, hu, hv, hx, hsum⟩

/-- Two non-Class-II summands can have a non-Class-II sum.
Wall (1949), Section 3, sixth sum pattern. -/
theorem wallSum_abnormal_abnormal_abnormal (r : ℕ) (hr : 2 ≤ r) :
    ∃ a b c : ℝ, ¬ WallClassII r hr a ∧
      ¬ WallClassII r hr b ∧ ¬ WallClassII r hr c ∧ a + b = c := by
  refine ⟨0, 0, 0, ?_, ?_, ?_, by ring⟩
  all_goals simpa using wallClassII_rat_not r hr (0 : ℚ)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallClassII_exists
#print axioms Agafonov.Wall1949.wallClassII_int_mul
#print axioms Agafonov.Wall1949.wallClassII_neg_iff
#print axioms Agafonov.Wall1949.wallClassII_add_int_iff
#print axioms Agafonov.Wall1949.wallClassII_rat_not
#print axioms Agafonov.Wall1949.wallDigitsReal_add_noCarry
#print axioms Agafonov.Wall1949.wallClassII_two_nonClassII_sum
#print axioms Agafonov.Wall1949.wallSum_normal_normal_normal
#print axioms Agafonov.Wall1949.wallSum_normal_normal_abnormal
#print axioms Agafonov.Wall1949.wallSum_normal_abnormal_normal
#print axioms Agafonov.Wall1949.wallSum_normal_abnormal_abnormal
#print axioms Agafonov.Wall1949.wallSum_abnormal_abnormal_normal
#print axioms Agafonov.Wall1949.wallSum_abnormal_abnormal_abnormal
