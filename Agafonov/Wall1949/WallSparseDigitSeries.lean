import Agafonov.Wall1949.WallRealBridges
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse factorial-digit series

Wall's remark following Theorem 3 in *Normal Numbers* (1949), Part One,
is represented by Boolean coefficients with prescribed even positions.
The positional series is compared with Mathlib's real radix expansion.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

/-- The Boolean-selected reciprocal factorial term in Wall's remark after Theorem 3. -/
noncomputable def wallSparseTerm (r : ℕ) (a : ℕ → Bool) (j : ℕ) : ℝ :=
  if a j then (((r : ℝ) ^ j.factorial)⁻¹) else 0

/-- The factorial-digit series in Wall's remark following Theorem 3 (1949). -/
noncomputable def wallSparseValue (r : ℕ) (a : ℕ → Bool) : ℝ :=
  ∑' j : ℕ, wallSparseTerm r a j

/-- The repaired coefficient family for Wall's Theorem 3 remark:
initial zeros, positive even ones, and unrestricted later odd positions. -/
def WallSparseAdmissible (a : ℕ → Bool) : Prop :=
  a 0 = false ∧ a 1 = false ∧ ∀ m : ℕ, 1 ≤ m → a (2 * m) = true

/-- Absolute convergence in Wall's Theorem 3 remark, by comparison with
Liouville's factorial reciprocal-power series. -/
theorem wallSparseTerm_summable (r : ℕ) (hr : 2 ≤ r) (a : ℕ → Bool) :
    Summable (wallSparseTerm r a) := by
  have hrOne : 1 < r := by omega
  have hrReal : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hrOne
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    (LiouvilleNumber.summable hrReal)
  · cases ha : a j <;> simp [wallSparseTerm, ha]
  · cases ha : a j <;> simp [wallSparseTerm, ha, one_div]

/-- The zero-based location of the digit belonging to coefficient n+2. -/
private def sparseIndex (n : ℕ) : ℕ :=
  (n + 2).factorial - 1

private theorem sparseIndex_succ (n : ℕ) :
    sparseIndex n + 1 = (n + 2).factorial := by
  have hp := Nat.factorial_pos (n + 2)
  dsimp [sparseIndex]
  omega

private theorem sparseIndex_injective : Function.Injective sparseIndex := by
  intro i j heq
  have hi := sparseIndex_succ i
  have hj := sparseIndex_succ j
  have hf : (i + 2).factorial = (j + 2).factorial := by omega
  have h := (Nat.factorial_inj (by omega : 1 < i + 2)).mp hf
  omega

/-- The zero radix digit, constructed from the lower bound on the radix. -/
private def sparseZero (r : ℕ) (hr : 2 ≤ r) : Fin r :=
  ⟨0, by omega⟩

/-- A positional stream with ones precisely at selected factorial places. -/
private noncomputable def sparseDigit (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (q : ℕ) : Fin r := by
  classical
  exact if ∃ j : ℕ, 2 ≤ j ∧ j.factorial = q + 1 ∧ a j = true then
    ⟨1, by omega⟩
  else sparseZero r hr

private theorem sparseDigit_index_val (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (n : ℕ) :
    (sparseDigit r hr a (sparseIndex n)).val =
      if a (n + 2) then 1 else 0 := by
  classical
  by_cases ha : a (n + 2) = true
  · have hx : ∃ j : ℕ, 2 ≤ j ∧
        j.factorial = sparseIndex n + 1 ∧ a j = true :=
      ⟨n + 2, by omega, (sparseIndex_succ n).symm, ha⟩
    simp [sparseDigit, hx, ha]
  · have hx : ¬ ∃ j : ℕ, 2 ≤ j ∧
        j.factorial = sparseIndex n + 1 ∧ a j = true := by
      rintro ⟨j, hj, hfact, hval⟩
      have hpair : j.factorial = (n + 2).factorial :=
        hfact.trans (sparseIndex_succ n)
      have heq : j = n + 2 :=
        (Nat.factorial_inj (by omega : 1 < j)).mp hpair
      exact ha (heq ▸ hval)
    simp [sparseDigit, hx, ha, sparseZero]

private theorem sparseDigit_away_index (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (q : ℕ)
    (hq : q ∉ Set.range sparseIndex) :
    sparseDigit r hr a q = sparseZero r hr := by
  classical
  by_cases hex : ∃ j : ℕ, 2 ≤ j ∧ j.factorial = q + 1 ∧ a j = true
  · obtain ⟨j, hj, hfact, _⟩ := hex
    have hsub : j - 2 + 2 = j := by omega
    have hidx : sparseIndex (j - 2) + 1 = j.factorial := by
      simpa only [hsub] using sparseIndex_succ (j - 2)
    have heq : sparseIndex (j - 2) = q := by omega
    exact (hq ⟨j - 2, heq⟩).elim
  · simp [sparseDigit, hex]

/-- Every even zero-based position is empty, because all factorial
positions of index at least two are even in one-based notation. -/
private theorem sparseDigit_even_zero (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (n : ℕ) :
    sparseDigit r hr a (2 * n) = sparseZero r hr := by
  classical
  by_cases hex : ∃ j : ℕ, 2 ≤ j ∧
      j.factorial = 2 * n + 1 ∧ a j = true
  · obtain ⟨j, hj, hfact, _⟩ := hex
    have hdiv : 2 ∣ j.factorial := by
      simpa using (Nat.factorial_dvd_factorial hj)
    have hodd : 2 ∣ 2 * n + 1 := by
      simpa only [hfact] using hdiv
    omega
  · simp [sparseDigit, hex]

private theorem sparseDigit_term_index (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (n : ℕ) :
    Real.ofDigitsTerm (sparseDigit r hr a) (sparseIndex n) =
      wallSparseTerm r a (n + 2) := by
  change ((sparseDigit r hr a (sparseIndex n)).val : ℝ) *
      ((r : ℝ) ^ (sparseIndex n + 1))⁻¹ =
        wallSparseTerm r a (n + 2)
  rw [sparseDigit_index_val, sparseIndex_succ]
  cases ha : a (n + 2) <;> simp [wallSparseTerm, ha]

/-- Shifting away the first two zero terms does not change the value. -/
private theorem wallSparseValue_tsum_shift (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (hzero : a 0 = false) (hone : a 1 = false) :
    wallSparseValue r a = ∑' n : ℕ, wallSparseTerm r a (n + 2) := by
  have hs := wallSparseTerm_summable r hr a
  have hfirst : (∑ j ∈ Finset.range 2, wallSparseTerm r a j) = 0 := by
    simp [Finset.sum_range_succ, wallSparseTerm, hzero, hone]
  calc
    wallSparseValue r a = ∑' j : ℕ, wallSparseTerm r a j := rfl
    _ = (∑ j ∈ Finset.range 2, wallSparseTerm r a j) +
        ∑' n : ℕ, wallSparseTerm r a (n + 2) :=
      (hs.sum_add_tsum_nat_add 2).symm
    _ = _ := by rw [hfirst, zero_add]

/-- The sparse factorial series equals a positional radix series
whose nonzero digits occur at the corresponding factorial positions. -/
private theorem wallSparseValue_eq_ofDigits (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (hzero : a 0 = false) (hone : a 1 = false) :
    wallSparseValue r a = Real.ofDigits (sparseDigit r hr a) := by
  let d := sparseDigit r hr a
  have hs := wallSparseTerm_summable r hr a
  have hshift : Summable (fun n : ℕ => wallSparseTerm r a (n + 2)) :=
    (summable_nat_add_iff 2).mpr hs
  have hvalue := wallSparseValue_tsum_shift r hr a hzero hone
  have hhas : HasSum (fun n : ℕ => wallSparseTerm r a (n + 2))
      (wallSparseValue r a) := by
    rw [hvalue]
    exact hshift.hasSum
  have hterm :
      (fun n : ℕ => Real.ofDigitsTerm d (sparseIndex n)) =
      (fun n : ℕ => wallSparseTerm r a (n + 2)) := by
    funext n
    exact sparseDigit_term_index r hr a n
  have hreindexed :
      HasSum (fun n : ℕ => Real.ofDigitsTerm d (sparseIndex n))
        (wallSparseValue r a) := by
    rw [hterm]
    exact hhas
  have haway (q : ℕ) (hq : q ∉ Set.range sparseIndex) :
      Real.ofDigitsTerm d q = 0 := by
    have hd := sparseDigit_away_index r hr a q hq
    simp [Real.ofDigitsTerm, d, hd, sparseZero]
  have hsum :
      HasSum (Real.ofDigitsTerm d) (wallSparseValue r a) :=
    (sparseIndex_injective.hasSum_iff haway).mp hreindexed
  exact hsum.tsum_eq.symm


/-- A positional expansion is strictly below one if any digit is zero.
The all-maximal-digit expansion is the unique comparison attaining one. -/
private theorem ofDigits_lt_one_of_zero (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r) (k : ℕ) (hk : d k = sparseZero r hr) :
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
      have hbound := (d i).isLt
      dsimp [last]
      omega
    have hiReal : ((d i).val : ℝ) ≤ (last.val : ℝ) := by
      exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right hiReal (hpow i).le
  have hstrict :
      Real.ofDigitsTerm d k <
        Real.ofDigitsTerm (fun _ : ℕ => last) k := by
    have hl : 0 < last.val := by
      dsimp [last]
      omega
    have hlReal : (0 : ℝ) < (last.val : ℝ) := by exact_mod_cast hl
    have hkReal : ((d k).val : ℝ) < (last.val : ℝ) := by
      rw [hk]
      simpa [sparseZero] using hlReal
    exact mul_lt_mul_of_pos_right hkReal (hpow k)
  have hsum :
      (∑' i : ℕ, Real.ofDigitsTerm d i) <
        ∑' i : ℕ, Real.ofDigitsTerm (fun _ => last) i :=
    Summable.tsum_lt_tsum hle hstrict
      Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  have hmax : Real.ofDigits (fun _ : ℕ => last) = 1 := by
    exact Real.ofDigits_const_last_eq_one' (b := r) hrOne
  calc
    Real.ofDigits d = ∑' i : ℕ, Real.ofDigitsTerm d i := rfl
    _ < ∑' i : ℕ, Real.ofDigitsTerm (fun _ => last) i := hsum
    _ = 1 := hmax

/-- The natural value of the first n radix digits, oldest first. -/
private def digitPrefix (r : ℕ) (d : ℕ → Fin r) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((d i).val * r ^ (n - (i + 1)))

private theorem digitPrefix_succ (r : ℕ) (d : ℕ → Fin r) (n : ℕ) :
    digitPrefix r d (n + 1) = r * digitPrefix r d n + (d n).val := by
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
  unfold digitPrefix
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [hmain]

/-- Multiplying a finite radix prefix by r^n produces its natural
integer value; no infinite sum is involved in this identity. -/
private theorem ofDigits_scaled_prefix (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r) (n : ℕ) :
    (r : ℝ) ^ n * (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) =
      (digitPrefix r d n : ℝ) := by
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

/-- Every shifted sparse digit stream has a zero: its n-th digit
is at the even absolute index 2n. -/
private theorem ofDigits_shift_lt_one (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r) (heven : ∀ n, d (2 * n) = sparseZero r hr)
    (n : ℕ) :
    Real.ofDigits (fun i => d (i + n)) < 1 := by
  have hz : (fun i => d (i + n)) n = sparseZero r hr := by
    simpa only [two_mul] using heven n
  exact ofDigits_lt_one_of_zero r hr _ n hz

/-- A radix prefix is recovered by the natural floor when the
infinite tail contains a zero at an even absolute index. -/
private theorem ofDigits_scaled_floor (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r) (heven : ∀ n, d (2 * n) = sparseZero r hr)
    (n : ℕ) :
    Nat.floor ((r : ℝ) ^ n * Real.ofDigits d) =
      digitPrefix r d n := by
  have hrReal : (r : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    exact ne_of_gt h
  have hnonneg :
      0 ≤ Real.ofDigits (fun i => d (i + n)) :=
    Real.ofDigits_nonneg _
  have hlt :
      Real.ofDigits (fun i => d (i + n)) < 1 :=
    ofDigits_shift_lt_one r hr d heven n
  have hscale :
      (r : ℝ) ^ n * Real.ofDigits d =
        (digitPrefix r d n : ℝ) +
          Real.ofDigits (fun i => d (i + n)) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits d n, mul_add,
      ofDigits_scaled_prefix r hr d n, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hrReal), one_mul]
  have hnonnegReal : 0 ≤ (r : ℝ) ^ n * Real.ofDigits d := by
    rw [hscale]
    exact add_nonneg (Nat.cast_nonneg _) hnonneg
  apply (Nat.floor_eq_iff hnonnegReal).mpr
  rw [hscale]
  exact ⟨le_add_of_nonneg_right hnonneg,
    add_lt_add_of_le_of_lt le_rfl hlt⟩

/-- The canonical Wall digit agrees with a positional digit stream
having zeros at every even zero-based index. -/
private theorem wallDigit_ofDigits (r : ℕ) (hr : 2 ≤ r)
    (d : ℕ → Fin r) (heven : ∀ n, d (2 * n) = sparseZero r hr)
    (q : ℕ) :
    (wallDigit r hr (Real.ofDigits d) q).val = (d q).val := by
  have hzero : d 0 = sparseZero r hr := by
    simpa only [mul_zero] using heven 0
  have hbound : 0 ≤ Real.ofDigits d ∧ Real.ofDigits d < 1 :=
    ⟨Real.ofDigits_nonneg _,
      ofDigits_lt_one_of_zero r hr d 0 hzero⟩
  have hfract : Int.fract (Real.ofDigits d) = Real.ofDigits d :=
    Int.fract_eq_self.mpr hbound
  change Nat.floor ((r : ℝ) ^ (q + 1) *
      Int.fract (Real.ofDigits d)) % r = (d q).val
  rw [hfract, ofDigits_scaled_floor r hr d heven (q + 1),
    digitPrefix_succ, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (d q).isLt]

/-- The series in Wall's Theorem 3 remark lies in [0,1), because its
positional expansion has a zero at every even digit position. -/
theorem wallSparseValue_mem_Ico (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (h0 : a 0 = false) (h1 : a 1 = false) :
    0 ≤ wallSparseValue r a ∧ wallSparseValue r a < 1 := by
  rw [wallSparseValue_eq_ofDigits r hr a h0 h1]
  constructor
  · exact Real.ofDigits_nonneg _
  · exact ofDigits_lt_one_of_zero r hr
      (sparseDigit r hr a) 0
      (by simpa only [mul_zero] using sparseDigit_even_zero r hr a 0)

open scoped Classical in
/-- The exact canonical digit statement for Wall's Theorem 3 remark:
each selected factorial position carries its Boolean coefficient, and
all other positions carry zero. -/
theorem wallSparse_digit (r : ℕ) (hr : 2 ≤ r)
    (a : ℕ → Bool) (h0 : a 0 = false) (h1 : a 1 = false)
    (q : ℕ) :
    (wallDigit r hr (wallSparseValue r a) q).val =
      if ∃ j : ℕ, 2 ≤ j ∧ j.factorial = q + 1 ∧ a j = true then 1 else 0 := by
  rw [wallSparseValue_eq_ofDigits r hr a h0 h1]
  have hd := wallDigit_ofDigits r hr (sparseDigit r hr a)
    (sparseDigit_even_zero r hr a) q
  rw [hd]
  classical
  by_cases hex : ∃ j : ℕ, 2 ≤ j ∧
      j.factorial = q + 1 ∧ a j = true
  · simp [sparseDigit, hex]
  · simp [sparseDigit, hex, sparseZero]


/-- Injectivity of the sparse value map in Wall's Theorem 3 remark:
initial coefficients are fixed and later coefficients are recovered
from the distinct factorial-indexed digits. -/
theorem wallSparseValue_injective (r : ℕ) (hr : 2 ≤ r)
    (a b : ℕ → Bool)
    (ha0 : a 0 = false) (ha1 : a 1 = false)
    (hb0 : b 0 = false) (hb1 : b 1 = false)
    (h : wallSparseValue r a = wallSparseValue r b) : a = b := by
  funext j
  by_cases hjzero : j = 0
  · subst j
    simp [ha0, hb0]
  by_cases hjone : j = 1
  · subst j
    simp [ha1, hb1]
  have hj : 2 ≤ j := by omega
  have hsub : j - 2 + 2 = j := by omega
  have hdigit := congrArg
    (fun x : ℝ => (wallDigit r hr x (sparseIndex (j - 2))).val) h
  rw [wallSparseValue_eq_ofDigits r hr a ha0 ha1,
    wallSparseValue_eq_ofDigits r hr b hb0 hb1] at hdigit
  rw [wallDigit_ofDigits r hr (sparseDigit r hr a)
      (sparseDigit_even_zero r hr a) (sparseIndex (j - 2)),
    wallDigit_ofDigits r hr (sparseDigit r hr b)
      (sparseDigit_even_zero r hr b) (sparseIndex (j - 2))] at hdigit
  have haval :
      (sparseDigit r hr a (sparseIndex (j - 2))).val =
        if a j then 1 else 0 := by
    simpa only [hsub] using sparseDigit_index_val r hr a (j - 2)
  have hbval :
      (sparseDigit r hr b (sparseIndex (j - 2))).val =
        if b j then 1 else 0 := by
    simpa only [hsub] using sparseDigit_index_val r hr b (j - 2)
  rw [haval, hbval] at hdigit
  cases ha : a j <;> cases hb : b j <;>
    simp [ha, hb] at hdigit ⊢

/-- Place free Boolean coordinates at the odd indices 2n+3,
and force one at the positive even indices. -/
private def sparseEncode (s : ℕ → Bool) (j : ℕ) : Bool :=
  if j = 0 ∨ j = 1 then false
  else if j % 2 = 0 then true
  else s ((j - 3) / 2)

private theorem sparseEncode_admissible (s : ℕ → Bool) :
    WallSparseAdmissible (sparseEncode s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sparseEncode]
  · simp [sparseEncode]
  · intro m hm
    have hnot : ¬ (2 * m = 0 ∨ 2 * m = 1) := by omega
    have heven : (2 * m) % 2 = 0 := by omega
    change (if 2 * m = 0 ∨ 2 * m = 1 then false
      else if 2 * m % 2 = 0 then true else s ((2 * m - 3) / 2)) = true
    rw [if_neg hnot, if_pos heven]

private theorem sparseEncode_odd (s : ℕ → Bool) (n : ℕ) :
    sparseEncode s (2 * n + 3) = s n := by
  have hnot : ¬ (2 * n + 3 = 0 ∨ 2 * n + 3 = 1) := by omega
  have hodd : (2 * n + 3) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 3 - 3) / 2 = n := by omega
  change (if 2 * n + 3 = 0 ∨ 2 * n + 3 = 1 then false
    else if (2 * n + 3) % 2 = 0 then true
    else s ((2 * n + 3 - 3) / 2)) = s n
  rw [if_neg hnot, if_neg hodd, hdiv]

private theorem sparseEncode_injective :
    Function.Injective (fun s : ℕ → Bool => sparseEncode s) := by
  intro s t h
  funext n
  have heq := congrFun h (2 * n + 3)
  simpa only [sparseEncode_odd] using heq

/-- Cantor's diagonal argument for the freely assignable odd bits. -/
private theorem boolStreams_not_countable :
    ¬ Countable (ℕ → Bool) := by
  intro hc
  letI : Countable (ℕ → Bool) := hc
  have hset : (Set.univ : Set (ℕ → Bool)).Countable := Set.countable_univ
  have hnonempty : (Set.univ : Set (ℕ → Bool)).Nonempty :=
    ⟨fun _ => false, Set.mem_univ _⟩
  obtain ⟨enum, hsurj⟩ := hset.exists_surjective hnonempty
  let diag : ℕ → Bool := fun n => Bool.not ((enum n).val n)
  obtain ⟨n, hn⟩ := hsurj (⟨diag, Set.mem_univ _⟩)
  have heq : (enum n).val n = diag n :=
    congrArg (fun f : ℕ → Bool => f n) (congrArg Subtype.val hn)
  dsimp [diag] at heq
  cases h : (enum n).val n <;> simp [h] at heq

/-- The uncountability assertion in Wall's Theorem 3 remark:
arbitrary Boolean streams inject into free odd coefficient positions,
and distinct coefficient streams have distinct real values. -/
theorem wallSparse_family_uncountable (r : ℕ) (hr : 2 ≤ r) :
    ¬ Set.Countable {x : ℝ | ∃ a : ℕ → Bool,
      WallSparseAdmissible a ∧ x = wallSparseValue r a} := by
  let F : (ℕ → Bool) → ℝ :=
    fun s => wallSparseValue r (sparseEncode s)
  have hF : Function.Injective F := by
    intro s t h
    apply sparseEncode_injective
    exact wallSparseValue_injective r hr (sparseEncode s)
      (sparseEncode t)
      (sparseEncode_admissible s).1
      (sparseEncode_admissible s).2.1
      (sparseEncode_admissible t).1
      (sparseEncode_admissible t).2.1 h
  have hsub :
      Set.range F ⊆ {x : ℝ | ∃ a : ℕ → Bool,
        WallSparseAdmissible a ∧ x = wallSparseValue r a} := by
    rintro x ⟨s, rfl⟩
    exact ⟨sparseEncode s, sparseEncode_admissible s, rfl⟩
  intro hcount
  have hrange : (Set.range F).Countable := hcount.mono hsub
  have huniv : (Set.univ : Set (ℕ → Bool)).Countable := by
    apply Set.countable_of_injective_of_countable_image
      (f := F) (s := Set.univ)
    · exact hF.injOn
    · simpa only [Set.image_univ] using hrange
  exact boolStreams_not_countable (Set.countable_univ_iff.mp huniv)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallSparseTerm_summable
#print axioms Agafonov.Wall1949.wallSparseValue_mem_Ico
#print axioms Agafonov.Wall1949.wallSparse_digit
#print axioms Agafonov.Wall1949.wallSparseValue_injective
#print axioms Agafonov.Wall1949.wallSparse_family_uncountable
