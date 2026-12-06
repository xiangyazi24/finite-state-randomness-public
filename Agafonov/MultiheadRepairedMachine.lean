module
public import Agafonov.MultiheadGambler
public import Mathlib.Data.ZMod.Basic
@[expose] public section

/-!
# A repaired Appendix A construction (arXiv:2509.22912v2)

The source's positional return edge is replaced by `t_p → t_1`, retaining
`t_0` as a transient initial state. A finite phase/parity product presents the
betting control transparently. It has redundant states, unlike the source's
compressed list; no claim about the source's erroneous cardinality is made.
Binary symbols are `ZMod 2`, and addition is XOR. The result is uniform in the
input stream. No randomness, hierarchy, or dimension theorem is assumed.
-/
namespace Agafonov.MultiheadRepairedMachine
open scoped BigOperators
noncomputable section

/-- The synchronization argument needs only positive rates strictly below the
period. In the paper these are the first `h` primes and the next prime. -/
structure Schedule (h : ℕ) where
  period : ℕ
  period_pos : 0 < period
  rate : Fin h → ℕ
  rate_pos : ∀ i, 0 < rate i
  rate_lt : ∀ i, rate i < period

namespace Schedule
variable {h : ℕ} (A : Schedule h)

abbrev Phase := Fin (A.period + 1)
abbrev Control := A.Phase × ZMod 2

/-- The only changed positional edge; phase zero is never revisited. -/
def nextPhase (t : A.Phase) : A.Phase :=
  if ht : t.val < A.period then ⟨t.val + 1, by omega⟩
  else ⟨1, by have := A.period_pos; omega⟩

/-- Collect exactly those trailing reads whose assigned phase is current. -/
def collect (t : ℕ) (v : Fin h → ZMod 2) : ZMod 2 :=
  ∑ i, if A.rate i = t then v i else 0

def machine : MultiheadGambler (ZMod 2) A.Phase A.Control h where
  alphabet_card := by simp [ZMod.card]
  nextPosition := A.nextPhase
  nextBet q v _ := (A.nextPhase q.1,
    if q.1.val = A.period then 0 else q.2 + A.collect q.1.val v)
  move t i := decide (t.val < A.rate i ∨ t.val = A.period)
  bet q a := if q.1.val = A.period then (if a = q.2 then 1 else 0) else 1 / 2
  bet_nonneg := by intros; split <;> (try split) <;> norm_num
  bet_sum := by
    intro q
    by_cases hq : q.1.val = A.period <;> simp [hq, ZMod.card]
  startPosition := ⟨0, by omega⟩
  startBet := (⟨0, by omega⟩, 0)
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

/-- Strict decrease for each recursive copy address, including every actual
recursive call used in the definition of the transformed stream. -/
theorem copy_lt {n : ℕ} (hn : 0 < n) (hm : n % A.period = 0) (i : Fin h) :
    n / A.period * A.rate i < n := by
  have he : n / A.period * A.period = n := by
    simpa [hm, Nat.mul_comm] using Nat.div_add_mod n A.period
  have hq : 0 < n / A.period := by
    by_contra hh
    have hz : n / A.period = 0 := Nat.eq_zero_of_not_pos hh
    rw [hz, Nat.zero_mul] at he
    omega
  calc
    _ < n / A.period * A.period := Nat.mul_lt_mul_of_pos_left (A.rate_lt i) hq
    _ = n := he

/-- Definition 5.3, with its expressly given value at zero taking priority.
The free branch keeps the source's exact indexing (no reindexing of `S`). -/
def transform (S : ℕ → ZMod 2) (n : ℕ) : ZMod 2 :=
  if hn : n = 0 then S 0
  else if hm : n % A.period = 0 then
    ∑ i, transform S (n / A.period * A.rate i)
  else S (n / A.period * (A.period - 1) + n % A.period)
termination_by n
decreasing_by exact A.copy_lt (Nat.pos_of_ne_zero hn) hm _

theorem transform_zero (S : ℕ → ZMod 2) : A.transform S 0 = S 0 := by
  rw [transform]; simp

theorem transform_copy (S : ℕ → ZMod 2) {k : ℕ} (hk : 0 < k) :
    A.transform S (k * A.period) = ∑ i, A.transform S (k * A.rate i) := by
  rw [transform]
  simp [Nat.ne_of_gt (Nat.mul_pos hk A.period_pos), Nat.mul_div_left _ A.period_pos]


/-- The source's free-bit clause, with its exact quotient/remainder indexing. -/
theorem transform_free (S : ℕ → ZMod 2) (k r : ℕ)
    (hr₁ : 0 < r) (hrp : r < A.period) :
    A.transform S (k * A.period + r) = S (k * (A.period - 1) + r) := by
  have hmod : (k * A.period + r) % A.period = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hrp]
  have hdiv : (k * A.period + r) / A.period = k := by
    simp [Nat.add_div, A.period_pos, Nat.div_eq_of_lt hrp, Nat.mod_lt _ A.period_pos]
  rw [transform]
  simp [hmod, hdiv, Nat.ne_of_gt hr₁]

/-- The XOR accumulated before phase `r`: the current read is deliberately
excluded. Thus the bet is pre-read, exactly as in Definitions 3.1 and 4.1. -/
def partialParity (Y : ℕ → ZMod 2) (k r : ℕ) : ZMod 2 :=
  ∑ i, if A.rate i < r then Y ((k + 1) * A.rate i) else 0

/-- One synchronization assertion includes both independent finite controls,
all head positions, and the exact pre-read XOR. -/
def At (Y : ℕ → ZMod 2) (k r : ℕ) : Prop :=
  (A.machine.positionState (k * A.period + r)).val = r ∧
  (A.machine.betState Y (k * A.period + r)).1.val = r ∧
  (∀ i, A.machine.position (k * A.period + r) i =
    k * A.rate i + min r (A.rate i)) ∧
  (A.machine.betState Y (k * A.period + r)).2 = A.partialParity Y k r


theorem partialParity_one (Y : ℕ → ZMod 2) (k : ℕ) :
    A.partialParity Y k 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have := A.rate_pos i
  simp only [show ¬ A.rate i < 1 by omega, ↓reduceIte]

theorem at_one (Y : ℕ → ZMod 2) : A.At Y 0 1 := by
  have hc : A.collect 0 (fun _ => Y 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [Nat.ne_of_gt (A.rate_pos i)]
  have hp (i : Fin h) : min 1 (A.rate i) = 1 := Nat.min_eq_left (A.rate_pos i)
  simp [At, machine, MultiheadGambler.positionState, MultiheadGambler.betState,
    MultiheadGambler.position, nextPhase, A.period_pos, hp, hc, A.partialParity_one,
    A.rate_pos]

theorem partialParity_step (Y : ℕ → ZMod 2) (k r : ℕ)
    (v : Fin h → ZMod 2) (hv : ∀ i, A.rate i = r → v i = Y ((k + 1) * A.rate i)) :
    A.partialParity Y k r + A.collect r v = A.partialParity Y k (r + 1) := by
  rw [partialParity, collect, ← Finset.sum_add_distrib, partialParity]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hlt : A.rate i < r
  · simp [hlt, show A.rate i ≠ r by omega, show A.rate i < r + 1 by omega]
  · by_cases he : A.rate i = r
    · simp [he, hv i he]
    · simp [hlt, he, show ¬ A.rate i < r + 1 by omega]

theorem at_step (Y : ℕ → ZMod 2) (k r : ℕ)
    (hr : r < A.period) (H : A.At Y k r) : A.At Y k (r + 1) := by
  rcases H with ⟨ht, hq, hp, hb⟩
  have he : k * A.period + (r + 1) = (k * A.period + r) + 1 := by omega
  have hne : r ≠ A.period := Nat.ne_of_lt hr
  have hpos (i : Fin h) :
      k * A.rate i + min r (A.rate i) +
        (decide (r < A.rate i ∨ r = A.period)).toNat =
          k * A.rate i + min (r + 1) (A.rate i) := by
    by_cases hi : r < A.rate i
    · simp [hi, hne, Nat.min_eq_left (by omega : r ≤ A.rate i)]
      omega
    · simp [hi, hne, Nat.min_eq_right (by omega : A.rate i ≤ r),
        Nat.min_eq_right (by omega : A.rate i ≤ r + 1)]
  have hc := A.partialParity_step Y k r
    (fun i => Y (A.machine.position (k * A.period + r) i)) (by
      intro i hi
      simp only [hp, hi, Nat.min_self, Nat.add_mul, Nat.one_mul])
  unfold At
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (A.nextPhase (A.machine.positionState (k * A.period + r))).val = r + 1
    simp only [nextPhase, ht, hr, ↓reduceDIte]
  · change (A.nextPhase (A.machine.betState Y (k * A.period + r)).1).val = r + 1
    simp only [nextPhase, hq, hr, ↓reduceDIte]
  · intro i
    change A.machine.position (k * A.period + r) i +
      (decide ((A.machine.positionState (k * A.period + r)).val < A.rate i ∨
        (A.machine.positionState (k * A.period + r)).val = A.period)).toNat = _
    simpa only [ht, hp] using hpos i
  · change (if (A.machine.betState Y (k * A.period + r)).1.val = A.period then 0
      else (A.machine.betState Y (k * A.period + r)).2 +
        A.collect (A.machine.betState Y (k * A.period + r)).1.val
          (fun i => Y (A.machine.position (k * A.period + r) i))) = _
    simpa only [hq, hne, ↓reduceIte, hb] using hc


theorem at_wrap (Y : ℕ → ZMod 2) (k : ℕ)
    (H : A.At Y k A.period) : A.At Y (k + 1) 1 := by
  rcases H with ⟨ht, hq, hp, hb⟩
  have he : (k + 1) * A.period + 1 = (k * A.period + A.period) + 1 := by ring
  unfold At
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (A.nextPhase (A.machine.positionState (k * A.period + A.period))).val = 1
    simp only [nextPhase, ht, lt_self_iff_false, ↓reduceDIte]
  · change (A.nextPhase (A.machine.betState Y (k * A.period + A.period)).1).val = 1
    simp only [nextPhase, hq, lt_self_iff_false, ↓reduceDIte]
  · intro i
    change A.machine.position (k * A.period + A.period) i +
      (decide ((A.machine.positionState (k * A.period + A.period)).val < A.rate i ∨
        (A.machine.positionState (k * A.period + A.period)).val = A.period)).toNat = _
    rw [hp, ht]
    simp only [or_true, decide_true, Bool.toNat_true,
      Nat.min_eq_right (Nat.le_of_lt (A.rate_lt i)), Nat.min_eq_left (A.rate_pos i)]
    ring
  · change (if (A.machine.betState Y (k * A.period + A.period)).1.val = A.period then 0
      else (A.machine.betState Y (k * A.period + A.period)).2 +
        A.collect (A.machine.betState Y (k * A.period + A.period)).1.val
          (fun i => Y (A.machine.position (k * A.period + A.period) i))) = _
    simp only [hq, ↓reduceIte, A.partialParity_one]

theorem at_block (Y : ℕ → ZMod 2) (k : ℕ) (hb : A.At Y k 1)
    (r : ℕ) (hr : r < A.period) : A.At Y k (r + 1) := by
  induction r with
  | zero => exact hb
  | succ r ih => exact A.at_step Y k (r + 1) hr (ih (by omega))

theorem at_start (Y : ℕ → ZMod 2) (k : ℕ) : A.At Y k 1 := by
  induction k with
  | zero => exact A.at_one Y
  | succ k ih =>
    apply A.at_wrap Y k
    have hh := A.at_block Y k ih (A.period - 1) (by have := A.period_pos; omega)
    simpa only [Nat.sub_add_cancel A.period_pos] using hh

/-- Exact joint invariant for all streams and every nonzero time, in the
source's `kp+r` coordinates, with `1 ≤ r ≤ p`. -/
theorem synchronization (Y : ℕ → ZMod 2) (k r : ℕ)
    (hr₁ : 1 ≤ r) (hrp : r ≤ A.period) : A.At Y k r := by
  have hh := A.at_block Y k (A.at_start Y k) (r - 1) (by omega)
  simpa only [Nat.sub_add_cancel hr₁] using hh


/-- Exact positions under the repaired return edge. -/
theorem position_formula (k r : ℕ) (hr₁ : 1 ≤ r) (hrp : r ≤ A.period) (i : Fin h) :
    A.machine.position (k * A.period + r) i = k * A.rate i + min r (A.rate i) :=
  (A.synchronization (fun _ => 0) k r hr₁ hrp).2.2.1 i

/-- The read used at head `i`'s collection phase is the intended copy address. -/
theorem collection_address (Y : ℕ → ZMod 2) (k : ℕ) (i : Fin h) :
    A.machine.position (k * A.period + A.rate i) i = (k + 1) * A.rate i := by
  have H := A.synchronization Y k (A.rate i) (A.rate_pos i) (Nat.le_of_lt (A.rate_lt i))
  rw [H.2.2.1 i, Nat.min_self]
  ring

theorem partialParity_period (Y : ℕ → ZMod 2) (k : ℕ) :
    A.partialParity Y k A.period = ∑ i, Y ((k + 1) * A.rate i) := by
  simp [partialParity, A.rate_lt]

/-- Every certain wager is correct on the actual recursively copied stream. -/
theorem correct_prediction (S : ℕ → ZMod 2) (k : ℕ) :
    (A.machine.betState (A.transform S) ((k + 1) * A.period)).2 =
      A.transform S ((k + 1) * A.period) := by
  have H := A.synchronization (A.transform S) k A.period A.period_pos (le_refl _)
  have he : (k + 1) * A.period = k * A.period + A.period := by ring
  rw [he, H.2.2.2, A.partialParity_period, ← he, A.transform_copy S (by omega)]


theorem neutral_factor (Y : ℕ → ZMod 2) (k r : ℕ)
    (hr₁ : 1 ≤ r) (hrp : r < A.period) :
    A.machine.factor (A.machine.betState Y (k * A.period + r))
      (Y (k * A.period + r)) = 1 := by
  have hq := (A.synchronization Y k r hr₁ (Nat.le_of_lt hrp)).2.1
  have hbet : A.machine.bet (A.machine.betState Y (k * A.period + r))
      (Y (k * A.period + r)) = (1 / 2 : ℚ) := by
    change (if (A.machine.betState Y (k * A.period + r)).1.val = A.period then _
      else (1 / 2 : ℚ)) = _
    rw [hq, ite_eq_right (Nat.ne_of_lt hrp)]
  simp [MultiheadGambler.factor, hbet, ZMod.card]

theorem certain_factor (S : ℕ → ZMod 2) (k : ℕ) :
    A.machine.factor (A.machine.betState (A.transform S) ((k + 1) * A.period))
      (A.transform S ((k + 1) * A.period)) = 2 := by
  have he : (k + 1) * A.period = k * A.period + A.period := by ring
  have hq := (A.synchronization (A.transform S) k A.period A.period_pos (le_refl _)).2.1
  rw [← he] at hq
  have hbet : A.machine.bet
      (A.machine.betState (A.transform S) ((k + 1) * A.period))
      (A.transform S ((k + 1) * A.period)) = 1 := by
    change (if (A.machine.betState (A.transform S) ((k + 1) * A.period)).1.val = A.period then
      (if A.transform S ((k + 1) * A.period) =
        (A.machine.betState (A.transform S) ((k + 1) * A.period)).2 then 1 else 0)
      else (1 / 2 : ℚ)) = 1
    rw [hq, ite_eq_left rfl, A.correct_prediction S k, ite_eq_left rfl]
  simp [MultiheadGambler.factor, hbet, ZMod.card]

theorem capital_one (Y : ℕ → ZMod 2) : A.machine.normalizedCapital Y 1 = 1 := by
  simp [MultiheadGambler.normalizedCapital, MultiheadGambler.factor,
    MultiheadGambler.betState, machine, (Nat.ne_of_gt A.period_pos).symm, ZMod.card]

theorem capital_block (S : ℕ → ZMod 2) (k : ℕ)
    (hb : A.machine.normalizedCapital (A.transform S) (k * A.period + 1) = (2 : ℝ) ^ k)
    (r : ℕ) (hr : r < A.period) :
    A.machine.normalizedCapital (A.transform S) (k * A.period + (r + 1)) = (2 : ℝ) ^ k := by
  induction r with
  | zero => exact hb
  | succ r ih =>
    have he : k * A.period + (r + 1 + 1) = (k * A.period + (r + 1)) + 1 := by omega
    rw [he, MultiheadGambler.normalizedCapital,
      A.neutral_factor (A.transform S) k (r + 1) (by omega) hr,
      mul_one, ih (by omega)]

theorem capital_start (S : ℕ → ZMod 2) (k : ℕ) :
    A.machine.normalizedCapital (A.transform S) (k * A.period + 1) = (2 : ℝ) ^ k := by
  induction k with
  | zero => simpa using A.capital_one (A.transform S)
  | succ k ih =>
    have hb := A.capital_block S k ih (A.period - 1) (by have := A.period_pos; omega)
    rw [Nat.sub_add_cancel A.period_pos] at hb
    have he : (k + 1) * A.period = k * A.period + A.period := by ring
    rw [← he] at hb
    rw [MultiheadGambler.normalizedCapital, hb, A.certain_factor S k, pow_succ]

/-- Exact corrected capital, including the delay of the first certain wager.
The source's exponent `floor(n/p)` is one too large at positive multiples of p. -/
theorem capital_at (S : ℕ → ZMod 2) (k r : ℕ)
    (hr₁ : 1 ≤ r) (hrp : r ≤ A.period) :
    A.machine.normalizedCapital (A.transform S) (k * A.period + r) = (2 : ℝ) ^ k := by
  have hh := A.capital_block S k (A.capital_start S k) (r - 1) (by omega)
  simpa only [Nat.sub_add_cancel hr₁] using hh

theorem capital_formula (S : ℕ → ZMod 2) (n : ℕ) :
    A.machine.normalizedCapital (A.transform S) n = (2 : ℝ) ^ ((n - 1) / A.period) := by
  by_cases hn : n = 0
  · subst n
    simp [MultiheadGambler.normalizedCapital]
  · have hm := Nat.mod_lt (n - 1) A.period_pos
    have he : (n - 1) / A.period * A.period + ((n - 1) % A.period + 1) = n := by
      have hh := Nat.div_add_mod (n - 1) A.period
      rw [Nat.mul_comm] at hh
      omega
    have hh := A.capital_at S ((n - 1) / A.period) ((n - 1) % A.period + 1)
      (by omega) (by omega)
    rwa [he] at hh

end Schedule
end
end Agafonov.MultiheadRepairedMachine
