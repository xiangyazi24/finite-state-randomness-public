module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
@[expose] public section

/-!
# Finite initial descriptions for clock zero tests

In the counting-clock argument of KR §2, a window of increments determines
its zero tests once the initial clock value is known up to the distance the
clock can travel in the window. The initial descriptions for finitely many
clocks therefore cost at most logarithmically many bits in the window length.
-/

namespace Agafonov.Algthermo.Affine

open scoped BigOperators Classical

/-- Exact initial values within the distance a clock can travel, with one
additional value for initial conditions too far from zero to reach it. -/
abbrev ClockInitialState (D L : ℕ) :=
  Option (Fin (2 * (D * L) + 1))

/-- Encode an initial value by shifting the interval of reachable initial
conditions to start at zero. -/
def clockInitialCode (D L : ℕ) (x : ℤ) : ClockInitialState D L :=
  if h : |x| ≤ ((D * L : ℕ) : ℤ) then
    some ⟨(x + ((D * L : ℕ) : ℤ)).toNat, by
      have hends := abs_le.mp h
      have hcast := Int.toNat_of_nonneg
        (show 0 ≤ x + ((D * L : ℕ) : ℤ) by omega)
      omega⟩
  else none

/-- The increment word records the clock steps starting at parameter `n`. -/
def clockIncrementWord (x : ℕ → ℤ) (n L : ℕ) : Fin L → ℤ :=
  fun i => x (n + (i.val + 1)) - x (n + i.val)

/-- Sum the increments before the requested index. The totalized lookup
also defines the sum when the given cutoff exceeds the word length. -/
def clockIncrementSum {L : ℕ} (δ : Fin L → ℤ) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, if h : j < L then δ ⟨j, h⟩ else 0

/-- Decode each zero test from the initial description and the increment
word. An overflowed initial condition gives the constant false word. -/
def clockZeroDecode {D L : ℕ} (c : ClockInitialState D L) (δ : Fin L → ℤ) :
    Fin L → Bool :=
  fun j => match c with
  | none => false
  | some s => decide ((s.val : ℤ) - ((D * L : ℕ) : ℤ) + clockIncrementSum δ j.val = 0)

/-- Summing the increments before a cutoff gives the exact clock change. -/
private theorem clockIncrementSum_eq (x : ℕ → ℤ) (n L r : ℕ) (hr : r ≤ L) :
    clockIncrementSum (clockIncrementWord x n L) r = x (n + r) - x n := by
  unfold clockIncrementSum
  calc
    _ = ∑ j ∈ Finset.range r, (x (n + (j + 1)) - x (n + j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [dite_eq_left ((Finset.mem_range.mp hj).trans_le hr), clockIncrementWord]
    _ = x (n + r) - x n := by
      simpa only [Nat.add_zero] using (Finset.sum_range_sub (fun j => x (n + j)) r)

/-- The magnitude of the clock displacement after `r` steps is at most
the step bound multiplied by `r`. -/
private theorem abs_clockDisplacement_le (x : ℕ → ℤ) (D n r : ℕ)
    (hx : ∀ t, |x (t + 1) - x t| ≤ (D : ℤ)) :
    |x (n + r) - x n| ≤ (D : ℤ) * (r : ℤ) := by
  rw [← clockIncrementSum_eq x n r r le_rfl]
  unfold clockIncrementSum
  calc
    _ ≤ ∑ j ∈ Finset.range r, |if h : j < r then clockIncrementWord x n r ⟨j, h⟩ else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range r, (D : ℤ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [dite_eq_left (Finset.mem_range.mp hj)]
      simpa only [clockIncrementWord, Nat.add_assoc] using hx (n + j)
    _ = (D : ℤ) * (r : ℤ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- For a clock with bounded increments, the zero word on any length-`L`
window is reproduced by its finite initial description and increment word. -/
theorem clockZeroDecode_eq (x : ℕ → ℤ) (D n L : ℕ)
    (hx : ∀ t, |x (t + 1) - x t| ≤ (D : ℤ)) :
    clockZeroDecode (clockInitialCode D L (x n)) (clockIncrementWord x n L) =
      fun j => decide (x (n + j.val) = 0) := by
  funext j
  by_cases h : |x n| ≤ ((D * L : ℕ) : ℤ)
  · have hends := abs_le.mp h
    have hstart : 0 ≤ x n + ((D * L : ℕ) : ℤ) := by omega
    simp only [clockInitialCode, dite_eq_left h, clockZeroDecode,
      clockIncrementSum_eq x n L j.val j.isLt.le, Int.toNat_of_nonneg hstart]
    have heq : x n + ((D * L : ℕ) : ℤ) - ((D * L : ℕ) : ℤ) +
        (x (n + j.val) - x n) = x (n + j.val) := by omega
    rw [heq]
  · have hdisp : |x (n + j.val) - x n| ≤ ((D * L : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      have hj : (j.val : ℤ) ≤ (L : ℤ) := by exact_mod_cast j.isLt.le
      exact (abs_clockDisplacement_le x D n j.val hx).trans
        (mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg D))
    have hnz : x (n + j.val) ≠ 0 := by
      intro hz
      rw [hz, zero_sub, abs_neg] at hdisp
      exact h hdisp
    simp only [clockInitialCode, dite_eq_right h, clockZeroDecode, hnz, decide_false]

/-- The simultaneous initial descriptions of finitely many clocks have the
product of the individual alphabet sizes. -/
theorem clockInitialState_card {I : Type*} [Fintype I] (D : I → ℕ) (L : ℕ) :
    Fintype.card (∀ i, ClockInitialState (D i) L) = ∏ i, (2 * (D i * L) + 2) := by
  simp only [Fintype.card_pi, Fintype.card_option, Fintype.card_fin, Nat.add_assoc]

/-- The log of the simultaneous initial-description alphabet is bounded by
a constant depending on the step bounds plus one log-length term per clock. -/
theorem log_clockInitialState_card_le {I : Type*} [Fintype I] (D : I → ℕ) (L : ℕ) :
    Real.log (Fintype.card (∀ i, ClockInitialState (D i) L) : ℝ) ≤
      (∑ i, Real.log ((2 * D i + 2 : ℕ) : ℝ)) +
        (Fintype.card I : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) := by
  have hpos (i : I) : 0 < ((2 * (D i * L) + 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hpos' (i : I) : 0 < ((2 * D i + 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hL : 0 < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [clockInitialState_card, Nat.cast_prod, Real.log_prod (fun i _ => (hpos i).ne')]
  calc
    (∑ i, Real.log ((2 * (D i * L) + 2 : ℕ) : ℝ)) ≤
        ∑ i, (Real.log ((2 * D i + 2 : ℕ) : ℝ) + Real.log ((L + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.log_mul (hpos' i).ne' hL.ne']
      apply Real.log_le_log (hpos i)
      rw [← Nat.cast_mul]
      apply Nat.cast_le.mpr
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, ← Nat.mul_assoc]
      omega
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Agafonov.Algthermo.Affine
