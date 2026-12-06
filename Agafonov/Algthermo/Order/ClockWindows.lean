module
public import Agafonov.Algthermo.AffineSelection
public import Mathlib.Data.Int.Interval
@[expose] public section

/-!
# Finite descriptions of bounded-increment clock windows

For the effective patches of item 7, Lemma C, a bounded-increment
integer clock contributes only logarithmic information to a block.
-/

namespace Agafonov.Algthermo.Order

open scoped BigOperators

/-- A clock with increments read from a finite-valued tape. -/
def ClockIncrements {A : Type*} (x : ℕ → A) (step : A → ℤ) (clock : ℕ → ℤ) : Prop :=
  ∀ t, clock (t + 1) = clock t + step (x t)

/-- The clock position is the initial value plus the sum of its trace increments. -/
theorem clock_position_eq_sum {A : Type*} {x : ℕ → A} {step : A → ℤ} {clock : ℕ → ℤ}
    (h : ClockIncrements x step clock) (t i : ℕ) :
    clock (t + i) = clock t + ∑ j ∈ Finset.range i, step (x (t + j)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show t + (i + 1) = (t + i) + 1 by omega, h, ih, Finset.sum_range_succ, add_assoc]

/-- A uniform step bound controls the clock displacement on any window. -/
theorem abs_clock_displacement_le {A : Type*} {x : ℕ → A} {step : A → ℤ} {clock : ℕ → ℤ}
    (h : ClockIncrements x step clock) {D : ℕ} (hD : ∀ a, |step a| ≤ (D : ℤ))
    (t i : ℕ) : |clock (t + i) - clock t| ≤ (D : ℤ) * (i : ℤ) := by
  rw [clock_position_eq_sum h, add_sub_cancel_left]
  calc
    _ ≤ ∑ j ∈ Finset.range i, |step (x (t + j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range i, (D : ℤ) := Finset.sum_le_sum fun _ _ => hD _
    _ = _ := by simp [mul_comm]

/-- Store the clock exactly when it can reach zero within the window.
The missing case represents all initial values too far from zero. -/
def clockWindowCode (D R : ℕ) (z : ℤ) : Option (Fin (2 * D * R + 1)) :=
  if h : -(D : ℤ) * R ≤ z ∧ z ≤ (D : ℤ) * R then
    some ⟨(z + (D : ℤ) * R).toNat, by
      have ht : 0 ≤ z + (D : ℤ) * R := by linarith [h.1]
      have hz : ((z + (D : ℤ) * R).toNat : ℤ) < ((2 * D * R + 1 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg ht]
        push_cast
        linarith [h.2]
      exact_mod_cast hz⟩
  else none

/-- Reconstruct a window of zero tests from its trace and initial clock code. -/
def clockZeroWindow {A : Type*} (step : A → ℤ) {D R : ℕ}
    (code : Option (Fin (2 * D * R + 1))) (w : Fin R → A) (i : Fin R) : Bool :=
  match code with
  | none => false
  | some v =>
    decide ((v.val : ℤ) - (D : ℤ) * R +
      ∑ j ∈ Finset.univ.filter (fun j : Fin R => j < i), step (w j) = 0)

/-- The clipped initial code and the trace recover every zero test in the window. -/
theorem clockZeroWindow_eq {A : Type*} {x : ℕ → A} {step : A → ℤ} {clock : ℕ → ℤ}
    (h : ClockIncrements x step clock) {D : ℕ} (hD : ∀ a, |step a| ≤ (D : ℤ))
    (R t : ℕ) (i : Fin R) :
    clockZeroWindow step (clockWindowCode D R (clock t)) (fun j => x (t + j.val)) i =
      decide (clock (t + i.val) = 0) := by
  classical
  unfold clockWindowCode
  split_ifs with H
  · have hz : 0 ≤ clock t + (D : ℤ) * R := by linarith [H.1]
    simp only [clockZeroWindow, Int.toNat_of_nonneg hz, add_sub_cancel_right]
    have hsum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin R => j < i), step (x (t + j.val))) =
          ∑ j ∈ Finset.range i.val, step (x (t + j)) := by
      let U := Finset.univ.filter (fun j : Fin R => j < i)
      have hu : U.image Fin.val = Finset.range i.val := by
        ext j
        constructor
        · intro hj
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
        · intro hj
          have hj' := Finset.mem_range.mp hj
          exact Finset.mem_image.mpr ⟨⟨j, hj'.trans i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
      rw [← hu, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
    rw [hsum, ← clock_position_eq_sum h]
  · simp only [clockZeroWindow]
    apply Eq.symm
    apply decide_eq_false_iff_not.mpr
    intro he
    have hh := abs_clock_displacement_le h hD t i.val
    rw [he, zero_sub, abs_neg] at hh
    apply H
    have hi : (i.val : ℤ) ≤ (R : ℤ) := by exact_mod_cast i.isLt.le
    have hhi := hh.trans (mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg D))
    have hh' := abs_le.mp hhi
    simpa only [neg_mul] using hh'

end Agafonov.Algthermo.Order
