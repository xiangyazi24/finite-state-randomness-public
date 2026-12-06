module
public import Agafonov.Algthermo.BlindFeedback
@[expose] public section

/-!
# Neutral centers in the blind separator

In the physical stage of the restricted blind separator (§2.2), the
prefix `01` makes either center letter leave the toggle in phase zero
without moving the trailer. Long zero guards also separate the source
addresses of different slots.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

private theorem toggle_neutral_step (x : ℕ → Fin 2) (n : ℕ)
    (h : (toggleRun x n).1 = true) :
    toggleRun x (n+1) = (false, (toggleRun x n).2) := by
  rw [toggleRun]
  by_cases hbit : x n = 1 <;> simp [hbit,h]

/-- Either bit at a center preceded by `01` leaves the trailer fixed
and resets the phase. The equality includes the entire physical state. -/
theorem toggle_after_zero_one_neutral (x : ℕ → Fin 2) (n : ℕ)
    (h0 : x n = 0) (h1 : x (n+1) = 1) :
    toggleRun x (n+3) = (false,(toggleRun x (n+2)).2) := by
  apply toggle_neutral_step
  have hn : (toggleRun x (n+1)).1 = false := by
    rw [toggleRun]
    simp [h0]
  rw [show n+2 = n+1+1 by omega, toggleRun]
  simp [h1, hn]

private theorem toggleRun_congr_before (x y : ℕ → Fin 2) (n : ℕ)
    (h : ∀ i < n, x i = y i) : toggleRun x n = toggleRun y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toggleRun, toggleRun, ih (fun t ht => h t (ht.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

/-- Replacing the center after `01` preserves every toggle configuration,
including the configurations following the center. -/
theorem toggle_center_flip_invariant (x y : ℕ → Fin 2) (n : ℕ)
    (h0 : x n = 0) (h1 : x (n+1) = 1) (hxy : ∀ t, t ≠ n+2 → x t = y t) :
    ∀ t, toggleRun x t = toggleRun y t := by
  have hbefore : ∀ t ≤ n+2, toggleRun x t = toggleRun y t := by
    intro t ht
    apply toggleRun_congr_before
    intro i hi
    exact hxy i (by omega)
  have hfirst := hbefore (n+2) le_rfl
  have hy0 : y n = 0 := (hxy n (by omega)).symm.trans h0
  have hy1 : y (n+1) = 1 := (hxy (n+1) (by omega)).symm.trans h1
  have hcenter : toggleRun x (n+3) = toggleRun y (n+3) := by
    rw [toggle_after_zero_one_neutral x n h0 h1, toggle_after_zero_one_neutral y n hy0 hy1, hfirst]
  intro t
  by_cases hle : t ≤ n+2
  · exact hbefore t hle
  · have h : n+3 ≤ t := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => exact hcenter
    | succ d ih =>
      rw [← Nat.add_assoc, toggleRun, toggleRun, ih (by omega) (by omega), hxy (n+3+d) (by omega)]

/-- A run of `m+1` zeroes resets the phase and advances by `m` plus a
possible move at the first zero. -/
theorem toggle_zeros_position (x : ℕ → Fin 2) (n m : ℕ)
    (hz : ∀ j ≤ m, x (n+j) = 0) :
    toggleRun x (n+(m+1)) =
      (false,(toggleRun x n).2 + (!(toggleRun x n).1).toNat + m) := by
  induction m with
  | zero =>
    have h : x n = 0 := by simpa only [Nat.add_zero] using hz 0 le_rfl
    change toggleRun x (n+1) = (false,(toggleRun x n).2 + (!(toggleRun x n).1).toNat)
    rw [toggleRun]
    simp [h]
  | succ m ih =>
    have h := ih (fun j hj => hz j (Nat.le_succ_of_le hj))
    rw [show n+(m+1+1) = (n+(m+1))+1 by omega, toggleRun, h]
    simp [hz (m+1) le_rfl, Nat.add_assoc]

/-- Six zeroes followed by a one move the toggle by at least five cells
before the guarded center is read. -/
theorem toggle_guard_address_separation (x : ℕ → Fin 2) (n : ℕ)
    (hz : ∀ j ≤ 5, x (n+j) = 0) (h1 : x (n+6) = 1) :
    (toggleRun x n).2 + 5 ≤ (toggleRun x (n+7)).2 := by
  rw [show n+7 = n+6+1 by omega, toggleRun, toggle_zeros_position x n 5 hz]
  simp only [h1, ite_true, Bool.not_false]
  omega

end Agafonov.Algthermo.Heads
