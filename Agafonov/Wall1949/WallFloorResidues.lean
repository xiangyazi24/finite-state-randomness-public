import Agafonov.Wall1949.WallPrescribedIntervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribing floor residues along a real exponential orbit

The second corollary of Theorem 4 in D. D. Wall, *Normal Numbers*
(1949), Part One, is obtained from positive prescribed open intervals.
For a negative coefficient, the positive target residue must be
reflected by the map sending b to -b - 1.
-/

namespace Agafonov.Wall1949

/-- Off the integers, reflection changes the integer floor by one.
This is the signed floor identity used in Wall's second corollary
to Theorem 4 (Part One, pp. 12–13). -/
theorem wall_floor_neg_of_noninteger
    (y : ℝ) (hy : y ≠ (Int.floor y : ℝ)) :
    Int.floor (-y) = -Int.floor y - 1 := by
  have hlo : (Int.floor y : ℝ) < y :=
    lt_of_le_of_ne (Int.floor_le y) hy.symm
  have hhi : y < (Int.floor y : ℝ) + 1 :=
    Int.lt_floor_add_one y
  apply Int.floor_eq_iff.mpr
  constructor
  · push_cast
    linarith
  · push_cast
    linarith

/-- An open residue cell for the fractional part of x/c determines
the exact floor of x, including strict nonintegrality. -/
private theorem floor_of_open_residue_cell
    (c r : ℕ) (hc : 0 < c) (x : ℝ)
    (hlo : (r : ℝ) / (c : ℝ) <
      Int.fract (x / (c : ℝ)))
    (hhi : Int.fract (x / (c : ℝ)) <
      ((r : ℝ) + 1) / (c : ℝ)) :
    Int.floor x =
      (c : ℤ) * Int.floor (x / (c : ℝ)) + (r : ℤ) ∧
      x ≠ (Int.floor x : ℝ) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcne : (c : ℝ) ≠ 0 := ne_of_gt hcR
  have hleft : (r : ℝ) <
      (c : ℝ) * Int.fract (x / (c : ℝ)) := by
    have h := (div_lt_iff₀ hcR).mp hlo
    nlinarith
  have hright :
      (c : ℝ) * Int.fract (x / (c : ℝ)) < (r : ℝ) + 1 := by
    have h := (lt_div_iff₀ hcR).mp hhi
    nlinarith
  have hx :
      x = (c : ℝ) * (Int.floor (x / (c : ℝ)) : ℝ) +
        (c : ℝ) * Int.fract (x / (c : ℝ)) := by
    calc
      x = (x / (c : ℝ)) * (c : ℝ) :=
        (div_mul_cancel₀ x hcne).symm
      _ = (c : ℝ) * (x / (c : ℝ)) := by ring
      _ = (c : ℝ) *
          ((Int.floor (x / (c : ℝ)) : ℝ) +
            Int.fract (x / (c : ℝ))) := by
        rw [Int.floor_add_fract]
      _ = _ := by ring
  have hlow :
      (c : ℝ) * (Int.floor (x / (c : ℝ)) : ℝ) +
        (r : ℝ) < x := by
    nlinarith [hx, hleft]
  have hupp :
      x < (c : ℝ) * (Int.floor (x / (c : ℝ)) : ℝ) +
        (r : ℝ) + 1 := by
    nlinarith [hx, hright]
  have hfloor :
      Int.floor x =
        (c : ℤ) * Int.floor (x / (c : ℝ)) + (r : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        using hlow.le
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        using hupp
  refine ⟨hfloor, ?_⟩
  intro heq
  have hcast :
      (Int.floor x : ℝ) =
        (c : ℝ) * (Int.floor (x / (c : ℝ)) : ℝ) +
          (r : ℝ) := by
    simp only [hfloor, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linarith

/-- Positivity and an open fractional-part cell yield the exact
residue modulo c and exclude all integral endpoints. -/
private theorem positive_floor_residues_infinite
    (B : ℝ) (hB : 0 < B)
    (c : ℕ) (hc : 2 ≤ c)
    (r : ℕ → ℕ) (hr : ∀ n, r n < c) :
    Set.Infinite {ρ : ℝ | 1 < ρ ∧
      ∀ n : ℕ, 1 ≤ n →
        (Int.floor (B * ρ ^ n) : ZMod c) = (r n : ZMod c) ∧
          B * ρ ^ n ≠ (Int.floor (B * ρ ^ n) : ℝ)} := by
  have hcPos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcPos
  let α : ℝ := B / (c : ℝ)
  let ε : ℝ := 1 / (c : ℝ)
  let δ : ℕ → ℝ := fun n => (r n : ℝ) / (c : ℝ)
  have hα : 0 < α := div_pos hB hcR
  have hε : 0 < ε := div_pos (by norm_num) hcR
  have hδ : ∀ n : ℕ, 1 ≤ n →
      0 ≤ δ n ∧ δ n + ε ≤ 1 := by
    intro n _hn
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hcR.le
    · have hnat : r n + 1 ≤ c := Nat.succ_le_of_lt (hr n)
      have hcast : (r n : ℝ) + 1 ≤ (c : ℝ) := by
        exact_mod_cast hnat
      calc
        δ n + ε = ((r n : ℝ) + 1) / (c : ℝ) := by
          dsimp [δ, ε]
          ring
        _ ≤ 1 := (div_le_one hcR).mpr hcast
  have hsource :=
    wall_positive_prescribed_intervals_infinite α ε hα hε δ hδ
  apply hsource.mono
  intro ρ hρ
  refine ⟨hρ.1, ?_⟩
  intro n hn
  obtain ⟨hlo, hhi⟩ := hρ.2 n hn
  have hrewrite : α * ρ ^ n =
      B * ρ ^ n / (c : ℝ) := by
    dsimp [α]
    ring
  rw [hrewrite] at hlo hhi
  have hleft :
      (r n : ℝ) / (c : ℝ) <
        Int.fract (B * ρ ^ n / (c : ℝ)) := hlo
  have hright :
      Int.fract (B * ρ ^ n / (c : ℝ)) <
        ((r n : ℝ) + 1) / (c : ℝ) := by
    calc
      Int.fract (B * ρ ^ n / (c : ℝ)) < δ n + ε := hhi
      _ = ((r n : ℝ) + 1) / (c : ℝ) := by
        dsimp [δ, ε]
        ring
  obtain ⟨hfloor, hnot⟩ :=
    floor_of_open_residue_cell c (r n) hcPos
      (B * ρ ^ n) hleft hright
  constructor
  · rw [hfloor]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, zero_add]
  · exact hnot

/-- Wall's second corollary to Theorem 4, using the reflected positive
residue -b n - 1 when the original coefficient is negative.
Every prescribed sequence is realized by infinitely many bases. -/
theorem wall_floor_residue_prescription_infinite
    (β : ℝ) (hβ : β ≠ 0)
    (c : ℕ) (hc : 2 ≤ c)
    (b : ℕ → ZMod c) :
    Set.Infinite {ρ : ℝ | 1 < ρ ∧
      ∀ n : ℕ, 1 ≤ n →
        (Int.floor (β * ρ ^ n) : ZMod c) = b n} := by
  classical
  letI : NeZero c := ⟨by omega⟩
  rcases lt_trichotomy β 0 with hneg | hzero | hpos
  · let r : ℕ → ℕ := fun n => ((-b n - 1 : ZMod c).val)
    have hr : ∀ n, r n < c := fun n => ZMod.val_lt _
    have hrepr (n : ℕ) :
        (r n : ZMod c) = -b n - 1 := by
      exact ZMod.natCast_zmod_val (-b n - 1)
    have hB : 0 < -β := neg_pos.mpr hneg
    have hsource :=
      positive_floor_residues_infinite (-β) hB c hc r hr
    apply hsource.mono
    intro ρ hρ
    refine ⟨hρ.1, ?_⟩
    intro n hn
    obtain ⟨hfloor, hnot⟩ := hρ.2 n hn
    have hnegEq :
        β * ρ ^ n = -((-β) * ρ ^ n) := by ring
    calc
      (Int.floor (β * ρ ^ n) : ZMod c) =
          ((-Int.floor ((-β) * ρ ^ n) - 1 : ℤ) : ZMod c) := by
        rw [hnegEq, wall_floor_neg_of_noninteger _ hnot]
      _ = -(Int.floor ((-β) * ρ ^ n) : ZMod c) - 1 := by
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
      _ = -(r n : ZMod c) - 1 := by rw [hfloor]
      _ = b n := by
        rw [hrepr]
        ring
  · exact (hβ hzero).elim
  · have hr : ∀ n, (b n).val < c := fun n => ZMod.val_lt _
    have hsource :=
      positive_floor_residues_infinite β hpos c hc
        (fun n => (b n).val) hr
    apply hsource.mono
    intro ρ hρ
    refine ⟨hρ.1, ?_⟩
    intro n hn
    calc
      (Int.floor (β * ρ ^ n) : ZMod c) =
          ((b n).val : ZMod c) := (hρ.2 n hn).1
      _ = b n := ZMod.natCast_zmod_val (b n)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wall_floor_neg_of_noninteger
#print axioms Agafonov.Wall1949.wall_floor_residue_prescription_infinite
