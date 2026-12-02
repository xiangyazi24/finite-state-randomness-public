import Agafonov.Wall1949.WallCycleRealValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Digit shifts of the real associated with Wall's greedy cycle

Wall, *Normal Numbers* (1949), Part Three, Section 5, s05:76.
Multiplication by a radix power shifts the canonical digit stream.
For the periodic binary real associated with the greedy cycle, this
becomes a cyclic rotation modulo the period length. The general shift
identity is proved for every real input, including radix rationals;
the floor-modulo convention fixes their terminating expansion.
-/

namespace Agafonov.Wall1949

/-- Multiplying a real by a radix power shifts its canonical digits.
The proof separates the integer part of the original real, then removes
the integer contribution of the scaled fractional part modulo the radix.
Wall (1949), Part Three, Section 5, s05:76. -/
theorem wallDigit_pow_mul (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (p k : ℕ) :
    wallDigit r hr ((r : ℝ) ^ p * x) k =
      wallDigit r hr x (k + p) := by
  apply Fin.ext
  let f : ℝ := Int.fract x
  let z : ℝ := (r : ℝ) ^ p * f
  have hf_nonneg : 0 ≤ f := by
    exact Int.fract_nonneg x
  have hx : x = (Int.floor x : ℝ) + f := by
    dsimp [f]
    exact (Int.floor_add_fract x).symm
  have hscaled_x :
      (r : ℝ) ^ p * x =
        z + ((r ^ p * Int.floor x : ℤ) : ℝ) := by
    calc
      (r : ℝ) ^ p * x =
          (r : ℝ) ^ p * ((Int.floor x : ℝ) + f) :=
        congrArg (fun y : ℝ => (r : ℝ) ^ p * y) hx
      _ = z + ((r ^ p * Int.floor x : ℤ) : ℝ) := by
        dsimp [z, f]
        push_cast
        ring
  have hfract :
      Int.fract ((r : ℝ) ^ p * x) = Int.fract z := by
    rw [hscaled_x, Int.fract_add_intCast]
  have hz_nonneg : 0 ≤ z :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) p) hf_nonneg
  have hnat_floor :
      (Nat.floor z : ℝ) = (Int.floor z : ℝ) :=
    natCast_floor_eq_intCast_floor hz_nonneg
  have hdecomp :
      z = (Nat.floor z : ℝ) + Int.fract z := by
    calc
      z = (Int.floor z : ℝ) + Int.fract z :=
        (Int.floor_add_fract z).symm
      _ = (Nat.floor z : ℝ) + Int.fract z := by
        rw [← hnat_floor]
  have hfirst_nonneg :
      0 ≤ (r : ℝ) ^ (k + 1) * Int.fract z :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) _) (Int.fract_nonneg z)
  have hscaled_decomp :
      (r : ℝ) ^ (k + 1) * z =
        (r : ℝ) ^ (k + 1) * Int.fract z +
          ((r ^ (k + 1) * Nat.floor z : ℕ) : ℝ) := by
    calc
      (r : ℝ) ^ (k + 1) * z =
          (r : ℝ) ^ (k + 1) *
            ((Nat.floor z : ℝ) + Int.fract z) :=
        congrArg (fun y : ℝ => (r : ℝ) ^ (k + 1) * y) hdecomp
      _ = (r : ℝ) ^ (k + 1) * Int.fract z +
          ((r ^ (k + 1) * Nat.floor z : ℕ) : ℝ) := by
        push_cast
        ring
  have hfloor :
      Nat.floor ((r : ℝ) ^ (k + 1) * z) =
        Nat.floor ((r : ℝ) ^ (k + 1) * Int.fract z) +
          r ^ (k + 1) * Nat.floor z := by
    rw [hscaled_decomp,
      Nat.floor_add_natCast hfirst_nonneg (r ^ (k + 1) * Nat.floor z)]
  have hdiv : r ∣ r ^ (k + 1) * Nat.floor z := by
    refine ⟨r ^ k * Nat.floor z, ?_⟩
    rw [pow_succ]
    ring
  have hmod :
      Nat.floor ((r : ℝ) ^ (k + 1) * z) ≡
        Nat.floor ((r : ℝ) ^ (k + 1) * Int.fract z) [MOD r] := by
    rw [hfloor]
    exact Nat.add_modEq_left_iff.mpr hdiv
  have hscale :
      (r : ℝ) ^ (k + 1) * z =
        (r : ℝ) ^ (k + p + 1) * f := by
    change
      (r : ℝ) ^ (k + 1) * ((r : ℝ) ^ p * Int.fract x) =
        (r : ℝ) ^ (k + p + 1) * Int.fract x
    calc
      _ = ((r : ℝ) ^ (k + 1) * (r : ℝ) ^ p) *
          Int.fract x := by ring
      _ = (r : ℝ) ^ ((k + 1) + p) * Int.fract x := by
        rw [← pow_add]
      _ = (r : ℝ) ^ (k + p + 1) * Int.fract x := by
        rw [show k + 1 + p = k + p + 1 by omega]
  change
    Nat.floor ((r : ℝ) ^ (k + 1) *
        Int.fract ((r : ℝ) ^ p * x)) % r =
      Nat.floor ((r : ℝ) ^ (k + p + 1) *
        Int.fract x) % r
  rw [hfract, ← hscale]
  exact hmod.symm

/-- The canonical digits of Wall's periodic binary real shift exactly
under multiplication by a power of two. This is the specialization of
the general digit-shift identity and the cycle digit theorem.
Wall (1949), Part Three, Section 5, s05:76. -/
theorem wallCycleReal_pow_mul_digit (n : ℕ) (hn : 1 ≤ n)
    (p k : ℕ) :
    wallDigit 2 (by decide)
        ((2 : ℝ) ^ p * wallCycleReal n hn) k =
      wallCycleBit n hn (k + p) := by
  have htwo : 2 ≤ 2 := by omega
  change
    wallDigit 2 htwo
        ((2 : ℝ) ^ p * wallCycleReal n hn) k =
      wallCycleBit n hn (k + p)
  calc
    _ = wallDigit 2 htwo (wallCycleReal n hn) (k + p) :=
      wallDigit_pow_mul 2 htwo (wallCycleReal n hn) p k
    _ = wallCycleBit n hn (k + p) :=
      wallCycle_wallDigit n hn (k + p)

/-- Periodicity reduces every cycle digit index to its residue modulo
the cycle length. -/
private theorem wallCycleBit_mod_period (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    wallCycleBit n hn (j % (2 ^ n)) =
      wallCycleBit n hn j := by
  have hiter (q : ℕ) :
      wallCycleBit n hn (j % (2 ^ n) + 2 ^ n * q) =
        wallCycleBit n hn (j % (2 ^ n)) := by
    induction q with
    | zero =>
        simp
    | succ q ih =>
        have hindex :
            j % (2 ^ n) + 2 ^ n * (q + 1) =
              (j % (2 ^ n) + 2 ^ n * q) + 2 ^ n := by
          rw [Nat.mul_succ, Nat.add_assoc]
        rw [hindex]
        rw [wallCycleBit_periodic n hn (j % (2 ^ n) + 2 ^ n * q)]
        exact ih
  have hdecomp :
      j % (2 ^ n) + 2 ^ n * (j / (2 ^ n)) = j :=
    Nat.mod_add_div j (2 ^ n)
  calc
    wallCycleBit n hn (j % (2 ^ n)) =
        wallCycleBit n hn (j % (2 ^ n) + 2 ^ n * (j / (2 ^ n))) :=
      (hiter (j / (2 ^ n))).symm
    _ = wallCycleBit n hn j := by
      rw [hdecomp]

/-- The shifted digits of Wall's periodic real are a cyclic rotation:
for a starting position within one period, the shifted position is
reduced modulo the period. Wall (1949), Part Three, Section 5, s05:76. -/
theorem wallCycleReal_pow_mul_digit_cyclic (n : ℕ) (hn : 1 ≤ n)
    (p k : ℕ) :
    wallDigit 2 (by decide)
        ((2 : ℝ) ^ p * wallCycleReal n hn) k =
      wallCycleBit n hn ((k + p) % 2 ^ n) := by
  calc
    wallDigit 2 (by decide)
        ((2 : ℝ) ^ p * wallCycleReal n hn) k =
      wallCycleBit n hn (k + p) :=
        wallCycleReal_pow_mul_digit n hn p k
    _ = wallCycleBit n hn ((k + p) % 2 ^ n) :=
      (wallCycleBit_mod_period n hn (k + p)).symm

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallDigit_pow_mul
#print axioms Agafonov.Wall1949.wallCycleReal_pow_mul_digit
#print axioms Agafonov.Wall1949.wallCycleReal_pow_mul_digit_cyclic
