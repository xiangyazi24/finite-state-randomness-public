import Agafonov.Wall1949.WallClassThreeDivision
import Agafonov.Wall1949.WallTranslationMetric
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational operations on Wall's Class III

Wall, *Normal Numbers* (1949), Section 3, rational-operation
corollary (lines 57–62). Integer translation acts at each
integer radix r^a; nonzero rational scaling and unrestricted
rational translation then follow from integer multiplication
and nonzero-integer division.
-/

namespace Agafonov.Wall1949

/-- Adding an integer preserves Class III.
Wall (1949), Section 3, rational-operation corollary. -/
theorem wallClassIII_add_int (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (hx : WallClassIII r hr x)
    (k : ℤ) : WallClassIII r hr (x + (k : ℝ)) := by
  intro a ha
  have hbase :
      WallUD (fun j : ℕ => x * (((r ^ a : ℕ) : ℝ) ^ j)) := by
    simpa only [Nat.cast_pow, pow_mul] using hx a ha
  have htranslated :=
    (wallUD_add_integer_for_integer_base (r ^ a) x k).mpr hbase
  simpa only [Nat.cast_pow, pow_mul] using htranslated

/-- The denominator of a rational number remains nonzero
when regarded as an integer. -/
private theorem rationalDenominator_int_ne_zero (q : ℚ) :
    (q.den : ℤ) ≠ 0 := by
  exact_mod_cast (Rat.den_nz q)

/-- The denominator of a rational number remains nonzero
when regarded as a real number. -/
private theorem rationalDenominator_real_ne_zero (q : ℚ) :
    (q.den : ℝ) ≠ 0 := by
  exact_mod_cast (Rat.den_nz q)

/-- The real cast of a rational multiplier has its usual
integer-numerator and positive-denominator representation. -/
private theorem rationalMultiplier_formula (q : ℚ) (x : ℝ) :
    (q : ℝ) * x =
      ((q.num : ℝ) * x) / (q.den : ℝ) := by
  rw [Rat.cast_def]
  ring

/-- Every rational translation admits a single
integer-translation followed by integer division. -/
private theorem rationalTranslate_formula (q : ℚ) (x : ℝ) :
    x + (q : ℝ) =
      ((q.den : ℝ) * x + (q.num : ℝ)) / (q.den : ℝ) := by
  rw [Rat.cast_def]
  field_simp [rationalDenominator_real_ne_zero q]

/-- Multiplication by a nonzero rational preserves Class III.
Wall (1949), Section 3, rational-operation corollary. -/
theorem wallClassIII_rat_mul (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (hx : WallClassIII r hr x)
    (q : ℚ) (hq : q ≠ 0) :
    WallClassIII r hr ((q : ℝ) * x) := by
  have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hd : (q.den : ℤ) ≠ 0 := rationalDenominator_int_ne_zero q
  have hscaled : WallClassIII r hr ((q.num : ℝ) * x) :=
    wallClassIII_int_mul r hr x hx q.num hn
  have hdiv :
      WallClassIII r hr
        (((q.num : ℝ) * x) / (((q.den : ℤ) : ℝ))) :=
    wallClassIII_div r hr ((q.num : ℝ) * x) hscaled
      (q.den : ℤ) hd
  rw [rationalMultiplier_formula q x]
  simpa only [Int.cast_natCast] using hdiv

/-- Adding any rational, including zero, preserves Class III.
Wall (1949), Section 3, rational-operation corollary. -/
theorem wallClassIII_add_rat (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (hx : WallClassIII r hr x)
    (q : ℚ) : WallClassIII r hr (x + (q : ℝ)) := by
  have hd : (q.den : ℤ) ≠ 0 := rationalDenominator_int_ne_zero q
  have hscaled :
      WallClassIII r hr ((((q.den : ℤ) : ℝ) * x)) :=
    wallClassIII_int_mul r hr x hx (q.den : ℤ) hd
  have htranslated :
      WallClassIII r hr
        (((((q.den : ℤ) : ℝ) * x)) + (q.num : ℝ)) :=
    wallClassIII_add_int r hr _ hscaled q.num
  have hdiv :
      WallClassIII r hr
        (((((q.den : ℤ) : ℝ) * x) + (q.num : ℝ)) /
          (((q.den : ℤ) : ℝ))) :=
    wallClassIII_div r hr _ htranslated (q.den : ℤ) hd
  rw [rationalTranslate_formula q x]
  simpa only [Int.cast_natCast] using hdiv

/-- A rational affine map with nonzero slope preserves Class III.
Wall (1949), Section 3, rational-operation corollary. -/
theorem wallClassIII_rat_affine (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (hx : WallClassIII r hr x)
    (p q : ℚ) (hp : p ≠ 0) :
    WallClassIII r hr ((p : ℝ) * x + (q : ℝ)) :=
  wallClassIII_add_rat r hr ((p : ℝ) * x)
    (wallClassIII_rat_mul r hr x hx p hp) q

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallClassIII_add_int
#print axioms Agafonov.Wall1949.wallClassIII_rat_mul
#print axioms Agafonov.Wall1949.wallClassIII_add_rat
#print axioms Agafonov.Wall1949.wallClassIII_rat_affine
