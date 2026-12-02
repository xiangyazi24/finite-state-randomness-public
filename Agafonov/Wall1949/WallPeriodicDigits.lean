import Agafonov.Wall1949.WallDigitExtraction

/-!
# The recurring radix word and its real

Wall (1949), Section 2, lines 22–24, uses the real whose radix-`r` digits
recur as `0, 1, ..., r - 1` to separate Class I from Class II. This module
defines the digit stream `n ↦ n mod r`, its real through the positional
realization `wallDigitsReal`, and proves that the canonical digits of that
real are exactly the recurring word: the stream has a zero digit at every
multiple of `r`, so it is never eventually the maximal digit.
-/

namespace Agafonov.Wall1949

/-- The recurring radix word `0, 1, ..., r - 1`, read as a zero-based
digit stream. Wall (1949), Section 2, lines 22–24. -/
def wallPeriodicDigits (r : ℕ) (hr : 2 ≤ r) : ℕ → Fin r :=
  fun n => ⟨n % r, Nat.mod_lt _ (by omega)⟩

/-- The real whose radix-`r` digits recur as `0, 1, ..., r - 1`.
Wall (1949), Section 2, lines 22–24. -/
noncomputable def wallPeriodicReal (r : ℕ) (hr : 2 ≤ r) : ℝ :=
  wallDigitsReal r hr (wallPeriodicDigits r hr)

/-- The recurring word has a nonmaximal digit at every multiple of the
radix. -/
theorem wallPeriodicDigits_not_eventually_max (r : ℕ) (hr : 2 ≤ r) :
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (wallPeriodicDigits r hr j).val < r - 1 := by
  intro N
  refine ⟨r * N, ?_, ?_⟩
  · nlinarith
  · show (r * N) % r < r - 1
    rw [Nat.mul_mod_right]
    omega

/-- The canonical radix-`r` digits of `wallPeriodicReal r hr` are the
recurring word. Wall (1949), Section 2, lines 22–24. -/
theorem wallDigit_wallPeriodicReal (r : ℕ) (hr : 2 ≤ r) :
    wallDigit r hr (wallPeriodicReal r hr) = wallPeriodicDigits r hr :=
  funext fun q =>
    wallDigitsReal_digit r hr (wallPeriodicDigits r hr)
      (wallPeriodicDigits_not_eventually_max r hr) q

#print axioms Agafonov.Wall1949.wallDigit_wallPeriodicReal

end Agafonov.Wall1949
