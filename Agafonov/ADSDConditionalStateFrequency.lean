import Agafonov.WeightedOccupationAlmostSure
import Mathlib.Topology.Algebra.Order.Field

/-!
# Conditional state-letter frequencies

The denominator counts visits to the same pre-read state as the numerator
(`Selector.stateCount`, defined in `WeightedOccupationAlmostSure`).
The resulting conditional frequency is the corrected same-state form of
Eq. (23), p. 6, lines 979–989, of Huang, Lutz, Mayordomo, and Stull,
Asymptotic Divergences and Strong Dichotomy (2021).
-/

namespace Agafonov

open scoped BigOperators
open Filter Topology

namespace Selector

variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
private theorem stateCount_frequency_tendsto (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (x : ℕ → Fin b) (q r : Q) (π : Q → ℝ)
    (hfreq : ∀ a : Fin b,
      Tendsto (fun n : ℕ => (M.stateLetterCount x q r a n : ℝ) / n)
        atTop (𝓝 (π r * α.prob a))) :
    Tendsto (fun n : ℕ => (M.stateCount x q r n : ℝ) / n)
      atTop (𝓝 (π r)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin b))
    (fun a _ => hfreq a)
  simpa only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    ← M.stateCount_eq_sum_stateLetterCount, ← Finset.mul_sum,
    α.sum_eq_one, mul_one] using h

/-- For a weighted-normal input, the frequency of letter a among visits to
pre-read state r tends to α(a). This is the corrected conditional form of
Eq. (23), p. 6, lines 979–989, of Huang, Lutz, Mayordomo, and Stull (2021). -/
theorem normal_conditional_stateLetter_frequency (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport)
    (hM : ∀ q r, M.Reaches q r) (x : ℕ → Fin b)
    (hx : IsWeightedNormal α x) (q r : Q) (a : Fin b) :
    Tendsto (fun n : ℕ =>
      (M.stateLetterCount x q r a n : ℝ) / (M.stateCount x q r n : ℝ))
      atTop (𝓝 (α.prob a)) := by
  obtain ⟨π, _, hπpos, _, hfreq⟩ :=
    M.exists_normal_stateLetter_frequencies α hα hM
  have hden := stateCount_frequency_tendsto M α x q r π
    (fun c => hfreq x hx q r c)
  have hquotient :
      Tendsto (fun n : ℕ =>
        ((M.stateLetterCount x q r a n : ℝ) / n) /
          ((M.stateCount x q r n : ℝ) / n))
        atTop (𝓝 ((π r * α.prob a) / π r)) :=
    Filter.Tendsto.div (hfreq x hx q r a) hden (ne_of_gt (hπpos r))
  have hquotient' :
      Tendsto (fun n : ℕ =>
        ((M.stateLetterCount x q r a n : ℝ) / n) /
          ((M.stateCount x q r n : ℝ) / n))
        atTop (𝓝 (α.prob a)) := by
    simpa only [mul_div_cancel_left₀ _ (ne_of_gt (hπpos r))] using hquotient
  refine hquotient'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn0) _ _

end Selector
end Agafonov

#print axioms Agafonov.Selector.stateCount_eq_sum_stateLetterCount
#print axioms Agafonov.Selector.normal_conditional_stateLetter_frequency
