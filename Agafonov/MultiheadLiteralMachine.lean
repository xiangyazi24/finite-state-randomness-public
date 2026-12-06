module
public import Agafonov.MultiheadGambler
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! A counterexample to the literal Appendix A machine of arXiv:2509.22912v2,
not to the dimension theorem. The model's pre-read betting convention is unchanged. -/
namespace Agafonov.MultiheadLiteralMachine
open scoped BigOperators

/-- The source stream is `0^7 1 0^ω`. -/
def source (n : ℕ) : Bool := decide (n = 7)

/-- Definition 5.3 for h=1, with the explicitly specified initial bit taking priority. -/
def transformed (n : ℕ) : Bool :=
  if hn : n = 0 then source 0
  else if n % 3 = 0 then transformed (n / 3 * 2)
  else source (n / 3 * 2 + n % 3)
termination_by n
decreasing_by omega

/-- The displayed movement/betting tables specialized to p₁=2 and p₂=3. -/
def literal : MultiheadGambler Bool (Fin 4) (Fin 5) 1 where
  alphabet_card := by decide
  nextPosition t := ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  nextBet q v _ :=
    if q = 0 then 1 else if q = 1 then 2 else if q = 2 then
      if v 0 then 3 else 4
    else 1
  move t _ := decide (t.val ≠ 2)
  bet q a := if q = 3 then (if a then 1 else 0)
    else if q = 4 then (if a then 0 else 1) else 1 / 2
  bet_nonneg := by
    intro q a
    fin_cases q <;> cases a <;> decide +kernel
  bet_sum := by
    intro q
    fin_cases q <;> norm_num [Fintype.sum_bool]
  startPosition := 0
  startBet := 0
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

theorem reference_bit : transformed 10 = true := by decide +kernel
theorem wrong_reference_bit : transformed 11 = false := by decide +kernel
theorem actual_bit : transformed 15 = true := by decide +kernel

theorem position_before_update : literal.position 14 0 = 11 := by decide +kernel
theorem bet_state_before_update : literal.betState transformed 14 = 2 := by decide +kernel
theorem losing_bet_state : literal.betState transformed 15 = 4 := by decide +kernel

/-- The literal machine stakes no capital on the actual bit at index 15. -/
theorem losing_probability : literal.bet (literal.betState transformed 15) (transformed 15) = 0 := by
  rw [losing_bet_state, actual_bit]
  decide +kernel

/-- Accordingly its normalized capital after 16 symbols is zero. -/
theorem capital_zero : literal.normalizedCapital transformed 16 = 0 := by
  rw [MultiheadGambler.normalizedCapital]
  simp only [MultiheadGambler.factor, losing_probability, Rat.cast_zero, mul_zero]

/-- The displayed capital formula is false for this stream and prefix length. -/
theorem displayed_capital_formula_false :
    literal.normalizedCapital transformed 16 ≠ (2 : ℝ) ^ (16 / 3 : ℕ) := by
  rw [capital_zero]
  norm_num

end Agafonov.MultiheadLiteralMachine
