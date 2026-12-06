module
public import Agafonov.MultiheadRepairedGrowth
public import Agafonov.MultiheadLiteralMachine
@[expose] public section

/-! Preserve the literal operational counterexample, and compare the repair on
exactly the same impulse-seven input under the standard binary encoding. -/
namespace Agafonov.MultiheadRepairedMachine
noncomputable section

def encode (b : Bool) : ZMod 2 := if b then 1 else 0

def impulseSeven (n : ℕ) : ZMod 2 := encode (MultiheadLiteralMachine.source n)

/-- The repaired generic recursion and the original regression's h=1 recursion
produce the same stream, with only the alphabet presentation changed. -/
theorem regression_stream_agrees (n : ℕ) :
    (primeSchedule 1).transform impulseSeven n = encode (MultiheadLiteralMachine.transformed n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Schedule.transform, MultiheadLiteralMachine.transformed]
    simp only [primeSchedule, prime_one]
    by_cases hn : n = 0
    · simp [hn, impulseSeven]
    · simp only [hn, ↓reduceDIte]
      by_cases hm : n % 3 = 0
      · simp only [hm, ↓reduceDIte, ↓reduceIte, Fin.sum_univ_one, Fin.val_zero, prime_zero]
        simpa only [primeSchedule, prime_one] using ih (n / 3 * 2) (by omega)
      · simp only [hm, ↓reduceDIte, ↓reduceIte]
        rfl

theorem repaired_initial_index (S : ℕ → ZMod 2) :
    (primeSchedule 1).machine.capital ((primeSchedule 1).transform S) 3 = 1 := by
  rw [Schedule.initialized_capital_formula]
  norm_num [primeSchedule, prime_one]

theorem repaired_capital_sixteen (S : ℕ → ZMod 2) :
    (primeSchedule 1).machine.capital ((primeSchedule 1).transform S) 16 = 32 := by
  rw [Schedule.initialized_capital_formula]
  norm_num [primeSchedule, prime_one]

/-- The source machine still loses on the regression input; the repaired
construction has made five successful certain bets by the same prefix length. -/
theorem literal_failure_and_repaired_success :
    MultiheadLiteralMachine.literal.normalizedCapital MultiheadLiteralMachine.transformed 16 = 0 ∧
    (primeSchedule 1).machine.capital ((primeSchedule 1).transform impulseSeven) 16 = 32 :=
  ⟨MultiheadLiteralMachine.capital_zero, repaired_capital_sixteen impulseSeven⟩

end
end Agafonov.MultiheadRepairedMachine
