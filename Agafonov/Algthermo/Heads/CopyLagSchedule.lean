module
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# A sublinear lag with dyadic constant phases

The flag-and-copy and unbalanced-selector sources of
*Selection-based multi-head Kamae–Weiss* (§§3.7 and 3.9) use a lag
constant on dyadic rank phases and polynomial in the phase number.
A block stays on one copy rule throughout the interior of a phase.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology

/-- Phase number of the `i`-th output pair, starting with phase zero. -/
def copyPhase (i : ℕ) : ℕ := Nat.log 2 (i+1)

/-- Prescribed lag in pairs on the output rank clock. -/
def copyLagSchedule (i : ℕ) : ℕ := (copyPhase i+1)^6

/-- The output-rank phase is monotone. -/
theorem copyPhase_mono : Monotone copyPhase := by
  intro i j hij
  exact Nat.log_mono_right (Nat.add_le_add_right hij 1)

/-- The scheduled lag increases only at a phase boundary. -/
theorem copyLagSchedule_mono : Monotone copyLagSchedule := by
  intro i j hij
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (copyPhase_mono hij) 1) 6

/-- The phase gives the exact dyadic bounds on the next output-pair rank. -/
theorem copyPhase_bounds (i : ℕ) : 2^copyPhase i ≤ i+1 ∧ i+1 < 2^(copyPhase i+1) :=
  ⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩

/-- The phase number tends to infinity with the output rank. -/
theorem copyPhase_tendsto : Tendsto copyPhase atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop ((2 : ℕ)^j)] with i hi
  exact (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) (by omega)).2 (by omega)

/-- The sublinear lag leaves a sublinear allowance of exceptional
odd-rank letters in the copy predictor. -/
theorem copyLagSchedule_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, (copyLagSchedule i : ℝ) ≤ ε*i := by
  have hsum : Summable (fun j : ℕ => (j : ℝ)^6*((1/2 : ℝ)^j)) :=
    summable_pow_mul_geometric_of_norm_lt_one 6 (by norm_num [Real.norm_eq_abs])
  have hz : Tendsto (fun j : ℕ => (j : ℝ)^6/(2 : ℝ)^j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, inv_pow] using hsum.tendsto_atTop_zero
  have hphase : Tendsto (fun i => copyPhase i+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp copyPhase_tendsto
  have htail := (tendsto_order.1 (hz.comp hphase)).2 (ε/4) (by positivity)
  filter_upwards [htail,eventually_ge_atTop (1 : ℕ)] with i hi hi₀
  let j := copyPhase i+1
  change (j : ℝ)^6/(2 : ℝ)^j < ε/4 at hi
  have hpow_nat : (2 : ℕ)^j ≤ 4*i := by
    rw [show j = copyPhase i+1 from rfl,pow_succ]
    have H := (copyPhase_bounds i).1
    omega
  have hpow : (2 : ℝ)^j ≤ 4*(i : ℝ) := by exact_mod_cast hpow_nat
  have hbase : 0 < (2 : ℝ)^j := by positivity
  have hi' := (div_lt_iff₀ hbase).1 hi
  rw [show copyLagSchedule i = j^6 from rfl,Nat.cast_pow]
  calc
    _ ≤ (ε/4)*(4*(i : ℝ)) := hi'.le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = _ := by ring

end Agafonov.Algthermo.Heads
