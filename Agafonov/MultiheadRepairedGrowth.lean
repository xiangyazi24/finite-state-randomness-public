module
public import Agafonov.MultiheadRepairedMachine
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-! Explicit prime specialization and strong growth for the repaired machine.
These are concrete machine/stream results. Predimension infima and the paper's
hierarchy are deliberately not introduced or claimed by this module. -/
namespace Agafonov.MultiheadRepairedMachine
open scoped BigOperators
open Filter
noncomputable section

local instance : Infinite {p : ℕ | Nat.Prime p} := Nat.infinite_setOfPred_prime.to_subtype

/-- The increasing enumeration of all primes, indexed from zero.
`prime i` is the paper's `p_(i+1)`. -/
def prime (i : ℕ) : ℕ := (Nat.Subtype.orderIsoOfNat {p : ℕ | Nat.Prime p} i).val

theorem prime_prime (i : ℕ) : Nat.Prime (prime i) :=
  (Nat.Subtype.orderIsoOfNat {p : ℕ | Nat.Prime p} i).property

theorem prime_strictMono : StrictMono prime := by
  intro i j hij
  exact (Nat.Subtype.orderIsoOfNat {p : ℕ | Nat.Prime p}).strictMono hij

theorem prime_surjective : ∀ p, Nat.Prime p → ∃ i, prime i = p := by
  intro p hp
  obtain ⟨i, hi⟩ := (Nat.Subtype.orderIsoOfNat {p : ℕ | Nat.Prime p}).surjective ⟨p, hp⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem prime_zero : prime 0 = 2 := by
  obtain ⟨i, hi⟩ := prime_surjective 2 Nat.prime_two
  have hle := prime_strictMono.monotone (Nat.zero_le i)
  have hge := (prime_prime 0).two_le
  omega

theorem prime_one : prime 1 = 3 := by
  obtain ⟨i, hi⟩ := prime_surjective 3 Nat.prime_three
  have hi0 : i ≠ 0 := by intro hz; simp [hz, prime_zero] at hi
  have hle := prime_strictMono.monotone (Nat.pos_of_ne_zero hi0)
  have hgt := prime_strictMono (show 0 < 1 by decide)
  rw [prime_zero] at hgt
  norm_num at hle hgt ⊢
  omega

/-- The source's h trailing prime rates and next-prime period. -/
def primeSchedule (h : ℕ) : Schedule h where
  period := prime h
  period_pos := (prime_prime h).pos
  rate i := prime i.val
  rate_pos i := (prime_prime i.val).pos
  rate_lt i := prime_strictMono i.isLt

namespace Schedule
variable {h : ℕ} (A : Schedule h)

/-- Exact initialized capital, rather than only normalized capital. -/
theorem initialized_capital_formula (S : ℕ → ZMod 2) (n : ℕ) :
    A.machine.capital (A.transform S) n = (2 : ℝ) ^ ((n - 1) / A.period) := by
  change 1 * A.machine.normalizedCapital (A.transform S) n = _
  rw [one_mul, A.capital_formula]

/-- The source's s-gale rescaling specialized to s = 1 - 1/p + ε. -/
def gale (S : ℕ → ZMod 2) (ε : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((ε - 1 / (A.period : ℝ)) * (n : ℝ)) *
    A.machine.capital (A.transform S) n

theorem count_lower_bound {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / A.period - 1 ≤ (((n - 1) / A.period : ℕ) : ℝ) := by
  have hmod := Nat.mod_lt (n - 1) A.period_pos
  have hdecomp := Nat.div_add_mod (n - 1) A.period
  have hnat : n ≤ ((n - 1) / A.period + 1) * A.period := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n - 1) / A.period)]
    omega
  have hp : (0 : ℝ) < A.period := by exact_mod_cast A.period_pos
  have hreal : (n : ℝ) ≤ ((((n - 1) / A.period : ℕ) : ℝ) + 1) * A.period := by
    exact_mod_cast hnat
  have hh := (div_le_iff₀ hp).2 hreal
  linarith

/-- The corrected capital formula retains the intended lower bound. -/
theorem gale_lower_bound (S : ℕ → ZMod 2) (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ (ε * (n : ℝ) - 1) ≤ A.gale S ε n := by
  rw [gale, A.initialized_capital_formula, ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh := A.count_lower_bound hn
  calc
    ε * (n : ℝ) - 1 ≤ ε * (n : ℝ) - (n : ℝ) / A.period +
        (((n - 1) / A.period : ℕ) : ℝ) := by linarith
    _ = _ := by ring

/-- Strong success, expressed directly as divergence to infinity, for every
positive real epsilon and every source stream. -/
theorem gale_tendsto_atTop (S : ℕ → ZMod 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (A.gale S ε) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ => (ε * (n : ℝ) - 1) * Real.log 2) atTop atTop := by
    apply Tendsto.atTop_mul_const (Real.log_pos (by norm_num))
    simpa only [sub_eq_add_neg] using
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hexp := Real.tendsto_exp_atTop.comp hlin
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (ε * (n : ℝ) - 1)) atTop atTop := by
    convert hexp using 1
    funext n
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact A.gale_lower_bound S ε hn

end Schedule

/-- Uniform concrete endpoint for the prime construction: one machine for each
head count, working for every S and every positive ε. -/
theorem prime_construction_strong_growth (h : ℕ) (S : ℕ → ZMod 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto ((primeSchedule h).gale S ε) atTop atTop :=
  (primeSchedule h).gale_tendsto_atTop S hε

end
end Agafonov.MultiheadRepairedMachine
