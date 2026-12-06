module
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# An atom bound for fair counting clocks

The lag estimate of the flag-and-copy source (Selection-based multi-head
Kamae–Weiss, §3.7.2) bounds a waiting-time atom by a binomial atom.
The central binomial recursion gives a uniform square-root bound without
an asymptotic approximation to factorials.
-/

namespace Agafonov.Algthermo.Heads

private noncomputable def centralMass (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

private theorem centralMass_sq (n : ℕ) : centralMass n ^ 2 * (n + 1 : ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [centralMass]
  | succ n ih =>
    have hform : centralMass (n+1) = ((2*(n:ℝ)+1)/(2*((n:ℝ)+1))) * centralMass n := by
      have h := Nat.succ_mul_centralBinom_succ n
      have hr : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) =
          2*(2*(n:ℝ)+1)*(n.centralBinom : ℝ) := by exact_mod_cast h
      unfold centralMass
      rw [pow_succ]
      field_simp
      nlinarith only [hr]
    have hfactor : ((2*(n:ℝ)+1)/(2*((n:ℝ)+1)))^2 * ((n:ℝ)+2) ≤ (n:ℝ)+1 := by
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : (0:ℝ) < (2*((n:ℝ)+1))^2)).2
      nlinarith only [show 0 ≤ (n : ℝ) by positivity]
    rw [hform, Nat.cast_succ, mul_pow]
    have hmul := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (centralMass n))
    nlinarith only [hmul, ih]

private theorem fair_atom_even (n j : ℕ) :
    ((2*n).choose j : ℝ) / 2^(2*n) ≤ centralMass n := by
  have h : ((2*n).choose j : ℝ) ≤ (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.choose_le_centralBinom j n
  rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
  exact div_le_div_of_nonneg_right h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n)

private theorem fair_atom_odd (n j : ℕ) :
    ((2*n+1).choose j : ℝ) / 2^(2*n+1) ≤ centralMass n := by
  have h : (2*n+1).choose j ≤ 2*n.centralBinom := by
    cases j with
    | zero =>
      rw [Nat.choose_zero_right]
      have := Nat.centralBinom_pos n
      omega
    | succ j =>
      rw [Nat.choose_succ_succ]
      have h₁ := Nat.choose_le_centralBinom j n
      have h₂ := Nat.choose_le_centralBinom j.succ n
      omega
  have hR : ((2*n+1).choose j : ℝ) ≤ 2*(n.centralBinom : ℝ) := by exact_mod_cast h
  rw [pow_succ, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
  unfold centralMass
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (2 * (n.centralBinom : ℝ)) * 4^n :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by ring

/-- Every atom of `m` fair Bernoulli trials is at most `√(2/(m+1))`.
This bound includes empty trials and indices outside the support. -/
theorem fair_binomial_atom_le (m j : ℕ) :
    (m.choose j : ℝ) / 2^m ≤ Real.sqrt (2 / (m+1 : ℝ)) := by
  let n := m/2
  have hrepr : m = 2*n ∨ m = 2*n+1 := by dsimp [n]; omega
  have ha : (m.choose j : ℝ) / 2^m ≤ centralMass n := by
    rcases hrepr with h | h
    · simpa only [h] using fair_atom_even n j
    · simpa only [h] using fair_atom_odd n j
  have hm : 0 < (m+1 : ℝ) := by positivity
  have hmn : (m+1 : ℝ) ≤ 2*((n:ℝ)+1) := by
    exact_mod_cast (show m+1 ≤ 2*(n+1) by dsimp [n]; omega)
  have hp : 0 ≤ (m.choose j : ℝ) / 2^m := by positivity
  have hs : ((m.choose j : ℝ) / 2^m)^2 ≤ centralMass n^2 := by gcongr
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ centralMass n^2 * (m+1 : ℝ) := by gcongr
    _ ≤ centralMass n^2 * (2*((n:ℝ)+1)) := by gcongr
    _ = 2*(centralMass n^2*((n:ℝ)+1)) := by ring
    _ ≤ 2 := by linarith [centralMass_sq n]

end Agafonov.Algthermo.Heads
