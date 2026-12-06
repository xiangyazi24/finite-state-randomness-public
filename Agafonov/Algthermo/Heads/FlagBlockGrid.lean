module
public import Agafonov.Algthermo.Heads.CopyLagSchedule
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-!
# The logarithmic-square block grid

The flag-and-copy proof of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) uses deterministic blocks whose lengths are squares of the
logarithmic phase number. They dominate every logarithmic
configuration-union cost and vanish relative to the current cutoff.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology

/-- Block length in physical pairs at a grid boundary. -/
def flagBlockLength (n : ℕ) : ℕ := (copyPhase n+1)^2

/-- Boundary positions on the clock of physical pairs. -/
def flagBlockStart : ℕ → ℕ
  | 0 => 2
  | k+1 => flagBlockStart k + flagBlockLength (flagBlockStart k)

/-- The fixed boundaries are strictly increasing. -/
theorem flagBlockStart_strictMono : StrictMono flagBlockStart := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [flagBlockStart]
  exact Nat.lt_add_of_pos_right (by unfold flagBlockLength; positivity)

/-- No one block has asymptotically positive relative length. -/
theorem flagBlockLength_sublinear :
    Tendsto (fun n : ℕ => (flagBlockLength n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Filter.Eventually.of_forall (fun n => hc.trans_le (by positivity))
  · intro c hc
    filter_upwards [copyLagSchedule_sublinear (c/2) (by positivity),eventually_ge_atTop (1 : ℕ)]
      with n hn hn₀
    have hlen : flagBlockLength n ≤ copyLagSchedule n := by
      unfold flagBlockLength copyLagSchedule
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    apply (div_lt_iff₀ hp).mpr
    have h := (Nat.cast_le.mpr hlen).trans hn
    nlinarith only [h,mul_pos hc hp]

private theorem log_phase_upper (n : ℕ) :
    Real.log ((n : ℝ)+1) ≤ (copyPhase n+1 : ℕ)*Real.log 2 := by
  have h := (copyPhase_bounds n).2
  have hR : (n : ℝ)+1 ≤ (2 : ℝ)^(copyPhase n+1) := by exact_mod_cast h.le
  have H := Real.log_le_log (by positivity : 0 < (n : ℝ)+1) hR
  rw [Real.log_pow] at H
  exact H

private theorem poly_grid_tail (p : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ)+1)^p * Real.exp (-δ*(flagBlockLength n : ℝ)) ≤ 1/((n : ℝ)+1)^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (((p : ℝ)+2)*Real.log 2/δ)
  filter_upwards [copyPhase_tendsto.eventually (eventually_ge_atTop J)] with n hn
  let j := copyPhase n+1
  let x : ℝ := (n : ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hJj : (J : ℝ) ≤ j := by exact_mod_cast hn.trans (Nat.le_succ _)
  have hlarge := (div_lt_iff₀ hδ).1 (hJ.trans_le hJj)
  have hlog : Real.log x ≤ (j : ℝ)*Real.log 2 := log_phase_upper n
  have H : ((p : ℝ)+2)*Real.log x ≤ δ*(j : ℝ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (p : ℝ)+2)
    have h₂ := mul_le_mul_of_nonneg_right hlarge.le hj
    nlinarith only [h₁,h₂]
  change x^p * Real.exp (-δ*(flagBlockLength n : ℝ)) ≤ 1/x^2
  apply (le_div_iff₀ (pow_pos hx _)).2
  have heq : x^p * Real.exp (-δ*(flagBlockLength n : ℝ)) * x^2 =
      Real.exp (((p : ℝ)+2)*Real.log x - δ*(j : ℝ)^2) := by
    rw [show x^p = Real.exp ((p : ℝ)*Real.log x) by
      rw [Real.exp_nat_mul, Real.exp_log hx]]
    rw [show x^2 = Real.exp ((2 : ℝ)*Real.log x) by
      change x^2 = Real.exp ((2 : ℕ)*Real.log x)
      rw [Real.exp_nat_mul,Real.exp_log hx]]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [flagBlockLength, Nat.cast_pow, ← show j = copyPhase n+1 from rfl]
    ring
  rw [heq,← Real.exp_zero]
  exact Real.exp_le_exp.mpr (sub_nonpos.mpr H)

/-- The configuration-union probability over this grid is summable
for every polynomial exponent and every fixed positive block rate. -/
theorem flagBlock_tail_summable (p : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun k : ℕ =>
      ((flagBlockStart k : ℝ)+1)^p * Real.exp (-δ*(flagBlockLength (flagBlockStart k) : ℝ))) := by
  have he := flagBlockStart_strictMono.tendsto_atTop.eventually (poly_grid_tail p δ hδ)
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  apply (summable_nat_add_iff K).mp
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ hs
  intro k
  apply (hK (k+K) (Nat.le_add_left _ _)).trans
  have hb : (k : ℝ) ≤ flagBlockStart (k+K) := by
    exact_mod_cast (Nat.le_add_right k K).trans (flagBlockStart_strictMono.id_le (k+K))
  gcongr

end Agafonov.Algthermo.Heads
