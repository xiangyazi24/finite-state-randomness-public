module
public import Agafonov.Algthermo.NullKernelProgressions
@[expose] public section

/-!
# Centering scalar Cesàro limits

The centered tests for item 7, Lemma X and Theorem P subtract the
uniform mean before averaging over a finite partition into phases.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

noncomputable section

/-- A constant factor passes through the scalar mean limit. -/
theorem scalarCesaro_mul_const {u : ℕ → ℝ} {a : ℝ}
    (H : Tendsto (scalarCesaro u) atTop (𝓝 a)) (c : ℝ) :
    Tendsto (scalarCesaro (fun t => u t * c)) atTop (𝓝 (a * c)) := by
  apply (H.mul_const c).congr
  intro N
  rw [scalarCesaro, scalarCesaro, ← Finset.sum_mul]
  ring

/-- Subtracting a constant subtracts it from the scalar mean limit. -/
theorem scalarCesaro_sub_const {u : ℕ → ℝ} {a : ℝ}
    (H : Tendsto (scalarCesaro u) atTop (𝓝 a)) (c : ℝ) :
    Tendsto (scalarCesaro (fun t => u t - c)) atTop (𝓝 (a - c)) := by
  apply (H.sub (tendsto_const_nhds (x := c))).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [scalarCesaro, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp

/-- A vanishing centered mean determines the uncentered mean. -/
theorem scalarCesaro_of_sub_const {u : ℕ → ℝ} {c : ℝ}
    (H : Tendsto (scalarCesaro (fun t => u t - c)) atTop (𝓝 0)) :
    Tendsto (scalarCesaro u) atTop (𝓝 c) := by
  have H' := H.add (tendsto_const_nhds (x := c))
  rw [zero_add] at H'
  apply H'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [scalarCesaro, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp
  ring

end

end Agafonov.Algthermo.Order
