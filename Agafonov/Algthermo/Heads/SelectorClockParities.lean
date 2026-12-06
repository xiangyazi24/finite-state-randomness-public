module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Inverting a common retained-count drift

The paired clocks in *Selection-based multi-head Kamae–Weiss*
(§3.14) retain opposite rank parities. Their physical elapsed
times have the same linear drift in the shared-rank index.
-/

namespace Agafonov.Algthermo.Heads

/-- At any two paired exits, physical retained-count deviation
bounds elapsed-time difference after translating the starting
positions. The parity offsets cost at most one retained letter. -/
theorem selectorPairedElapsedTime_le (δ D : ℝ) (hδ : 0 < δ)
    (i L T a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hL : |((2*i+a : ℕ) : ℝ)-δ*L| ≤ D)
    (hT : |((2*i+b : ℕ) : ℝ)-δ*T| ≤ D) :
    |(T : ℝ)-L| ≤ (2*D+1)/δ := by
  have haR : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have h₁ := abs_le.mp hL
  have h₂ := abs_le.mp hT
  push_cast at h₁ h₂
  rw [le_div_iff₀ hδ,← abs_of_pos hδ,← abs_mul]
  apply abs_le.mpr
  constructor
  · nlinarith only [h₁.1,h₂.2,haR,Nat.cast_nonneg (α := ℝ) b]
  · nlinarith only [h₁.2,h₂.1,hbR,Nat.cast_nonneg (α := ℝ) a]

end Agafonov.Algthermo.Heads
