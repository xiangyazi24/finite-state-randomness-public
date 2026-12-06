module
public import Agafonov.Algthermo.Heads.SelectorClockScales
public import Agafonov.Algthermo.Heads.SelectorCorridorGate
@[expose] public section

/-!
# Geometric physical stage scales

The geometric stages of *Selection-based multi-head Kamae–Weiss*
(§3.14.15) may be taken with a square base. Their physical width
is a square, so a linear phase multiplier times its square root
gives a summable Gaussian range tail. Block lengths and rank
strides need only grow polynomially in the phase index.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology
open scoped Classical

/-- The square root of the active width of stage `j+1`, for base
`b^2`. -/
def selectorPhysicalStageRoot (b j : ℕ) : ℕ := b^(j+1)

/-- Quadratic length of a complete physical block. -/
def selectorPhysicalStageLength (j : ℕ) : ℕ := (j+1)^2

/-- A polynomial stride parameter large enough that the local
atom charge vanishes even after multiplication by a block length. -/
def selectorPhysicalStageStride (j : ℕ) : ℕ := (j+1)^14

/-- The signed range radius, a phase multiplier times the square
root of the active width. -/
def selectorPhysicalStageRadius (C b j : ℕ) : ℕ := C*(j+1)*selectorPhysicalStageRoot b j

/-- The threshold exponent absorbs any fixed polynomial-size
family of physical interfaces. -/
noncomputable def selectorPhysicalStageExponent (b e j : ℕ) : ℝ :=
  (((e : ℝ)+2)*Real.log b+1)*((j : ℝ)+1)/Real.log 2

/-- The active width for a square base is exactly the square
of the stage root. -/
theorem selectorPhysicalStageWidth_eq (b j : ℕ) :
    corridorStageWidth (b^2) (j+1) = selectorPhysicalStageRoot b j^2 := by
  unfold corridorStageWidth selectorPhysicalStageRoot
  rw [← pow_mul,← pow_mul,mul_comm]

/-- A power of a base at least two dominates the phase index. -/
theorem selectorStageIndex_le_root (b j : ℕ) (hb : 2 ≤ b) :
    j+1 ≤ selectorPhysicalStageRoot b j :=
  (Nat.lt_two_pow_self (n := j+1)).le.trans (Nat.pow_le_pow_left hb _)

/-- The polynomial/length ratio tends to zero for any integral
base at least two. -/
theorem selectorStage_poly_div_root_zero (b p : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun j : ℕ => ((j : ℝ)+1)^p/(selectorPhysicalStageRoot b j : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun j => by positivity) (fun j => ?_)
    (selectorPhase_poly_ratio_zero p)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have H : (2 : ℕ)^j ≤ selectorPhysicalStageRoot b j := by
    unfold selectorPhysicalStageRoot
    exact (Nat.pow_le_pow_left hb _).trans (pow_le_pow_right₀ (by omega : 1 ≤ b) (Nat.le_succ j))
  exact_mod_cast H

/-- A quadratic exponential tail remains summable after
multiplication by any fixed exponential envelope. -/
theorem selectorStage_expQuad_summable (b e : ℕ) (hb : 0 < b) (γ : ℝ) (hγ : 0 < γ) :
    Summable (fun j : ℕ => (b : ℝ)^(e*(j+1))*Real.exp (-γ*((j : ℝ)+1)^2)) := by
  let c := (e : ℝ)*Real.log b
  obtain ⟨J,hJ⟩ := exists_nat_gt ((c+1)/γ)
  apply (summable_nat_add_iff J).mp
  have hbase : Summable (fun j : ℕ => Real.exp (-1)^j) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun j => by positivity) ?_ hbase
  intro j
  let n := j+J
  have hlarge : c+1 ≤ γ*((n : ℝ)+1) := by
    have h := (div_lt_iff₀ hγ).mp hJ
    have H : (J : ℝ) ≤ (n : ℝ)+1 := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [mul_comm (J : ℝ) γ] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left H hγ.le)
  change (b : ℝ)^(e*(n+1))*Real.exp (-γ*((n : ℝ)+1)^2) ≤ Real.exp (-1)^j
  rw [← show Real.exp ((e*(n+1) : ℕ)*Real.log b) = (b : ℝ)^(e*(n+1)) by
    rw [Real.exp_nat_mul,Real.exp_log (Nat.cast_pos.mpr hb)],← Real.exp_add,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (n : ℝ)+1 by positivity)
  have hn : (j : ℝ) ≤ (n : ℝ)+1 := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) J]
  dsimp [c] at H
  push_cast
  nlinarith only [H,hn]

/-- The dyadic threshold cancels the exponential configuration
envelope at a summable rate. -/
theorem selectorStage_threshold_summable (b e : ℕ) (hb : 2 ≤ b) :
    Summable (fun j : ℕ => (b : ℝ)^(e*(j+1))*
      (2 : ℝ)^(-selectorPhysicalStageExponent b e j)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hbl : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have H : Summable (fun j : ℕ => Real.exp (-1)^j) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun j => by positivity) ?_ H
  intro j
  rw [← show Real.exp ((e*(j+1) : ℕ)*Real.log b) = (b : ℝ)^(e*(j+1)) by
    rw [Real.exp_nat_mul,Real.exp_log hb'],Real.rpow_def_of_pos (by norm_num),← Real.exp_add,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  unfold selectorPhysicalStageExponent
  field_simp
  push_cast
  nlinarith only [mul_nonneg hbl (show 0 ≤ (j : ℝ)+1 by positivity),Nat.cast_nonneg (α := ℝ) j]

end Agafonov.Algthermo.Heads
