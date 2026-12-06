module
public import Agafonov.Algthermo.Affine.PhaseBoundaries
@[expose] public section

/-!
# Affine residual phase mesh

A uniform phase mesh bounds the width of each observation cell.
A truncated residual block has at most one phase cell crossing a
cutoff (note 35, §3.4.5).
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo
noncomputable section

/-- The uniform mesh on the unit interval, including its ends. -/
def phaseMesh (m : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.range (m + 1)).image (fun j : ℕ => ((j : ℝ) / (m : ℝ), 0))

/-- Any two addresses in the same mesh cell are within one step. -/
theorem phaseMesh_distance {m N s t : ℕ} (hm : 0 < m) (hN : 0 < N)
    (hs : s ≤ N)
    (h : phaseCutAgreement (exactPhaseCuts (phaseMesh m) N) s t) :
    (t : ℝ) - (s : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let q : ℝ := (s : ℝ) * (m : ℝ) / N
  let j := Nat.ceil q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqm : q ≤ (m : ℝ) := by
    apply (div_le_iff₀ hNR).mpr
    rw [mul_comm (m : ℝ) (N : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hmR.le
  have hj : j ≤ m := Nat.ceil_le.mpr hqm
  let cut : ℝ := (N : ℝ) * ((j : ℝ) / (m : ℝ))
  have hcut : cut ∈ exactPhaseCuts (phaseMesh m) N := by
    unfold exactPhaseCuts phaseMesh
    exact Finset.mem_image.mpr ⟨((j : ℝ) / (m : ℝ), 0),
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩,
      add_zero _⟩
  have hsCut : (s : ℝ) ≤ cut := by
    have hc : q ≤ (j : ℝ) := Nat.le_ceil _
    dsimp [q] at hc
    have H := (div_le_iff₀ hNR).mp hc
    have H' : (s : ℝ) ≤ ((j : ℝ) * (N : ℝ)) / (m : ℝ) :=
      (le_div_iff₀ hmR).mpr H
    simpa only [cut, mul_div_assoc, mul_comm (j : ℝ) (N : ℝ)] using H'
  have htCut := (h cut hcut).mp hsCut
  have hjlt : (j : ℝ) < q + 1 := Nat.ceil_lt_add_one hq
  have H := mul_lt_mul_of_pos_left hjlt hNR
  have hcut' : cut < (s : ℝ) + (N : ℝ) / (m : ℝ) := by
    have hx : (N : ℝ) * (q + 1) = (s : ℝ) * (m : ℝ) + (N : ℝ) := by
      dsimp [q]
      field_simp [hNR.ne']
    rw [hx] at H
    dsimp [cut]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hmR).mpr
    calc
      _ < (s : ℝ) * (m : ℝ) + (N : ℝ) := H
      _ = _ := by field_simp [hmR.ne']
  linarith

end

end Agafonov.Algthermo.Affine
