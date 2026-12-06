module
public import Agafonov.Wall1949.WallFourierConverse
public import Agafonov.Wall1949.WallVanDerCorput
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Wall's difference criterion

This module proves the Koksma difference criterion quoted in
D. D. Wall, *Normal Numbers* (1949), Section 3: if all positive-lag
difference sequences are uniformly distributed modulo one,
then the original sequence is uniformly distributed modulo one.

The proof combines the two directions of Weyl's criterion with
the complex van der Corput limit inequality. All observations
use Wall's one-based indexing convention.
-/

open Filter Topology
open scoped BigOperators ComplexConjugate

namespace Agafonov.Wall1949

/-- The integer Fourier character of the one-based observation,
indexed by the zero-based sum variable. -/
private noncomputable def wallKoksmaChar
    (f : ℕ → ℝ) (m : ℤ) (j : ℕ) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I * (m : ℂ) * (f (j + 1) : ℂ))

/-- Each Fourier phase is a real scalar times the imaginary unit. -/
private theorem wallKoksma_phase_imag (m : ℤ) (y : ℝ) :
    2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ) =
      ((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- Conjugation negates the purely imaginary Fourier phase. -/
private theorem wallKoksma_phase_conj (m : ℤ) (y : ℝ) :
    conj (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)) =
      -(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)) := by
  rw [wallKoksma_phase_imag]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The conjugate Fourier character is its negative-phase exponential. -/
private theorem wallKoksma_char_conj (m : ℤ) (y : ℝ) :
    (starRingEnd ℂ)
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) := by
  rw [← Complex.exp_conj]
  exact congrArg Complex.exp (wallKoksma_phase_conj m y)

/-- Every term of a Weyl character has norm one. -/
private theorem wallKoksma_char_norm
    (f : ℕ → ℝ) (m : ℤ) (j : ℕ) :
    ‖wallKoksmaChar f m j‖ = 1 := by
  unfold wallKoksmaChar
  rw [wallKoksma_phase_imag]
  exact Complex.norm_exp_ofReal_mul_I _

/-- A lag correlation is exactly a Fourier character of the
positive-lag difference sequence. -/
private theorem wallKoksma_char_pair
    (f : ℕ → ℝ) (m : ℤ) (h j : ℕ) :
    wallKoksmaChar f m (j + h) *
      (starRingEnd ℂ) (wallKoksmaChar f m j) =
        wallKoksmaChar (fun t : ℕ => f (t + h) - f t) m j := by
  unfold wallKoksmaChar
  rw [wallKoksma_char_conj m (f (j + 1)), ← Complex.exp_add]
  congr 1
  have hindex : j + h + 1 = j + 1 + h := by omega
  rw [hindex]
  push_cast
  ring

/-- The truncated van der Corput correlation sum is the Weyl sum
of the difference sequence, with the same number of terms. -/
private theorem wallKoksma_corr_sum
    (f : ℕ → ℝ) (m : ℤ) (h N : ℕ) :
    (∑ j ∈ Finset.range (N - h),
      wallKoksmaChar f m (j + h) *
        (starRingEnd ℂ) (wallKoksmaChar f m j)) =
      wallWeylSum (fun t : ℕ => f (t + h) - f t) m (N - h) := by
  unfold wallWeylSum
  apply Finset.sum_congr rfl
  intro j _
  exact wallKoksma_char_pair f m h j

/-- Subtracting a fixed lag preserves divergence of
the natural-number index to infinity. -/
private theorem wallKoksma_sub_atTop (h : ℕ) :
    Tendsto (fun N : ℕ => N - h) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b + h)] with N hN
  omega

/-- Dividing a truncated Fourier sum by the full length,
rather than the shorter length, preserves convergence to zero. -/
private theorem wallKoksma_truncated_average
    (g : ℕ → ℝ) (m : ℤ) (h : ℕ)
    (havg : Tendsto
      (fun K : ℕ => wallWeylSum g m K / (K : ℂ)) atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ => wallWeylSum g m (N - h) / (N : ℂ))
      atTop (𝓝 0) := by
  have hshort : Tendsto
      (fun N : ℕ =>
        ‖wallWeylSum g m (N - h) / ((N - h : ℕ) : ℂ)‖)
      atTop (𝓝 (0 : ℝ)) := by
    have ht := (havg.comp (wallKoksma_sub_atTop h)).norm
    simpa only [norm_zero, Function.comp_def] using ht
  have hnorm : Tendsto
      (fun N : ℕ => ‖wallWeylSum g m (N - h) / (N : ℂ)‖)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hshort
    · exact Eventually.of_forall (fun N => norm_nonneg
        (wallWeylSum g m (N - h) / (N : ℂ)))
    · filter_upwards [eventually_gt_atTop h] with N hN
      have hKpos : 0 < N - h := Nat.sub_pos_of_lt hN
      have hKreal : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by
        exact_mod_cast hKpos
      have hKNreal : (((N - h : ℕ) : ℝ)) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le N h)
      simpa only [norm_div, Complex.norm_natCast] using
        (div_le_div_of_nonneg_left
          (norm_nonneg (wallWeylSum g m (N - h)))
          hKreal hKNreal)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Wall (1949), Section 3, quoted Koksma difference criterion.
Uniform distribution of every positive-lag difference sequence
implies uniform distribution of the original sequence. -/
theorem wallUD_of_differences (f : ℕ → ℝ)
    (hdiff : ∀ h : ℕ, 1 ≤ h →
      WallUD (fun j : ℕ => f (j + h) - f j)) :
    WallUD f := by
  apply wallUD_of_weyl f
  intro m hm
  have hnorm (j : ℕ) :
      ‖wallKoksmaChar f m j‖ ≤ (1 : ℝ) :=
    le_of_eq (wallKoksma_char_norm f m j)
  have hcorr (h : ℕ) (hh : 1 ≤ h) :
      Tendsto
        (fun N : ℕ =>
          (∑ j ∈ Finset.range (N - h),
            wallKoksmaChar f m (j + h) *
              (starRingEnd ℂ) (wallKoksmaChar f m j)) / (N : ℂ))
        atTop (𝓝 0) := by
    have hforward :
        Tendsto
          (fun K : ℕ =>
            wallWeylSum (fun t : ℕ => f (t + h) - f t) m K /
              (K : ℂ))
          atTop (𝓝 0) :=
      wallUD_weyl_forward
        (fun t : ℕ => f (t + h) - f t) (hdiff h hh) m hm
    have htruncated :=
      wallKoksma_truncated_average
        (fun t : ℕ => f (t + h) - f t) m h hforward
    have heq :
        (fun N : ℕ =>
          (∑ j ∈ Finset.range (N - h),
            wallKoksmaChar f m (j + h) *
              (starRingEnd ℂ) (wallKoksmaChar f m j)) / (N : ℂ)) =
        (fun N : ℕ =>
          wallWeylSum (fun t : ℕ => f (t + h) - f t) m (N - h) /
            (N : ℂ)) := by
      funext N
      rw [wallKoksma_corr_sum]
    rw [heq]
    exact htruncated
  change Tendsto
    (fun N : ℕ =>
      (∑ j ∈ Finset.range N, wallKoksmaChar f m j) / (N : ℂ))
    atTop (𝓝 0)
  exact wall_vanDerCorput_limit
    (wallKoksmaChar f m) 1 hnorm hcorr

end Agafonov.Wall1949
