import Agafonov.Wall1949.WallWeylKoksma
import Agafonov.Wall1949.WallClassThree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Division in Wall's Class II

Wall, *Normal Numbers* (1949), Section 3, Theorem 5 and its
power-of-two corollary. Division by a divisor of the radix is
handled by a shift; division by a divisor of the radix minus one
is handled directly by the difference criterion. Signed and
composite divisors are included.
-/

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- A unit-modulus Fourier character of Wall's one-based observations.
Wall (1949), Section 2, Weyl criterion. -/
private noncomputable def wallDivisionCharacter
    (f : ℕ → ℝ) (m : ℤ) (j : ℕ) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I * (m : ℂ) * (f (j + 1) : ℂ))

/-- Every Fourier character has complex norm one. -/
private theorem wallDivisionCharacter_norm
    (f : ℕ → ℝ) (m : ℤ) (j : ℕ) :
    ‖wallDivisionCharacter f m j‖ = 1 := by
  have hphase :
      2 * Real.pi * Complex.I * (m : ℂ) * (f (j + 1) : ℂ) =
        ((2 * Real.pi * (m : ℝ) * f (j + 1) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    ring
  unfold wallDivisionCharacter
  rw [hphase]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Integer multiplication of an observation changes the Fourier
frequency from m to m*c. Wall (1949), Section 2, Lemma to Theorem 2. -/
private theorem wallWeylSum_int_mul_eq
    (f : ℕ → ℝ) (c m : ℤ) (N : ℕ) :
    wallWeylSum (fun j : ℕ => (c : ℝ) * f j) m N =
      wallWeylSum f (m * c) N := by
  unfold wallWeylSum
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Complex.exp
  push_cast
  ring

/-- Nonzero integer multiplication preserves Wall uniform
distribution. Wall (1949), Section 2, Lemma to Theorem 2. -/
theorem wallUD_int_mul (f : ℕ → ℝ) (hf : WallUD f)
    (c : ℤ) (hc : c ≠ 0) :
    WallUD (fun j : ℕ => (c : ℝ) * f j) := by
  apply wallUD_of_weyl
  intro m hm
  have hmc : m * c ≠ 0 := mul_ne_zero hm hc
  have hlimit :
      Tendsto
        (fun N : ℕ => wallWeylSum f (m * c) N / (N : ℂ))
        atTop (𝓝 0) :=
    wallUD_weyl_forward f hf (m * c) hmc
  have heq :
      (fun N : ℕ =>
        wallWeylSum (fun j : ℕ => (c : ℝ) * f j) m N / (N : ℂ)) =
      (fun N : ℕ => wallWeylSum f (m * c) N / (N : ℂ)) := by
    funext N
    rw [wallWeylSum_int_mul_eq]
  rw [heq]
  exact hlimit

/-- Shifting the observations forward by one changes a finite Weyl
sum by just its new final and old initial characters. -/
private theorem wallWeylSum_shift_one
    (f : ℕ → ℝ) (m : ℤ) (N : ℕ) :
    wallWeylSum (fun j : ℕ => f (j + 1)) m N =
      wallWeylSum f m N +
        (wallDivisionCharacter f m N -
          wallDivisionCharacter f m 0) := by
  let z : ℕ → ℂ := wallDivisionCharacter f m
  change (∑ j ∈ Finset.range N, z (j + 1)) =
    (∑ j ∈ Finset.range N, z j) + (z N - z 0)
  have hs := Finset.sum_range_succ' z N
  rw [Finset.sum_range_succ] at hs
  linear_combination -hs

/-- The one-letter shift changes the normalized Weyl sum by a
quantity tending to zero. -/
private theorem wallWeyl_shift_error_tendsto
    (f : ℕ → ℝ) (m : ℤ) :
    Tendsto
      (fun N : ℕ =>
        (wallDivisionCharacter f m N -
          wallDivisionCharacter f m 0) / (N : ℂ))
      atTop (𝓝 0) := by
  let z : ℕ → ℂ := wallDivisionCharacter f m
  have hbound (N : ℕ) : ‖z N - z 0‖ ≤ (2 : ℝ) := by
    calc
      ‖z N - z 0‖ ≤ ‖z N‖ + ‖z 0‖ := norm_sub_le _ _
      _ = 2 := by
        change ‖wallDivisionCharacter f m N‖ +
          ‖wallDivisionCharacter f m 0‖ = 2
        simp only [wallDivisionCharacter_norm]
        norm_num
  have hboundlim :
      Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ))
        atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  have hnorm :
      Tendsto
        (fun N : ℕ => ‖(z N - z 0) / (N : ℂ)‖)
        atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hboundlim
    · exact Eventually.of_forall (fun N => norm_nonneg
        ((z N - z 0) / (N : ℂ)))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hbound N) hNreal.le
  change Tendsto
    (fun N : ℕ => (z N - z 0) / (N : ℂ)) atTop (𝓝 0)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Deleting or adding the first observation preserves the
vanishing of every fixed nonconstant Weyl average. -/
private theorem wallWeyl_shift_one_iff (f : ℕ → ℝ) (m : ℤ) :
    Tendsto
      (fun N : ℕ =>
        wallWeylSum (fun j : ℕ => f (j + 1)) m N / (N : ℂ))
      atTop (𝓝 0) ↔
    Tendsto
      (fun N : ℕ => wallWeylSum f m N / (N : ℂ))
      atTop (𝓝 0) := by
  have herr := wallWeyl_shift_error_tendsto f m
  have heq (N : ℕ) :
      wallWeylSum (fun j : ℕ => f (j + 1)) m N / (N : ℂ) =
        wallWeylSum f m N / (N : ℂ) +
          (wallDivisionCharacter f m N -
            wallDivisionCharacter f m 0) / (N : ℂ) := by
    rw [wallWeylSum_shift_one, add_div]
  constructor
  · intro hs
    have hlimit :
        Tendsto
          (fun N : ℕ =>
            wallWeylSum (fun j : ℕ => f (j + 1)) m N / (N : ℂ) -
              (wallDivisionCharacter f m N -
                wallDivisionCharacter f m 0) / (N : ℂ))
          atTop (𝓝 0) := by
      simpa using hs.sub herr
    refine hlimit.congr' (Eventually.of_forall (fun N => ?_))
    rw [heq N]
    ring
  · intro hf
    have hlimit :
        Tendsto
          (fun N : ℕ =>
            wallWeylSum f m N / (N : ℂ) +
              (wallDivisionCharacter f m N -
                wallDivisionCharacter f m 0) / (N : ℂ))
          atTop (𝓝 0) := by
      simpa using hf.add herr
    exact hlimit.congr' (Eventually.of_forall (fun N => (heq N).symm))

/-- Removing one initial observation leaves Wall uniform
distribution unchanged. -/
private theorem wallUD_shift_one_iff (f : ℕ → ℝ) :
    WallUD (fun j : ℕ => f (j + 1)) ↔ WallUD f := by
  constructor
  · intro hf
    apply wallUD_of_weyl
    intro m hm
    exact (wallWeyl_shift_one_iff f m).mp
      (wallUD_weyl_forward _ hf m hm)
  · intro hf
    apply wallUD_of_weyl
    intro m hm
    exact (wallWeyl_shift_one_iff f m).mpr
      (wallUD_weyl_forward f hf m hm)

/-- Removing any finite number of initial observations preserves
uniform distribution. Wall (1949), Section 3, Theorem 5. -/
theorem wallUD_shift_iff (f : ℕ → ℝ) (k : ℕ) :
    WallUD (fun j : ℕ => f (j + k)) ↔ WallUD f := by
  induction k with
  | zero =>
      simp only [Nat.add_zero]
  | succ k ih =>
      have hfun :
          (fun j : ℕ => f (j + (k + 1))) =
            (fun j : ℕ => (fun t : ℕ => f (t + k)) (j + 1)) := by
        funext j
        congr 1
        omega
      rw [hfun]
      exact (wallUD_shift_one_iff
        (fun j : ℕ => f (j + k))).trans ih

/-- An integer is even or its predecessor is even. -/
private theorem wall_two_dvd_base_or_sub_one (r : ℕ) :
    (2 : ℤ) ∣ (r : ℤ) ∨ (2 : ℤ) ∣ (r : ℤ) - 1 := by
  rcases Int.even_or_odd' (r : ℤ) with ⟨k, hk | hk⟩
  · left
    exact ⟨k, hk⟩
  · right
    refine ⟨k, ?_⟩
    omega

/-- Wall (1949), Section 3, Theorem 5. If an integer divides
either the radix or the radix minus one, division by that
integer preserves Class II. Its nonzeroness follows from the
divisibility disjunction and the radix bound. -/
theorem wallClassII_div (r : ℕ) (hr : 2 ≤ r)
    (α : ℝ) (hα : WallClassII r hr α)
    (b : ℤ) (hb : b ∣ (r : ℤ) ∨ b ∣ (r : ℤ) - 1) :
    WallClassII r hr (α / b) := by
  have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hbzero : b ≠ 0 := by
    intro hzero
    rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hbad : (r : ℤ) = 0 := by simpa [hzero] using hc
      omega
    · have hbad : (r : ℤ) - 1 = 0 := by simpa [hzero] using hc
      omega
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hbzero
  change WallUD (fun j : ℕ => α * (r : ℝ) ^ j) at hα
  change WallUD (fun j : ℕ => (α / (b : ℝ)) * (r : ℝ) ^ j)
  rcases hb with hdiv | hdiv
  · rcases hdiv with ⟨c, hc⟩
    have hcne : c ≠ 0 := by
      intro hzero
      have hbad : (r : ℤ) = 0 := by simpa [hzero] using hc
      omega
    have hrc : (r : ℝ) = (b : ℝ) * (c : ℝ) := by
      exact_mod_cast hc
    have hscalar :
        (α / (b : ℝ)) * (r : ℝ) = (c : ℝ) * α := by
      rw [hrc]
      field_simp [hbR]
    have hscaled :
        WallUD (fun j : ℕ => (c : ℝ) * (α * (r : ℝ) ^ j)) :=
      wallUD_int_mul (fun j : ℕ => α * (r : ℝ) ^ j) hα c hcne
    have hshifted :
        WallUD (fun j : ℕ =>
          (α / (b : ℝ)) * (r : ℝ) ^ (j + 1)) := by
      have hfun :
          (fun j : ℕ =>
            (α / (b : ℝ)) * (r : ℝ) ^ (j + 1)) =
            (fun j : ℕ => (c : ℝ) * (α * (r : ℝ) ^ j)) := by
        funext j
        calc
          (α / (b : ℝ)) * (r : ℝ) ^ (j + 1) =
              ((α / (b : ℝ)) * (r : ℝ)) * (r : ℝ) ^ j := by
                rw [pow_succ]
                ring
          _ = (c : ℝ) * (α * (r : ℝ) ^ j) := by
            rw [hscalar]
            ring
      rw [hfun]
      exact hscaled
    exact (wallUD_shift_iff
      (fun j : ℕ => (α / (b : ℝ)) * (r : ℝ) ^ j) 1).mp hshifted
  · have hdifference (q : ℕ) (hq : 1 ≤ q) :
        WallUD (fun j : ℕ =>
          (α / (b : ℝ)) * (r : ℝ) ^ (j + q) -
            (α / (b : ℝ)) * (r : ℝ) ^ j) := by
      have hbq : b ∣ (r : ℤ) ^ q - 1 :=
        hdiv.trans (sub_one_dvd_pow_sub_one (r : ℤ) q)
      rcases hbq with ⟨c, hc⟩
      have hpow : 1 < r ^ q :=
        one_lt_pow₀ (by omega : 1 < r) (by omega : q ≠ 0)
      have hqZ : (1 : ℤ) < (r : ℤ) ^ q := by
        exact_mod_cast hpow
      have hqne : (r : ℤ) ^ q - 1 ≠ 0 := by omega
      have hcne : c ≠ 0 := by
        intro hzero
        have hbad : (r : ℤ) ^ q - 1 = 0 := by
          simpa [hzero] using hc
        exact hqne hbad
      have hqR :
          (r : ℝ) ^ q - 1 = (b : ℝ) * (c : ℝ) := by
        exact_mod_cast hc
      have hscalar :
          (α / (b : ℝ)) * ((r : ℝ) ^ q - 1) =
            (c : ℝ) * α := by
        rw [hqR]
        field_simp [hbR]
      have hscaled :
          WallUD (fun j : ℕ => (c : ℝ) * (α * (r : ℝ) ^ j)) :=
        wallUD_int_mul (fun j : ℕ => α * (r : ℝ) ^ j) hα c hcne
      have hfun :
          (fun j : ℕ =>
            (α / (b : ℝ)) * (r : ℝ) ^ (j + q) -
              (α / (b : ℝ)) * (r : ℝ) ^ j) =
            (fun j : ℕ => (c : ℝ) * (α * (r : ℝ) ^ j)) := by
        funext j
        calc
          (α / (b : ℝ)) * (r : ℝ) ^ (j + q) -
              (α / (b : ℝ)) * (r : ℝ) ^ j =
              ((α / (b : ℝ)) * ((r : ℝ) ^ q - 1)) *
                (r : ℝ) ^ j := by
                  rw [pow_add]
                  ring
          _ = (c : ℝ) * (α * (r : ℝ) ^ j) := by
            rw [hscalar]
            ring
      rw [hfun]
      exact hscaled
    exact wallUD_of_differences
      (fun j : ℕ => (α / (b : ℝ)) * (r : ℝ) ^ j)
      hdifference

/-- Wall (1949), Section 3, corollary to Theorem 5.
Every power of two can divide a Class-II coefficient while
preserving Class II in the same radix. -/
theorem wallClassII_div_two_pow (r : ℕ) (hr : 2 ≤ r)
    (α : ℝ) (hα : WallClassII r hr α) (n : ℕ) :
    WallClassII r hr (α / 2 ^ n) := by
  have htwo :
      (2 : ℤ) ∣ (r : ℤ) ∨ (2 : ℤ) ∣ (r : ℤ) - 1 :=
    wall_two_dvd_base_or_sub_one r
  induction n with
  | zero =>
      simpa using hα
  | succ n ih =>
      have hstep :
          WallClassII r hr ((α / (2 : ℝ) ^ n) / (2 : ℝ)) :=
        wallClassII_div r hr (α / (2 : ℝ) ^ n) ih 2 htwo
      rw [pow_succ, ← div_div]
      exact hstep

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallUD_int_mul
#print axioms Agafonov.Wall1949.wallUD_shift_iff
#print axioms Agafonov.Wall1949.wallClassII_div
#print axioms Agafonov.Wall1949.wallClassII_div_two_pow
