import Agafonov.Wall1949.WallPeriodicDigits
import Agafonov.Wall1949.WallRealFoundations
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The recurring radix word is simply normal

The digits of the recurring radix word are the successive residues modulo
the radix.  Every residue therefore occurs either the integer quotient
number of times or one more time in an initial segment.  Dividing by the
length and letting that length tend to infinity gives frequency (1/r)
for each digit.  This is Wall's Class-I example in Section 2,
lines 22–24, with the definition of Class I from the Introduction,
lines 26–28.
-/

open Filter Topology

namespace Agafonov.Wall1949

/-- A one-letter prefix of the periodic stream is its digit at the
window's initial position. -/
private theorem wallPeriodic_prefix_one
    (r : ℕ) (hr : 2 ≤ r) (i : ℕ) :
    Agafonov.prefixList
      (fun j => wallPeriodicDigits r hr (i + j)) 1 =
        [wallPeriodicDigits r hr i] := by
  simp [Agafonov.prefixList]

/-- Counting one-letter windows in the periodic stream is the same as
counting indices with the corresponding residue. -/
theorem wallPeriodic_blockCount_single
    (r : ℕ) (hr : 2 ≤ r) (d : Fin r) (N : ℕ) :
    Agafonov.blockCount (wallPeriodicDigits r hr) [d] N =
      Nat.count (fun i => i % r = d.val) N := by
  classical
  unfold Agafonov.blockCount Nat.count
  apply List.countP_congr
  intro i _
  rw [List.length_singleton, wallPeriodic_prefix_one]
  simp [wallPeriodicDigits, Fin.ext_iff]

/-- In the first (N) natural numbers, each residue modulo (r)
occurs either (lfloor N/r
floor) or (lfloor N/r
floor+1)
times. -/
theorem wallPeriodic_count_bounds
    (r : ℕ) (hr : 2 ≤ r) (d : Fin r) (N : ℕ) :
    N / r ≤ Nat.count (fun i => i % r = d.val) N ∧
      Nat.count (fun i => i % r = d.val) N ≤ N / r + 1 := by
  classical
  have hcountEq :
      Nat.count (fun i : ℕ => i % r = d.val) N =
        Nat.count (fun i : ℕ => i ≡ d.val [MOD r]) N := by
    unfold Nat.count
    apply List.countP_congr
    intro i _
    simp [Nat.ModEq, Nat.mod_eq_of_lt d.isLt]
  have hformula :
      Nat.count (fun i : ℕ => i % r = d.val) N =
        N / r + if d.val < N % r then 1 else 0 := by
    calc
      Nat.count (fun i : ℕ => i % r = d.val) N =
          Nat.count (fun i : ℕ => i ≡ d.val [MOD r]) N := hcountEq
      _ = N / r + if d.val < N % r then 1 else 0 := by
        simpa only [Nat.mod_eq_of_lt d.isLt] using
          (Nat.count_modEq_card (b := N) (r := r)
            (hr := by omega) d.val)
  rw [hformula]
  constructor <;> split_ifs <;> omega

/-- The frequency of each residue in the periodic stream differs from
(1/r) by at most (1/N), for positive (N). -/
private theorem wallPeriodic_count_ratio_bounds
    (r : ℕ) (hr : 2 ≤ r) (d : Fin r) (N : ℕ) (hN : 0 < N) :
    (r : ℝ)⁻¹ - 1 / (N : ℝ) ≤
        (Nat.count (fun i => i % r = d.val) N : ℝ) / (N : ℝ) ∧
      (Nat.count (fun i => i % r = d.val) N : ℝ) / (N : ℝ) ≤
        (r : ℝ)⁻¹ + 1 / (N : ℝ) := by
  have hrpos : 0 < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hdecomp : N / r * r + N % r = N := Nat.div_add_mod' N r
  have hmod : N % r < r := Nat.mod_lt N (by omega)
  have hdecompR :
      ((N / r : ℕ) : ℝ) * (r : ℝ) + ((N % r : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast hdecomp
  have hmodR : ((N % r : ℕ) : ℝ) < (r : ℝ) := by
    exact_mod_cast hmod
  have hquotientLower :
      ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
    apply (le_div_iff₀ hrpos).2
    linarith [hdecompR, (Nat.cast_nonneg (N % r) : (0 : ℝ) ≤ ((N % r : ℕ) : ℝ))]
  have hquotientUpper :
      (N : ℝ) / (r : ℝ) < ((N / r : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hrpos).2
    linarith [hdecompR, hmodR]
  have hcount := wallPeriodic_count_bounds r hr d N
  have hcountR :
      ((N / r : ℕ) : ℝ) ≤
          (Nat.count (fun i : ℕ => i % r = d.val) N : ℝ) ∧
        (Nat.count (fun i : ℕ => i % r = d.val) N : ℝ) ≤
          ((N / r : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcount
  have hcountLower :
      (N : ℝ) / (r : ℝ) - 1 ≤
        (Nat.count (fun i : ℕ => i % r = d.val) N : ℝ) := by
    linarith [hquotientUpper, hcountR.1]
  have hcountUpper :
      (Nat.count (fun i : ℕ => i % r = d.val) N : ℝ) ≤
        (N : ℝ) / (r : ℝ) + 1 := by
    linarith [hquotientLower, hcountR.2]
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast hN
  constructor
  · calc
      (r : ℝ)⁻¹ - 1 / (N : ℝ) =
          ((N : ℝ) / (r : ℝ) - 1) / (N : ℝ) := by
        field_simp [ne_of_gt hrpos, ne_of_gt hNpos]
      _ ≤
          (Nat.count (fun i : ℕ => i % r = d.val) N : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcountLower hNpos.le
  · calc
      (Nat.count (fun i : ℕ => i % r = d.val) N : ℝ) / (N : ℝ) ≤
          ((N : ℝ) / (r : ℝ) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcountUpper hNpos.le
      _ = (r : ℝ)⁻¹ + 1 / (N : ℝ) := by
        field_simp [ne_of_gt hrpos, ne_of_gt hNpos]

/-- The recurring radix real is simply normal: each of its (r) digits
has limiting frequency (1/r).  Wall (1949), Introduction,
lines 26–28, and Section 2, lines 22–24. -/
theorem wallPeriodic_classI
    (r : ℕ) (hr : 2 ≤ r) :
    WallClassI r hr (wallPeriodicReal r hr) := by
  intro d
  have hinv :
      Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hleft :
      Tendsto (fun N : ℕ => (r : ℝ)⁻¹ - 1 / (N : ℝ))
        atTop (𝓝 ((r : ℝ)⁻¹)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (r : ℝ)⁻¹)).sub hinv
  have hright :
      Tendsto (fun N : ℕ => (r : ℝ)⁻¹ + 1 / (N : ℝ))
        atTop (𝓝 ((r : ℝ)⁻¹)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (r : ℝ)⁻¹)).add hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright
  · filter_upwards [eventually_gt_atTop 0] with N hN
    simpa only [wallDigit_wallPeriodicReal, wallPeriodic_blockCount_single] using
      (wallPeriodic_count_ratio_bounds r hr d N hN).1
  · filter_upwards [eventually_gt_atTop 0] with N hN
    simpa only [wallDigit_wallPeriodicReal, wallPeriodic_blockCount_single] using
      (wallPeriodic_count_ratio_bounds r hr d N hN).2

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallPeriodic_blockCount_single
#print axioms Agafonov.Wall1949.wallPeriodic_count_bounds
#print axioms Agafonov.Wall1949.wallPeriodic_classI
