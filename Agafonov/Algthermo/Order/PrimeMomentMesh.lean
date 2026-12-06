module
public import Agafonov.Algthermo.NullKernelProgressions
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# Interpolation between dyadic moment cutoffs

For item 7, Theorem 2, vanishing shifted sign moments along each positive
integer multiple of the dyadic cutoffs imply vanishing at all cutoffs.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- A bounded sequence whose means vanish on every positive integer multiple of
powers of two has vanishing means at all cutoffs. -/
theorem scalarCesaro_of_dyadic_multiples (u : ℕ → ℝ) (C : ℝ)
    (hC : ∀ t, |u t| ≤ C)
    (hmesh : ∀ a : ℕ, 0 < a →
      Tendsto (fun j : ℕ => scalarCesaro u (a * 2 ^ j)) atTop (𝓝 0)) :
    Tendsto (scalarCesaro u) atTop (𝓝 0) := by
  have hC₀ : 0 ≤ C := (abs_nonneg (u 0)).trans (hC 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨M, hMlarge⟩ := exists_nat_gt (max 0 (C / (ε / 2)))
  have hMR : 0 < (M : ℝ) := (le_max_left _ _).trans_lt hMlarge
  have hM : 0 < M := Nat.cast_pos.mp hMR
  have hMC : C < (ε / 2) * (M : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε').mp ((le_max_right _ _).trans_lt hMlarge)
  have hfinite : ∀ᶠ j : ℕ in atTop, ∀ a : Fin (2 * M), 0 < a.val →
      |scalarCesaro u (a.val * 2 ^ j)| < ε / 2 := by
    apply eventually_all.mpr
    intro a
    by_cases ha : 0 < a.val
    · filter_upwards [Metric.tendsto_nhds.mp (hmesh a.val ha) (ε / 2) hε'] with j hj
      intro _
      simpa only [Real.dist_eq, sub_zero] using hj
    · exact Eventually.of_forall (fun _ ha' => (ha ha').elim)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hfinite
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ J * M)] with N hN
  have hJdiv : 2 ^ J ≤ N / M := (Nat.le_div_iff_mul_le hM).mpr hN
  have hdiv : 0 < N / M := (by positivity : 0 < (2 : ℕ) ^ J).trans_le hJdiv
  let j := Nat.log 2 (N / M)
  let d : ℕ := 2 ^ j
  have hd : 0 < d := by dsimp only [d]; positivity
  have hj : J ≤ j := Nat.le_log_of_pow_le (by omega) hJdiv
  have hdle : d ≤ N / M := Nat.pow_log_le_self 2 hdiv.ne'
  have hMd : M * d ≤ N := by
    rw [Nat.mul_comm M d]
    exact (Nat.le_div_iff_mul_le hM).mp hdle
  have hNupper : N < (2 * M) * d := by
    calc
      N < 2 ^ (j + 1) * M :=
        (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_pow_succ_log_self Nat.one_lt_two (N / M))
      _ = (2 * M) * d := by rw [pow_succ]; dsimp only [d]; ring
  let a := N / d
  have haM : M ≤ a := (Nat.le_div_iff_mul_le hd).mpr hMd
  have ha : 0 < a := hM.trans_le haM
  have haUpper : a < 2 * M := (Nat.div_lt_iff_lt_mul hd).mpr hNupper
  let B := a * d
  have hsplit : B + N % d = N := by
    dsimp only [B, a]
    rw [Nat.mul_comm (N / d) d, Nat.div_add_mod]
  have hBN : B ≤ N := by omega
  have hBR : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ha hd)
  have hNR : 0 < (N : ℝ) := hBR.trans_le (Nat.cast_le.mpr hBN)
  have hmeshB : |scalarCesaro u B| < ε / 2 := hJ j hj ⟨a, haUpper⟩ ha
  let P : ℝ := ∑ t ∈ Finset.range B, u t
  let R : ℝ := ∑ t ∈ Finset.range (N % d), u (B + t)
  have hsum : (∑ t ∈ Finset.range N, u t) = P + R := by
    calc
      _ = ∑ t ∈ Finset.range (B + N % d), u t :=
        congrArg (fun n : ℕ => ∑ t ∈ Finset.range n, u t) hsplit.symm
      _ = _ := Finset.sum_range_add u _ _
  change |P / (B : ℝ)| < ε / 2 at hmeshB
  rw [abs_div, abs_of_nonneg hBR.le] at hmeshB
  have hP : |P| < (ε / 2) * (N : ℝ) :=
    ((div_lt_iff₀ hBR).mp hmeshB).trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hBN) hε'.le)
  have hR : |R| ≤ (ε / 2) * (N : ℝ) := by
    calc
      |R| ≤ ∑ t ∈ Finset.range (N % d), |u (B + t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (N % d), C := Finset.sum_le_sum (fun t _ => hC (B + t))
      _ = ((N % d : ℕ) : ℝ) * C := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (d : ℝ) * C :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt N hd).le) hC₀
      _ ≤ (d : ℝ) * ((ε / 2) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hMC.le (Nat.cast_nonneg d)
      _ = (ε / 2) * ((M : ℝ) * (d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hMd) hε'.le
  rw [scalarCesaro, Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hNR.le, hsum]
  apply (div_lt_iff₀ hNR).mpr
  exact (abs_add_le P R).trans_lt (by linarith only [hP, hR])

end Agafonov.Algthermo.Order
