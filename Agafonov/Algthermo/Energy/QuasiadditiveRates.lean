module
public import Agafonov.Algthermo.ConnectingPartitionBounds
@[expose] public section

/-!
# Quasi-additive expected channel rates

A subadditive expected energy with bounded cut loss lies within a
constant of its limiting linear function. This is the rate estimate in
§4 of *Partition functions of finite-state energies and loss of normality*.
-/

namespace Agafonov.Algthermo.Energy

open Filter Topology Algthermo

/-- Fekete convergence and both finite-size bounds for a subadditive
sequence whose reverse inequality has fixed additive error. -/
theorem quasiadditiveRate (u : ℕ → ℝ) (hu : u 0 = 0) (K : ℝ)
    (hsub : ∀ n m, u (n + m) ≤ u n + u m)
    (hsuper : ∀ n m, u n + u m - K ≤ u (n + m)) :
    ∃ a, Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a) ∧
      ∀ n : ℕ, (n : ℝ) * a ≤ u n ∧ u n ≤ (n : ℝ) * a + K := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hone : (1 : ℝ) ≤ 2 := by norm_num
  let Z (n : ℕ) := (2 : ℝ) ^ u n
  have hZ (n : ℕ) : 0 < Z n := Real.rpow_pos_of_pos htwo _
  have hZ0 : Z 0 = 1 := by simp [Z, hu]
  have hzSub (n m : ℕ) : Z (n + m) ≤ Z n * Z m := by
    simpa only [Z, Real.rpow_add htwo] using
      Real.rpow_le_rpow_of_exponent_le hone (hsub n m)
  have hzSuper (n m : ℕ) : (2 : ℝ)^(-K) * Z n * Z m ≤ Z (n + m) := by
    simp only [Z, ← Real.rpow_add htwo]
    exact Real.rpow_le_rpow_of_exponent_le hone
      (by linarith only [hsuper n m])
  obtain ⟨a, ht, hb⟩ := connectingPartition_logBounds Z hZ hZ0 hzSub _
    (Real.rpow_pos_of_pos htwo _) hzSuper
  have hl (r : ℝ) : logBits ((2 : ℝ)^r) = r := by
    unfold logBits
    rw [Real.log_rpow htwo, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  exact ⟨a, by simpa only [Z, hl] using ht,
    by simpa only [Z, hl, sub_neg_eq_add] using hb⟩

end Agafonov.Algthermo.Energy
