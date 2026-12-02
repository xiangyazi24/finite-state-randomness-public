import Agafonov.Algthermo.AdaptiveRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring

namespace Agafonov.Algthermo

open Filter Multihead

/-- A cofinal exponential gain yields success at a nonnegative
parameter strictly below one, without changing the adaptive machine. -/
theorem adaptiveExponentialGain_success_parameter {b q k : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b)
    (H : ExponentialGain
      (fun n => G.finiteNormalizedCapital (prefixList x n))) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ Success (G.gale 1 s) x := by
  obtain ⟨c, hc, hgain⟩ := H
  have hbR : (1 : ℝ) < b := by
    exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := zero_lt_one.trans hbR
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hlb := Real.log_pos hbR
  have hlc := Real.log_pos hc
  let δ := min (1 / 2 : ℝ) (Real.log c / (2 * Real.log b))
  have hdpos : 0 < δ := lt_min (by norm_num)
    (div_pos hlc (mul_pos (by norm_num) hlb))
  have hdle : δ ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hdlog : δ * (2 * Real.log b) ≤ Real.log c :=
    (le_div_iff₀ (mul_pos (by norm_num) hlb)).mp (min_le_right _ _)
  let s := 1 - δ
  have hs0 : 0 ≤ s := by
    dsimp [s]
    exact sub_nonneg.mpr (hdle.trans (by norm_num))
  have hs1 : s < 1 := by
    dsimp [s]
    exact sub_lt_self 1 hdpos
  let z := (b : ℝ) ^ (s - 1)
  have hz : 0 < z := Real.rpow_pos_of_pos hbpos _
  have he : 1 < z * c := by
    have Hlog : 0 < Real.log (z * c) := by
      rw [Real.log_mul hz.ne' hcpos.ne']
      change 0 < Real.log ((b : ℝ) ^ (s - 1)) + Real.log c
      rw [Real.log_rpow hbpos]
      dsimp [s]
      have hhalf : δ * Real.log b ≤ Real.log c / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        calc
          δ * Real.log b * 2 = δ * (2 * Real.log b) := by ring
          _ ≤ _ := hdlog
      have hh : 0 < Real.log c / 2 := div_pos hlc (by norm_num)
      calc
        0 < Real.log c / 2 := hh
        _ ≤ (1 - δ - 1) * Real.log b + Real.log c := by
          calc
            Real.log c / 2 = Real.log c - Real.log c / 2 := by ring
            _ ≤ Real.log c - δ * Real.log b := sub_le_sub_left hhalf _
            _ = _ := by ring
    rw [← Real.log_one] at Hlog
    exact (Real.log_lt_log_iff zero_lt_one (mul_pos hz hcpos)).mp Hlog
  refine ⟨s, hs0, hs1, ?_⟩
  intro B
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B he
  obtain ⟨n, hn, hpow⟩ := hgain N
  refine ⟨n, (le_of_lt hN).trans ((pow_le_pow_right₀ he.le hn).trans ?_)⟩
  simp only [AdaptiveMultiheadGambler.gale,
    AdaptiveMultiheadGambler.finiteCapital, Fintype.card_fin,
    prefix_length, one_mul]
  rw [Real.rpow_mul_natCast hbpos.le]
  change (z * c) ^ n ≤ z ^ n * G.finiteNormalizedCapital (prefixList x n)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hz.le n)

/-- The exponential winner contradicts full adaptive dimension at the
same head count. -/
theorem adim_lt_one_of_adaptiveExponentialGain {b h q : ℕ}
    (hb : 2 ≤ b) (hh : 0 < h)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1))
    (x : ℕ → Fin b)
    (H : ExponentialGain
      (fun n => G.finiteNormalizedCapital (prefixList x n))) :
    adim h {x} < 1 := by
  obtain ⟨s, hs0, hs1, hsucc⟩ :=
    adaptiveExponentialGain_success_parameter hb G x H
  have hq : 0 < q := Nat.zero_lt_of_lt G.start.isLt
  have hm : s ∈ adaptiveSuccessParameters h {x} := by
    refine ⟨hh, hs0, q, hq, G, 1, zero_le_one, ?_⟩
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    simpa only [hyx] using hsucc
  exact (adim_le_of_mem hm).trans_lt hs1

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.adaptiveExponentialGain_success_parameter
#print axioms Agafonov.Algthermo.adim_lt_one_of_adaptiveExponentialGain
