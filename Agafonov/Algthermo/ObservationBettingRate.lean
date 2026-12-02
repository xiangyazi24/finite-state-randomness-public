import Agafonov.Algthermo.ObservationWindowSimulation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- The initial cost of a window can be bounded by an exponential
of arbitrarily small positive rate. -/
theorem exists_windowRestart_bound (a C : ℝ) (ha : 1 < a) :
    ∃ m : ℕ, 0 < m ∧ 1 + (m : ℝ) * C ≤ a ^ m := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hd : 0 < a - 1 := sub_pos.mpr ha
  have hbern : ∀ j : ℕ, 1 + (j : ℝ) * (a - 1) ≤ a ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc
          1 + ((j + 1 : ℕ) : ℝ) * (a - 1) =
              1 + (j : ℝ) * (a - 1) + (a - 1) := by
                rw [Nat.cast_succ]
                ring
          _ ≤ 1 + (j : ℝ) * (a - 1) + (a - 1) +
                (j : ℝ) * (a - 1) ^ 2 :=
              le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          _ = (1 + (j : ℝ) * (a - 1)) * a := by ring
          _ ≤ a ^ j * a := mul_le_mul_of_nonneg_right ih ha0.le
          _ = a ^ (j + 1) := (pow_succ a j).symm
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 * C / (a - 1) ^ 2))
  have hmOne : (1 : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm.le
  have hmPos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hmOne
  have hmNat : 0 < m := by exact_mod_cast hmPos
  have hratio : 2 * C / (a - 1) ^ 2 ≤ (m : ℝ) :=
    (le_max_right _ _).trans hm.le
  have hcost : 2 * C ≤ (m : ℝ) * (a - 1) ^ 2 :=
    (div_le_iff₀ (pow_pos hd 2)).mp hratio
  have hnonneg : 0 ≤ (m : ℝ) * (a - 1) :=
    mul_nonneg hmPos.le hd.le
  refine ⟨m * 2, Nat.mul_pos hmNat (by decide), ?_⟩
  calc
    1 + ((m * 2 : ℕ) : ℝ) * C = 1 + (m : ℝ) * (2 * C) := by
      push_cast
      ring
    _ ≤ 1 + (m : ℝ) * ((m : ℝ) * (a - 1) ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hmPos.le)
    _ ≤ 1 + (m : ℝ) * ((m : ℝ) * (a - 1) ^ 2) +
          2 * ((m : ℝ) * (a - 1)) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hnonneg)
    _ = (1 + (m : ℝ) * (a - 1)) ^ 2 := by ring
    _ ≤ (a ^ m) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one hnonneg) (hbern m) 2
    _ = a ^ (m * 2) := (pow_mul a m 2).symm

/-- Cofinal-rate formulation of the finite betting set bound.
A rate witnessed arbitrarily late by the virtual capital bounds the
adaptive predimension using the same number of heads. -/
theorem observationBettingRate_adim_le {b h q : ℕ} {Q : Type}
    (hb : 2 ≤ b) (hh : 0 < h)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1))
    (R : ObservationBets b (h - 1) Q) (B : Finset Q)
    (hout : ∀ s ∉ B, ∀ a, R.multiplier s a = 1)
    (x : ℕ → Fin b) (ρ : ℝ) (hρ : ρ ≤ 1)
    (hg : ∀ N : ℕ, ∃ n ≥ N,
      (b : ℝ) ^ (ρ * (n : ℝ)) ≤
        (R.virtualCapital R.start (history G x n) : ℝ)) :
    adim h {x} ≤ 1 - ρ := by
  apply le_of_not_gt
  intro hbad
  obtain ⟨s, hs, hsd⟩ := exists_between hbad
  have hs0 : 0 ≤ s := (sub_nonneg.mpr hρ).trans hs.le
  have hbR : (1 : ℝ) < b := by
    exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := zero_lt_one.trans hbR
  let η : ℝ := (s - (1 - ρ)) / 2
  have hη : 0 < η := div_pos (sub_pos.mpr hs) (by norm_num)
  let a : ℝ := (b : ℝ) ^ η
  have ha : 1 < a := Real.one_lt_rpow hbR hη
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨m, hm, hcost⟩ :=
    exists_windowRestart_bound a (B.card : ℝ) ha
  let C : ℝ := 1 + (m : ℝ) * (B.card : ℝ)
  have hC : 1 ≤ C :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨r, H, hH⟩ := exists_windowCapital_approximation hb G R B hout m hm x
  have hsuccess : Success (H.gale C s) x := by
    intro K
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K ha
    obtain ⟨n, hn, hv⟩ := hg N
    obtain ⟨j, hj, hcap⟩ := hH n
    have hcost' : C ≤ a ^ m := hcost
    have hpow : C ^ (j + 1) ≤ a ^ n * C := by
      rw [pow_succ]
      calc
        C ^ j * C ≤ (a ^ m) ^ j * C :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hcost' j) hC0
        _ = a ^ (j * m) * C := by rw [← pow_mul, Nat.mul_comm m j]
        _ ≤ a ^ n * C :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le hj) hC0
    have hcap' :
        (R.virtualCapital R.start (history G x n) : ℝ) ≤
          C ^ (j + 1) * H.finiteNormalizedCapital (prefixList x n) := hcap
    have hbound : (b : ℝ) ^ (ρ * (n : ℝ)) ≤
        (a ^ n * C) * H.finiteNormalizedCapital (prefixList x n) :=
      hv.trans (hcap'.trans (mul_le_mul_of_nonneg_right hpow
        (H.finiteNormalizedCapital_nonneg _)))
    have hscaled := mul_le_mul_of_nonneg_left hbound
      (Real.rpow_nonneg hbpos.le ((s - 1) * (n : ℝ)))
    have haN : a ^ n = (b : ℝ) ^ (η * (n : ℝ)) :=
      (Real.rpow_mul_natCast hbpos.le η n).symm
    have hexp : (s - 1) * (n : ℝ) + ρ * (n : ℝ) =
        η * (n : ℝ) + η * (n : ℝ) := by
      dsimp [η]
      ring
    have hprod : (b : ℝ) ^ ((s - 1) * (n : ℝ)) *
        (b : ℝ) ^ (ρ * (n : ℝ)) = a ^ n * a ^ n := by
      rw [← Real.rpow_add hbpos, hexp, Real.rpow_add hbpos, ← haN]
    have hcompare : a ^ n * a ^ n ≤ a ^ n * H.gale C s (prefixList x n) := by
      calc
        _ = (b : ℝ) ^ ((s - 1) * (n : ℝ)) *
            (b : ℝ) ^ (ρ * (n : ℝ)) := hprod.symm
        _ ≤ (b : ℝ) ^ ((s - 1) * (n : ℝ)) *
            ((a ^ n * C) * H.finiteNormalizedCapital (prefixList x n)) :=
          hscaled
        _ = _ := by
          simp only [AdaptiveMultiheadGambler.gale,
            AdaptiveMultiheadGambler.finiteCapital, Fintype.card_fin, prefix_length]
          ring
    have hwin : a ^ n ≤ H.gale C s (prefixList x n) :=
      le_of_mul_le_mul_left hcompare (pow_pos ha0 n)
    exact ⟨n, hN.le.trans ((pow_le_pow_right₀ ha.le hn).trans hwin)⟩
  have hr : 0 < r := Nat.zero_lt_of_lt H.start.isLt
  have hmem : s ∈ adaptiveSuccessParameters h {x} := by
    refine ⟨hh, hs0, r, hr, H, C, hC0, ?_⟩
    intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    simpa only [he] using hsuccess
  exact (not_le_of_gt hsd) (adim_le_of_mem hmem)

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.exists_windowRestart_bound
#print axioms Agafonov.Algthermo.observationBettingRate_adim_le
