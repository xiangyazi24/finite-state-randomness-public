import Agafonov.Algthermo.ObservationBettingRate
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- Mix a rational betting table with the uniform law while retaining
the original state transition and all head movements. -/
def smoothSelectionGambler {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (θ : ℚ) (hθ : 0 < θ) (hθone : θ < 1) :
    AdaptiveMultiheadGambler (Fin b) (Fin q) k where
  alphabet_card := by simpa only [Fintype.card_fin] using hb
  start := G.start
  step := G.step
  bet s a := θ * G.bet s a + (1 - θ) * (b : ℚ)⁻¹
  bet_nonneg s a :=
    add_nonneg (mul_nonneg hθ.le (G.bet_nonneg s a))
      (mul_nonneg (sub_nonneg.mpr hθone.le) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  bet_sum := by
    intro s
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu : (∑ _a : Fin b, (1 - θ) * (b : ℚ)⁻¹) = 1 - θ := by
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hbQ, mul_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.bet_sum, hu]
    ring

/-- The uniform component gives a strictly positive wager on every letter. -/
theorem smoothSelectionGambler_pos {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (θ : ℚ) (hθ : 0 < θ) (hθone : θ < 1) (s : Fin q) (a : Fin b) :
    0 < (smoothSelectionGambler hb G θ hθ hθone).bet s a := by
  have hbQ : (0 : ℚ) < b := Nat.cast_pos.mpr (by omega)
  change 0 < θ * G.bet s a + (1 - θ) * (b : ℚ)⁻¹
  exact add_pos_of_nonneg_of_pos (mul_nonneg hθ.le (G.bet_nonneg s a))
    (mul_pos (sub_pos.mpr hθone) (inv_pos.mpr hbQ))

/-- The smoothed machine follows exactly the same physical run. -/
theorem smoothSelectionGambler_run {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (θ : ℚ) (hθ : 0 < θ) (hθone : θ < 1)
    (x : ℕ → Fin b) (n : ℕ) :
    (smoothSelectionGambler hb G θ hθ hθone).run x n = G.run x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact congrArg (fun st : Fin q × (Fin k → ℕ) =>
        let r := G.step st.1 (fun i => x (st.2 i)) (x n)
        (r.1, fun i => st.2 i + (r.2 i).toNat)) ih

/-- A smoothed factor retains at least the chosen fraction of the old factor. -/
theorem smoothSelectionGambler_factor {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (θ : ℚ) (hθ : 0 < θ) (hθone : θ < 1) (s : Fin q) (a : Fin b) :
    (θ : ℝ) * G.factor s a ≤
      (smoothSelectionGambler hb G θ hθ hθone).factor s a := by
  have hbet : θ * G.bet s a ≤ (smoothSelectionGambler hb G θ hθ hθone).bet s a :=
    le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hθone.le) (inv_nonneg.mpr (Nat.cast_nonneg b)))
  have hreal : (θ : ℝ) * (G.bet s a : ℝ) ≤
      ((smoothSelectionGambler hb G θ hθ hθone).bet s a : ℝ) := by
    exact_mod_cast hbet
  unfold AdaptiveMultiheadGambler.factor
  calc
    _ = (Fintype.card (Fin b) : ℝ) * ((θ : ℝ) * (G.bet s a : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)

/-- At rank n smoothing loses at most the factor θ^n. -/
theorem smoothSelectionGambler_capital {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (θ : ℚ) (hθ : 0 < θ) (hθone : θ < 1)
    (x : ℕ → Fin b) (n : ℕ) :
    (θ : ℝ) ^ n * G.finiteNormalizedCapital (prefixList x n) ≤
      (smoothSelectionGambler hb G θ hθ hθone).finiteNormalizedCapital
        (prefixList x n) := by
  let F := smoothSelectionGambler hb G θ hθ hθone
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  change (θ : ℝ) ^ n * G.finiteNormalizedCapital (prefixList x n) ≤
    F.finiteNormalizedCapital (prefixList x n)
  induction n with
  | zero =>
      change (θ : ℝ) ^ 0 * G.finiteNormalizedCapital [] ≤ F.finiteNormalizedCapital []
      rw [pow_zero, G.finiteNormalizedCapital_nil, F.finiteNormalizedCapital_nil, one_mul]
  | succ n ih =>
      have hstate : F.betState x n = G.betState x n :=
        congrArg Prod.fst (smoothSelectionGambler_run hb G θ hθ hθone x n)
      rw [pow_succ, AdaptiveMultiheadGambler.prefixList_snoc']
      rw [G.finiteNormalizedCapital_snoc, F.finiteNormalizedCapital_snoc,
        G.finiteBetState_prefix, F.finiteBetState_prefix, hstate]
      calc
        _ = ((θ : ℝ) ^ n * G.finiteNormalizedCapital (prefixList x n)) *
            ((θ : ℝ) * G.factor (G.betState x n) (x n)) := by ring
        _ ≤ _ := mul_le_mul ih
          (smoothSelectionGambler_factor hb G θ hθ hθone _ _)
          (mul_nonneg hθR.le (G.factor_nonneg _ _))
          (F.finiteNormalizedCapital_nonneg _)

/-- A successful gale yields cofinal capital with its full exponent.
Smoothing can make every wager positive while reducing that exponent
by any strictly positive prescribed margin. -/
theorem exists_positiveSelectionCapital {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (c s t : ℝ) (hc : 0 ≤ c) (hst : s < t)
    (hwin : Success (G.gale c s) x) :
    ∃ F : AdaptiveMultiheadGambler (Fin b) (Fin q) k,
      (∀ u a, 0 < F.bet u a) ∧
      ∀ N : ℕ, ∃ n ≥ N, (b : ℝ) ^ ((1 - t) * (n : ℝ)) ≤
        F.finiteNormalizedCapital (prefixList x n) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := zero_lt_one.trans hbR
  have hcpos : 0 < c := by
    rcases eq_or_lt_of_le hc with hz | hp
    · subst c
      obtain ⟨n, hn⟩ := hwin (1 : ℝ)
      have hzero : G.gale 0 s (prefixList x n) = 0 := by
        simp [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital]
      rw [hzero] at hn
      norm_num at hn
    · exact hp
  have hsmall : (b : ℝ) ^ (s - t) < 1 := by
    have he := Real.rpow_lt_rpow_of_exponent_lt hbR (sub_neg.mpr hst)
    simpa only [Real.rpow_zero] using he
  obtain ⟨θ, hθlo, hθhi⟩ := exists_rat_btwn hsmall
  have hθR : (0 : ℝ) < θ :=
    (Real.rpow_pos_of_pos hbpos (s - t)).trans hθlo
  have hθ : 0 < θ := by exact_mod_cast hθR
  have hθone : θ < 1 := by exact_mod_cast hθhi
  let F := smoothSelectionGambler hb G θ hθ hθone
  refine ⟨F, smoothSelectionGambler_pos hb G θ hθ hθone, ?_⟩
  intro N
  obtain ⟨n, hn, hval⟩ :=
    ((success_iff_limsupInfinite (G.gale c s) x).mp hwin) c N
  have hgal : c ≤ (b : ℝ) ^ ((s - 1) * (n : ℝ)) *
      (c * G.finiteNormalizedCapital (prefixList x n)) := by
    simpa only [AdaptiveMultiheadGambler.gale,
      AdaptiveMultiheadGambler.finiteCapital, Fintype.card_fin, prefix_length] using hval
  have hpow : (0 : ℝ) ≤ (b : ℝ) ^ ((1 - s) * (n : ℝ)) :=
    Real.rpow_nonneg hbpos.le _
  have hcancel : (b : ℝ) ^ ((s - 1) * (n : ℝ)) *
      (b : ℝ) ^ ((1 - s) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hbpos]
    have he : (s - 1) * (n : ℝ) + (1 - s) * (n : ℝ) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hmul : c * (b : ℝ) ^ ((1 - s) * (n : ℝ)) ≤
      c * G.finiteNormalizedCapital (prefixList x n) := by
    calc
      _ ≤ ((b : ℝ) ^ ((s - 1) * (n : ℝ)) *
          (c * G.finiteNormalizedCapital (prefixList x n))) *
          (b : ℝ) ^ ((1 - s) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hgal hpow
      _ = ((b : ℝ) ^ ((s - 1) * (n : ℝ)) *
          (b : ℝ) ^ ((1 - s) * (n : ℝ))) *
          (c * G.finiteNormalizedCapital (prefixList x n)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hraw : (b : ℝ) ^ ((1 - s) * (n : ℝ)) ≤
      G.finiteNormalizedCapital (prefixList x n) :=
    le_of_mul_le_mul_left hmul hcpos
  refine ⟨n, hn, ?_⟩
  have hsum : (s - t) * (n : ℝ) + (1 - s) * (n : ℝ) =
      (1 - t) * (n : ℝ) := by ring
  calc
    _ = ((b : ℝ) ^ (s - t)) ^ n * (b : ℝ) ^ ((1 - s) * (n : ℝ)) := by
      rw [← Real.rpow_mul_natCast hbpos.le (s - t) n,
        ← Real.rpow_add hbpos, hsum]
    _ ≤ (θ : ℝ) ^ n * G.finiteNormalizedCapital (prefixList x n) :=
      mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg hbpos.le _) hθlo.le n)
        hraw hpow (pow_nonneg hθR.le n)
    _ ≤ _ := smoothSelectionGambler_capital hb G θ hθ hθone x n

/-- Transfer a cofinal output rate to physical time using a strictly
positive lower approximation to the actual liminf density. -/
theorem selectionOutputRate_adim_le {b h q r : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h - 1))
    (L : Set (List (View b (h - 1)))) (hL : FiniteAccepting L)
    (x : ℕ → Fin b) (hP : PositiveDensity (fun n => history G x n ∈ L))
    (F : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ u a, 0 < F.bet u a)
    (t δ : ℝ) (ht : 0 ≤ t) (htone : t < 1) (hδ : 0 < δ)
    (hδlim : δ < liminf (frequency (fun n => history G x n ∈ L)) atTop)
    (hg : ∀ J : ℕ, ∃ j ≥ J, (b : ℝ) ^ ((1 - t) * (j : ℝ)) ≤
      F.finiteNormalizedCapital (prefixList (output x (fun n => history G x n ∈ L)) j)) :
    adim h {x} ≤ 1 - (1 - t) * δ := by
  classical
  let P : ℕ → Prop := fun n => history G x n ∈ L
  have hδle : δ ≤ 1 :=
    hδlim.le.trans (positiveDensity_liminf_bounds P hP).2
  have hρ : (1 - t) * δ ≤ 1 := by
    calc
      _ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hδle (sub_nonneg.mpr htone.le)
      _ = 1 - t := mul_one _
      _ ≤ 1 := sub_le_self _ ht
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  obtain ⟨B, hB⟩ := selectionBets_finite_active hb L hL F hpos
  apply observationBettingRate_adim_le hb hh G (selectionBets hb L F hpos)
    B hB x ((1 - t) * δ) hρ
  intro N
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (positiveDensity_rank_time_below_liminf P hP δ hδ hδlim)
  obtain ⟨j, hj, hgain⟩ := hg (max N J)
  let n := Nat.nth P j
  have hInf := positiveDensity_infinite P hP
  have hspec : ∀ hf : Set.Finite {u : ℕ | P u}, j < hf.toFinset.card :=
    fun hf => (hInf hf).elim
  have hjn : j ≤ n := Nat.le_nth hspec
  have hNn : N ≤ n := (le_max_left N J).trans (hj.trans hjn)
  have hrank : retained P n = j :=
    (retained_eq_natCount P n).trans (Nat.count_nth_of_infinite hInf j)
  have htime : (n : ℝ) ≤ (j : ℝ) / δ :=
    hJ j ((le_max_right N J).trans hj)
  have hlinear : δ * (n : ℝ) ≤ (j : ℝ) := by
    calc
      _ = (n : ℝ) * δ := mul_comm _ _
      _ ≤ _ := (le_div_iff₀ hδ).mp htime
  have hexp : ((1 - t) * δ) * (n : ℝ) ≤ (1 - t) * (j : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlinear (sub_nonneg.mpr htone.le)
  refine ⟨n, hNn, ?_⟩
  rw [selectionBets_capital hb G L x F hpos n]
  change (b : ℝ) ^ (((1 - t) * δ) * (n : ℝ)) ≤
    F.finiteNormalizedCapital (prefixList (output x P) (retained P n))
  rw [hrank]
  exact (Real.rpow_le_rpow_of_exponent_le hbR hexp).trans hgain

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.smoothSelectionGambler_pos
#print axioms Agafonov.Algthermo.smoothSelectionGambler_run
#print axioms Agafonov.Algthermo.smoothSelectionGambler_factor
#print axioms Agafonov.Algthermo.smoothSelectionGambler_capital
#print axioms Agafonov.Algthermo.exists_positiveSelectionCapital
#print axioms Agafonov.Algthermo.selectionOutputRate_adim_le
