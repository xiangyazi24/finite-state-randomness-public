import Agafonov.Algthermo.AdaptiveRecurrence
import Agafonov.Algthermo.AdaptiveAlphabetBalance
import Agafonov.Algthermo.AdaptiveStateDensity
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive gambling and exponential capital

For the adaptive two-head Schnorr–Stimm theorem, a successful gale at a
parameter strictly below one yields exponential normalized capital on
arbitrarily late finite words. The infimum defining adaptive dimension
therefore gives an exponential witness whenever dimension is below one.
This is the rate implication in Lemma 1.1 of the adaptive two-head paper.
-/

namespace Agafonov.Algthermo

open Multihead

private theorem adaptiveGale_exponentialGain
    {b q k : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (c₀ s : ℝ)
    (hc₀ : 0 < c₀) (hs : s < 1)
    (hSuccess : Success (G.gale c₀ s) x) :
    ExponentialGain (fun n => G.finiteNormalizedCapital (prefixList x n)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  have hbunit : (1 : ℝ) < (b : ℝ) := by
    exact_mod_cast (show 1 < b by omega)
  let c : ℝ := (b : ℝ) ^ (1 - s)
  have hc : 1 < c := by
    change 1 < (b : ℝ) ^ (1 - s)
    exact Real.one_lt_rpow hbunit (sub_pos.mpr hs)
  refine ⟨c, hc, ?_⟩
  intro N
  obtain ⟨n, hnN, hval⟩ :=
    ((success_iff_limsupInfinite (G.gale c₀ s) x).mp hSuccess) c₀ N
  refine ⟨n, hnN, ?_⟩
  have hgal :
      c₀ ≤ (b : ℝ) ^ ((s - 1) * (n : ℝ)) *
        (c₀ * G.finiteNormalizedCapital (prefixList x n)) := by
    simpa only [AdaptiveMultiheadGambler.gale,
      AdaptiveMultiheadGambler.finiteCapital, Fintype.card_fin,
      prefix_length] using hval
  have hcpow : c ^ n = (b : ℝ) ^ ((1 - s) * (n : ℝ)) := by
    change ((b : ℝ) ^ (1 - s)) ^ n =
      (b : ℝ) ^ ((1 - s) * (n : ℝ))
    exact (Real.rpow_mul_natCast hbpos.le (1 - s) n).symm
  have hcancel :
      (b : ℝ) ^ ((s - 1) * (n : ℝ)) * c ^ n = 1 := by
    rw [hcpow, ← Real.rpow_add hbpos]
    have hzero :
        (s - 1) * (n : ℝ) + (1 - s) * (n : ℝ) = 0 := by
      ring
    rw [hzero, Real.rpow_zero]
  have hpowNonneg : (0 : ℝ) ≤ c ^ n :=
    pow_nonneg (zero_le_one.trans hc.le) n
  have hmul :
      c₀ * c ^ n ≤ c₀ *
        G.finiteNormalizedCapital (prefixList x n) := by
    calc
      c₀ * c ^ n ≤
          ((b : ℝ) ^ ((s - 1) * (n : ℝ)) *
            (c₀ * G.finiteNormalizedCapital (prefixList x n))) *
            c ^ n := mul_le_mul_of_nonneg_right hgal hpowNonneg
      _ = ((b : ℝ) ^ ((s - 1) * (n : ℝ)) * c ^ n) *
            (c₀ * G.finiteNormalizedCapital (prefixList x n)) := by
          ring
      _ = c₀ * G.finiteNormalizedCapital (prefixList x n) := by
          rw [hcancel, one_mul]
  exact le_of_mul_le_mul_left hmul hc₀

/-- If two-head adaptive dimension is below one, normalized capital
grows exponentially along arbitrarily late times. -/
theorem adaptiveExponentialGain_of_notDimensionNormal
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b)
    (hnot : ¬ DimensionNormal 2 x) :
    ∃ q, ∃ G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1,
      ExponentialGain (fun n =>
        G.finiteNormalizedCapital (prefixList x n)) := by
  have hh : 0 < (2 : ℕ) := by decide
  have hdim : adim 2 ({x} : Set (ℕ → Fin b)) < 1 := by
    have hle : adim 2 ({x} : Set (ℕ → Fin b)) ≤ 1 :=
      adim_le_one hb hh {x}
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact (hnot heq).elim
  have hnonempty :
      (adaptiveSuccessParameters 2 ({x} : Set (ℕ → Fin b))).Nonempty :=
    ⟨2, adaptiveParameters_above_one hb hh {x}
      (by norm_num : (1 : ℝ) < 2)⟩
  obtain ⟨s, hs, hslt⟩ :
      ∃ s ∈ adaptiveSuccessParameters 2 ({x} : Set (ℕ → Fin b)),
        s < 1 :=
    exists_lt_of_csInf_lt hnonempty hdim
  rcases hs with ⟨_hh, _hs, q, _hq, G, c₀, hc₀, hSuccessAll⟩
  have hSuccess : Success (G.gale c₀ s) x :=
    hSuccessAll x (by simp)
  have hc₀pos : 0 < c₀ := by
    rcases eq_or_lt_of_le hc₀ with hz | hp
    · subst c₀
      obtain ⟨n, hn⟩ := hSuccess (1 : ℝ)
      have hzero : G.gale 0 s (prefixList x n) = 0 := by
        simp [AdaptiveMultiheadGambler.gale,
          AdaptiveMultiheadGambler.finiteCapital]
      rw [hzero] at hn
      norm_num at hn
    · exact hp
  refine ⟨q, G, ?_⟩
  exact adaptiveGale_exponentialGain hb G x c₀ s hc₀pos hslt hSuccess

private theorem adaptiveSuccess_of_exponentialGain
    {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b)
    (hgain : ExponentialGain
      (fun n => G.finiteNormalizedCapital (prefixList x n))) :
    Success G.finiteNormalizedCapital x := by
  rcases hgain with ⟨c, hc, hcofinal⟩
  intro B
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B hc
  obtain ⟨n, hn, hbound⟩ := hcofinal N
  refine ⟨n, ?_⟩
  exact (le_of_lt hN).trans
    ((pow_le_pow_right₀ hc.le hn).trans hbound)

/-- If no adaptive two-head gambler succeeds, then adaptive dimension
is one. The converse requires the separate positive-density recurrence
theorem, and is not used in this proof. -/
theorem adaptiveRandom_implies_dimensionNormal
    {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b)
    (hrandom : AdaptiveRandom 2 x) :
    DimensionNormal 2 x := by
  by_cases hdimension : DimensionNormal 2 x
  · exact hdimension
  · obtain ⟨q, G, hgain⟩ :=
      adaptiveExponentialGain_of_notDimensionNormal hb x hdimension
    have hsuccess : Success G.finiteNormalizedCapital x :=
      adaptiveSuccess_of_exponentialGain G x hgain
    exact (hrandom q G hsuccess).elim

open Filter Topology
open scoped BigOperators

noncomputable section

/-- A recurrent state with uniform conditional frequencies visits every letter. -/
theorem adaptiveRecurrentLetter_occurs {b q : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (x : ℕ → Fin b)
    (hd : DimensionNormal 2 x) (s : Fin q)
    (hr : ∀ N, ∃ n ≥ N, G.betState x n = s) (a : Fin b) :
    ∃ n, G.betState x n = s ∧ x n = a := by
  classical
  obtain ⟨δ,hδ,hfreq⟩ := stateRecurrence hb x hd q G s hr
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hdlim := adaptiveAlphabetBalance_of_dimensionNormal hb (by decide : 0 < (2 : ℕ))
    x hd G s a
  have hevent : ∀ᶠ n in atTop, -(δ / (b : ℝ)) < adaptiveAlphabetDiscrepancy G x s a n :=
    hdlim.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (div_pos hδ hbR)))
  obtain ⟨n,hn,he⟩ := (hfreq.and hevent).exists
  unfold adaptiveAlphabetDiscrepancy at he
  rw [← adaptiveJointFrequency_marginal G x s n] at he
  have hdiv := div_le_div_of_nonneg_right hn hbR.le
  have hpos : 0 < adaptiveJointFrequency G x s a n := by
    calc
      0 = -(δ / (b : ℝ)) + δ / (b : ℝ) := by ring
      _ < (adaptiveJointFrequency G x s a n -
          frequency (fun t => G.betState x t = s) n / (b : ℝ)) +
          frequency (fun t => G.betState x t = s) n / (b : ℝ) :=
        add_lt_add_of_lt_of_le he hdiv
      _ = _ := sub_add_cancel _ _
  by_cases h : ∃ j, G.betState x j = s ∧ x j = a
  · exact h
  · have hno (j : ℕ) : ¬ (G.betState x j, x j) = (s,a) := by
      intro hj
      exact h ⟨j,congrArg Prod.fst hj,congrArg Prod.snd hj⟩
    have hz : adaptiveJointFrequency G x s a n = 0 := by
      have heq : (fun j : ℕ => (G.betState x j, x j) = (s,a)) =
          (fun _ => False) :=
        funext (fun j => propext ⟨hno j, False.elim⟩)
      unfold adaptiveJointFrequency
      rw [heq]
      simp [frequency]
    rw [hz] at hpos
    exact (lt_irrefl (0 : ℝ) hpos).elim

private theorem rowLogScore_succ {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q) (n : ℕ) :
    adaptiveRowLogScore G x s (n+1) =
      adaptiveRowLogScore G x s n +
        (if G.betState x n = s then Real.log (G.factor s (x n)) else 0) := by
  classical
  unfold adaptiveRowLogScore
  exact Finset.sum_range_succ _ _

/-- A transient row is eventually constant. A recurrent row either
has exactly unit factors or has eventually nonpositive accumulated log score. -/
theorem adaptiveRowLogScore_eventually_bounded {b q : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (x : ℕ → Fin b)
    (hd : DimensionNormal 2 x)
    (hp : ∀ n, 0 < G.factor (G.betState x n) (x n)) (s : Fin q) :
    ∃ C : ℝ, ∀ᶠ n in atTop, adaptiveRowLogScore G x s n ≤ C := by
  classical
  by_cases hr : ∀ N, ∃ n ≥ N, G.betState x n = s
  · have hrow (a : Fin b) : 0 < G.factor s a := by
      obtain ⟨n,hn,ha⟩ := adaptiveRecurrentLetter_occurs hb G x hd s hr a
      have H := hp n
      rw [hn,ha] at H
      exact H
    by_cases hU : ∀ a, G.factor s a = 1
    · refine ⟨0,Eventually.of_forall (fun n => ?_)⟩
      unfold adaptiveRowLogScore
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro t _
      simp [hU]
    · obtain ⟨a,ha⟩ := not_forall.mp hU
      let m : ℝ := (∑ a : Fin b, Real.log (G.factor s a)) / (b : ℝ)
      have hm : m < 0 := (adaptiveAlphabetLogMean hb G s hrow).2 ⟨a,ha⟩
      obtain ⟨δ,hδ,hfreq⟩ := stateRecurrence hb x hd q G s hr
      have hneg : δ*m < 0 := mul_neg_of_pos_of_neg hδ hm
      have hlim := adaptiveDiscrepancyScore_tendsto G x s
        (fun a => adaptiveAlphabetBalance_of_dimensionNormal hb (by decide : 0 < (2 : ℕ))
          x hd G s a)
      have herr := hlim.eventually (Iio_mem_nhds (neg_pos.mpr hneg))
      refine ⟨0,?_⟩
      filter_upwards [hfreq,herr,eventually_ge_atTop (1 : ℕ)] with n hn he hn'
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hrate : adaptiveRowLogScore G x s n / (n : ℝ) < 0 := by
        rw [adaptiveRowLogScore_decompose]
        calc
          _ ≤ δ*m + ∑ a : Fin b, adaptiveAlphabetDiscrepancy G x s a n *
                Real.log (G.factor s a) :=
            add_le_add (mul_le_mul_of_nonpos_right hn hm.le) le_rfl
          _ < δ*m + -(δ*m) := add_lt_add_of_le_of_lt le_rfl he
          _ = 0 := add_neg_cancel _
      have hraw := (div_lt_iff₀ hnR).mp hrate
      rw [zero_mul] at hraw
      exact hraw.le
  · obtain ⟨N,hN⟩ := not_forall.mp hr
    have hno (n : ℕ) (hn : N ≤ n) : G.betState x n ≠ s :=
      fun h => hN ⟨n,hn,h⟩
    have hconst (d : ℕ) :
        adaptiveRowLogScore G x s (N+d) = adaptiveRowLogScore G x s N := by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Nat.add_succ, rowLogScore_succ, ih,
          if_neg (hno (N+d) (by omega)), add_zero]
    refine ⟨adaptiveRowLogScore G x s N, eventually_atTop.2 ⟨N,?_⟩⟩
    intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hconst d).le

private theorem zeroCapital_tail {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (x : ℕ → Fin b)
    (N : ℕ) (hzero : G.finiteNormalizedCapital (prefixList x N) = 0) :
    ∀ n, N ≤ n → G.finiteNormalizedCapital (prefixList x n) = 0 := by
  have H (d : ℕ) : G.finiteNormalizedCapital (prefixList x (N+d)) = 0 := by
    induction d with
    | zero => exact hzero
    | succ d ih =>
      rw [Nat.add_succ, AdaptiveMultiheadGambler.prefixList_snoc',
        G.finiteNormalizedCapital_snoc, ih, zero_mul]
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact H d

private theorem capital_bounded_of_tail (f : ℕ → ℝ) (N : ℕ) (C : ℝ)
    (H : ∀ n, N ≤ n → f n ≤ C) : BddAbove (Set.range f) := by
  refine ⟨max C (∑ j ∈ Finset.range N, |f j|),?_⟩
  rintro z ⟨n,rfl⟩
  by_cases hn : n < N
  · have hs : |f n| ≤ ∑ j ∈ Finset.range N, |f j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr hn)
    exact (le_abs_self _).trans (hs.trans (le_max_right _ _))
  · exact (H n (Nat.le_of_not_lt hn)).trans (le_max_left _ _)

/-- Full two-head dimension bounds every normalized capital, including
tables with zero wagers. -/
theorem dimensionNormal_adaptiveCapital_bddAbove {b q : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hd : DimensionNormal 2 x)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) :
    BddAbove (Set.range (fun n => G.finiteNormalizedCapital (prefixList x n))) := by
  classical
  by_cases hz : ∃ t, G.factor (G.betState x t) (x t) = 0
  · obtain ⟨t,ht⟩ := hz
    have hzero : G.finiteNormalizedCapital (prefixList x (t+1)) = 0 := by
      rw [AdaptiveMultiheadGambler.prefixList_snoc', G.finiteNormalizedCapital_snoc,
        G.finiteBetState_prefix, ht, mul_zero]
    exact capital_bounded_of_tail _ (t+1) 0 (fun n hn =>
      (zeroCapital_tail G x (t+1) hzero n hn).le)
  · have hp (n : ℕ) : 0 < G.factor (G.betState x n) (x n) :=
      lt_of_le_of_ne (G.factor_nonneg _ _) (Ne.symm (fun h => hz ⟨n,h⟩))
    choose C hC using (fun s : Fin q => adaptiveRowLogScore_eventually_bounded hb G x hd hp s)
    have hgood : ∀ᶠ n in atTop, ∀ s : Fin q, adaptiveRowLogScore G x s n ≤ C s :=
      Filter.eventually_all.mpr hC
    obtain ⟨N,hN⟩ := eventually_atTop.1 hgood
    apply capital_bounded_of_tail _ N (Real.exp (∑ s, C s))
    intro n hn
    have hlog : Real.log (G.finiteNormalizedCapital (prefixList x n)) ≤ ∑ s, C s := by
      rw [adaptiveTapeLogCapital_rows G x hp n]
      exact Finset.sum_le_sum (fun s _ => hN n hn s)
    calc
      _ = Real.exp (Real.log (G.finiteNormalizedCapital (prefixList x n))) :=
        (Real.exp_log (adaptiveTapeCapital_pos G x hp n)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog

/-- Full two-head adaptive dimension excludes success at the fair parameter. -/
theorem dimensionNormal_implies_adaptiveRandom {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hd : DimensionNormal 2 x) : AdaptiveRandom 2 x := by
  intro q G hs
  obtain ⟨C,hC⟩ := dimensionNormal_adaptiveCapital_bddAbove hb x hd G
  obtain ⟨n,hn⟩ := hs (C+1)
  have hle : G.finiteNormalizedCapital (prefixList x n) ≤ C :=
    hC (Set.mem_range_self n)
  exact (not_le_of_gt (lt_add_of_pos_right C zero_lt_one)) (hn.trans hle)

/-- The adaptive two-head Schnorr–Stimm equivalence and its exponential witness. -/
theorem adaptiveGambling : AdaptiveGamblingStatement := by
  intro b hb x
  exact ⟨⟨dimensionNormal_implies_adaptiveRandom hb x,
      adaptiveRandom_implies_dimensionNormal hb x⟩,
    adaptiveExponentialGain_of_notDimensionNormal hb x⟩

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.adaptiveExponentialGain_of_notDimensionNormal
#print axioms Agafonov.Algthermo.adaptiveRandom_implies_dimensionNormal
#print axioms Agafonov.Algthermo.adaptiveRecurrentLetter_occurs
#print axioms Agafonov.Algthermo.adaptiveRowLogScore_eventually_bounded
#print axioms Agafonov.Algthermo.dimensionNormal_adaptiveCapital_bddAbove
#print axioms Agafonov.Algthermo.dimensionNormal_implies_adaptiveRandom
#print axioms Agafonov.Algthermo.adaptiveGambling
