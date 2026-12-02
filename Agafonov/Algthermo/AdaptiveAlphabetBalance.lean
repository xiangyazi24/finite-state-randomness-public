-- Agafonov/Algthermo/AdaptiveAlphabetBalance.lean
import Agafonov.Algthermo.AdaptiveCapitalRate
import Agafonov.Algthermo.AffineProbeProfiles
import Agafonov.Algthermo.SelectionOutputRate

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

noncomputable section

/-- Joint state and letter frequencies, measured in physical time. -/
def adaptiveJointFrequency {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (s : Fin q) (a : Fin b) (n : ℕ) : ℝ :=
  frequency (fun t => (G.betState x t, x t) = (s,a)) n

/-- State frequencies are the marginals of the joint frequencies. -/
theorem adaptiveJointFrequency_marginal {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (s : Fin q) (n : ℕ) :
    frequency (fun t => G.betState x t = s) n =
      ∑ a : Fin b, adaptiveJointFrequency G x s a n := by
  classical
  let y : ℕ → Fin q × Fin b := fun t => (G.betState x t, x t)
  let score : Fin q × Fin b → ℝ := fun z => if z.1 = s then 1 else 0
  calc
    _ = (∑ t ∈ Finset.range n, score (y t)) / (n : ℝ) := by
      rw [event_frequency_eq_sum]
      apply congrArg (fun v : ℝ => v / (n : ℝ))
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : G.betState x t = s <;> simp [score, y, ht]
    _ = ∑ z : Fin q × Fin b, frequency (fun t => y t = z) n * score z :=
      affineEmpiricalScore_eq y score n
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ a : Fin b, frequency (fun t => y t = (s,a)) n * score (s,a) := by
          apply Finset.sum_eq_single s
          · intro u _ hu
            simp [score, hu]
          · intro hs
            exact (hs (Finset.mem_univ s)).elim
        _ = _ := by simp [score, adaptiveJointFrequency, y]

/-- Absolute-time discrepancy from a uniform conditional letter law. -/
def adaptiveAlphabetDiscrepancy {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (s : Fin q) (a : Fin b) (n : ℕ) : ℝ :=
  adaptiveJointFrequency G x s a n -
    (∑ v : Fin b, adaptiveJointFrequency G x s v n) / (b : ℝ)

private theorem observation_subseq {D : Type*} [Fintype D]
    (y : ℕ → D) (cut : ℕ → ℕ) (hcut : ∀ n, n+1 ≤ cut n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : D → ℝ,
      (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
      ∀ z, Tendsto (fun n => frequency (fun t => y t = z) (cut (φ n)))
        atTop (𝓝 (p z)) := by
  classical
  letI : Encodable D := Fintype.toEncodable D
  let u : ℕ → (D → unitInterval) := fun n z =>
    ⟨frequency (fun t => y t = z) (cut n),
      frequency_mem_unitInterval (fun t => y t = z) (cut n)⟩
  have hcompact : IsCompact (Set.univ : Set (D → unitInterval)) := isCompact_univ
  letI : MetricSpace (D → unitInterval) := PiCountable.metricSpace
  obtain ⟨v, _, φ, hφ, hv⟩ := hcompact.tendsto_subseq (x := u)
    (fun n => Set.mem_univ (u n))
  let p : D → ℝ := fun z => (v z : ℝ)
  have hl (z : D) :
      Tendsto (fun n => frequency (fun t => y t = z) (cut (φ n)))
        atTop (𝓝 (p z)) := by
    have hc : Tendsto (fun n => u (φ n) z) atTop (𝓝 (v z)) := by
      have H := (tendsto_pi_nhds.1 hv) z
      simpa only [Function.comp_apply] using H
    exact (continuous_subtype_val.tendsto (v z)).comp hc
  have hs := tendsto_finsetSum Finset.univ (fun z _ => hl z)
  have hone (n : ℕ) : (∑ z : D, frequency (fun t => y t = z) (cut (φ n))) = 1 := by
    have hn : 0 < cut (φ n) := (Nat.succ_pos (φ n)).trans_le (hcut (φ n))
    calc
      _ = (∑ t ∈ Finset.range (cut (φ n)), (1 : ℝ)) / (cut (φ n) : ℝ) := by
        simpa only [mul_one] using (affineEmpiricalScore_eq y (fun _ => 1) (cut (φ n))).symm
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have hsum : (∑ z, p z) = 1 :=
    tendsto_nhds_unique hs (tendsto_const_nhds.congr (fun n => (hone n).symm))
  exact ⟨φ, hφ, p, fun z => (v z).property.1, hsum, hl⟩

private theorem cofinal_cut (cut : ℕ → ℕ) (hcut : ∀ n, n+1 ≤ cut n) :
    Tendsto cut atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hn.trans ((Nat.le_succ n).trans (hcut n))

private def alphabetReweight {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (Q : Fin q → Fin b → ℚ) (hp : ∀ s a, 0 < Q s a)
    (hs : ∀ s, ∑ a, Q s a = 1) :
    AdaptiveMultiheadGambler (Fin b) (Fin q) k where
  alphabet_card := G.alphabet_card
  start := G.start
  step := G.step
  bet := Q
  bet_nonneg s a := (hp s a).le
  bet_sum := hs

private theorem alphabetReweight_run {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (Q : Fin q → Fin b → ℚ) (hp : ∀ s a, 0 < Q s a)
    (hs : ∀ s, ∑ a, Q s a = 1) (x : ℕ → Fin b) (n : ℕ) :
    (alphabetReweight G Q hp hs).run x n = G.run x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun st : Fin q × (Fin k → ℕ) =>
      let r := G.step st.1 (fun i => x (st.2 i)) (x n)
      (r.1, fun i => st.2 i + (r.2 i).toNat)) ih

/-- Capital is positive if all actually encountered factors are positive. -/
theorem adaptiveTapeCapital_pos {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (x : ℕ → Fin b)
    (hp : ∀ t, 0 < G.factor (G.betState x t) (x t)) (n : ℕ) :
    0 < G.finiteNormalizedCapital (prefixList x n) := by
  induction n with
  | zero =>
    change 0 < G.finiteNormalizedCapital []
    rw [G.finiteNormalizedCapital_nil]
    exact zero_lt_one
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc',
      G.finiteNormalizedCapital_snoc, G.finiteBetState_prefix]
    exact mul_pos ih (hp n)

/-- The logarithmic capital identity needs positivity only on the actual run. -/
theorem adaptiveTapeLogCapital {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (x : ℕ → Fin b)
    (hp : ∀ t, 0 < G.factor (G.betState x t) (x t)) (n : ℕ) :
    Real.log (G.finiteNormalizedCapital (prefixList x n)) =
      ∑ t ∈ Finset.range n, Real.log (G.factor (G.betState x t) (x t)) := by
  induction n with
  | zero => simp [G.finiteNormalizedCapital_nil]
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc',
      G.finiteNormalizedCapital_snoc, G.finiteBetState_prefix,
      Real.log_mul (adaptiveTapeCapital_pos G x hp n).ne' (hp n).ne',
      ih, Finset.sum_range_succ]

/-- Full dimension forces vanishing discrepancy for every state and letter. -/
theorem adaptiveAlphabetBalance_of_dimensionNormal {b h q : ℕ}
    (hb : 2 ≤ b) (hh : 0 < h) (x : ℕ → Fin b) (hd : DimensionNormal h x)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h-1))
    (s : Fin q) (a : Fin b) :
    Tendsto (adaptiveAlphabetDiscrepancy G x s a) atTop (𝓝 0) := by
  classical
  by_cases H : Tendsto (adaptiveAlphabetDiscrepancy G x s a) atTop (𝓝 0)
  · exact H
  · exfalso
    let D := adaptiveAlphabetDiscrepancy G x s a
    have hnot := fun hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dist (D n) 0 < ε => H (Metric.tendsto_atTop.2 hlim)
    obtain ⟨ε, hε⟩ := not_forall.mp hnot
    have hεpos : 0 < ε := by
      by_cases hε' : 0 < ε
      · exact hε'
      · exact (hε (fun he => (hε' he).elim)).elim
    have hex (N : ℕ) : ∃ n ≥ N, ε ≤ dist (D n) 0 := by
      by_cases h : ∃ n ≥ N, ε ≤ dist (D n) 0
      · exact h
      · exact (hε (fun _ => ⟨N, fun n hn =>
          lt_of_not_ge (fun he => h ⟨n,hn,he⟩)⟩)).elim
    let cut : ℕ → ℕ := fun n => Classical.choose (hex (n+1))
    have hcut (n : ℕ) : n+1 ≤ cut n := (Classical.choose_spec (hex (n+1))).1
    have hbad (n : ℕ) : ε ≤ dist (D (cut n)) 0 :=
      (Classical.choose_spec (hex (n+1))).2
    let y : ℕ → Fin q × Fin b := fun t => (G.betState x t, x t)
    obtain ⟨φ,hφ,p,hp,hsum,hlim⟩ := observation_subseq y cut hcut
    let f := cut ∘ φ
    have hf : Tendsto f atTop atTop := (cofinal_cut cut hcut).comp hφ.tendsto_atTop
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    have hdef : (b : ℝ) * p (s,a) ≠ ∑ v : Fin b, p (s,v) := by
      intro he
      have hrow := tendsto_finsetSum (Finset.univ : Finset (Fin b))
        (fun v _ => hlim (s,v))
      have hD : Tendsto (fun n => D (f n)) atTop
          (𝓝 (p (s,a) - (∑ v : Fin b, p (s,v)) / (b : ℝ))) :=
        (hlim (s,a)).sub (hrow.div_const (b : ℝ))
      have hz : p (s,a) - (∑ v : Fin b, p (s,v)) / (b : ℝ) = 0 := by
        apply sub_eq_zero.mpr
        apply (eq_div_iff hbR.ne').mpr
        rw [mul_comm]
        exact he
      rw [hz] at hD
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hD ε hεpos
      exact (not_lt_of_ge (hbad (φ N))) (hN N le_rfl)
    have hmass : (∑ u : Fin q, ∑ v : Fin b, p (u,v)) = 1 := by
      rw [← Fintype.sum_prod_type]
      exact hsum
    obtain ⟨Q,hQ,hfair,hgain⟩ := conditionalPrediction q b hb
      (fun u v => p (u,v)) (fun u v => hp (u,v)) hmass ⟨s,a,hdef⟩
    let F := alphabetReweight G Q hQ hfair
    have hstate (n : ℕ) : F.betState x n = G.betState x n :=
      congrArg Prod.fst (alphabetReweight_run G Q hQ hfair x n)
    have hfactor (u : Fin q) (v : Fin b) :
        F.factor u v = (b : ℝ) * (Q u v : ℝ) := by
      change (Fintype.card (Fin b) : ℝ) * (Q u v : ℝ) = _
      rw [Fintype.card_fin]
    have hpos (n : ℕ) : 0 < F.factor (F.betState x n) (x n) := by
      rw [hfactor]
      exact mul_pos hbR (by exact_mod_cast hQ (F.betState x n) (x n))
    let score : Fin q × Fin b → ℝ := fun z => Real.log (F.factor z.1 z.2)
    have hscore : 0 < ∑ z, p z * score z := by
      rw [Fintype.sum_prod_type]
      simpa only [score,hfactor] using hgain
    obtain ⟨g,hg,hco⟩ := affineEmpiricalScore_cofinal y score p f hf hlim hscore
    have hcapital : ExponentialGain
        (fun n => F.finiteNormalizedCapital (prefixList x n)) := by
      have he : 1 < Real.exp g := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr hg
      refine ⟨Real.exp g,he,?_⟩
      intro N
      obtain ⟨n,hn,hl⟩ := hco N
      refine ⟨n,hn,?_⟩
      apply (Real.log_le_log_iff (pow_pos (Real.exp_pos g) n)
        (adaptiveTapeCapital_pos F x hpos n)).mp
      rw [Real.log_pow, Real.log_exp, adaptiveTapeLogCapital F x hpos n]
      simp only [hstate]
      exact (mul_comm (n : ℝ) g).le.trans hl
    have hlt := adim_lt_one_of_adaptiveExponentialGain hb hh F x hcapital
    change adim h {x} = 1 at hd
    rw [hd] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt

/-- State-specific accumulated log score, using zero off the state. -/
def adaptiveRowLogScore {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (x : ℕ → Fin b)
    (s : Fin q) (n : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ Finset.range n,
    if G.betState x t = s then Real.log (G.factor s (x t)) else 0

/-- The row's normalized score is its joint empirical scalar product. -/
theorem adaptiveRowLogScore_mean {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (x : ℕ → Fin b)
    (s : Fin q) (n : ℕ) :
    adaptiveRowLogScore G x s n / (n : ℝ) =
      ∑ a : Fin b, adaptiveJointFrequency G x s a n * Real.log (G.factor s a) := by
  classical
  let y : ℕ → Fin q × Fin b := fun t => (G.betState x t, x t)
  let score : Fin q × Fin b → ℝ :=
    fun z => if z.1 = s then Real.log (G.factor s z.2) else 0
  calc
    _ = ∑ z : Fin q × Fin b, frequency (fun t => y t = z) n * score z :=
      affineEmpiricalScore_eq y score n
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ a : Fin b, frequency (fun t => y t = (s,a)) n * score (s,a) := by
          apply Finset.sum_eq_single s
          · intro u _ hu
            simp [score, hu]
          · intro hs
            exact (hs (Finset.mem_univ s)).elim
        _ = _ := by simp [score, adaptiveJointFrequency, y]

/-- Row log scores add to the log capital when no encountered wager vanishes. -/
theorem adaptiveTapeLogCapital_rows {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k) (x : ℕ → Fin b)
    (hp : ∀ t, 0 < G.factor (G.betState x t) (x t)) (n : ℕ) :
    Real.log (G.finiteNormalizedCapital (prefixList x n)) =
      ∑ s : Fin q, adaptiveRowLogScore G x s n := by
  classical
  rw [adaptiveTapeLogCapital G x hp n]
  unfold adaptiveRowLogScore
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  symm
  rw [Finset.sum_eq_single (G.betState x t)]
  · rw [if_pos rfl]
  · intro u _ hu
    exact if_neg (Ne.symm hu)
  · intro hu
    exact (hu (Finset.mem_univ _)).elim

/-- Fair strictly positive factors have nonpositive mean log, with strict
inequality for a nonuniform row. -/
theorem adaptiveAlphabetLogMean {b q k : ℕ}
    (hb : 2 ≤ b) (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (s : Fin q) (hp : ∀ a, 0 < G.factor s a) :
    (∑ a : Fin b, Real.log (G.factor s a)) / (b : ℝ) ≤ 0 ∧
    ((∃ a, G.factor s a ≠ 1) →
      (∑ a : Fin b, Real.log (G.factor s a)) / (b : ℝ) < 0) := by
  classical
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hsum : (∑ a : Fin b, (G.factor s a - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, G.sum_factor]
    simp
  constructor
  · apply (div_le_iff₀ hbR).mpr
    rw [zero_mul, ← hsum]
    exact Finset.sum_le_sum (fun a _ => Real.log_le_sub_one_of_pos (hp a))
  · rintro ⟨a,ha⟩
    apply (div_lt_iff₀ hbR).mpr
    rw [zero_mul, ← hsum]
    exact Finset.sum_lt_sum (fun v _ => Real.log_le_sub_one_of_pos (hp v))
      ⟨a,Finset.mem_univ a,Real.log_lt_sub_one_of_pos (hp a) ha⟩

/-- The discrepancy score is the error between the true row rate and
the rate obtained by using its uniform conditional law. -/
theorem adaptiveRowLogScore_decompose {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (s : Fin q) (n : ℕ) :
    adaptiveRowLogScore G x s n / (n : ℝ) =
      frequency (fun t => G.betState x t = s) n *
        ((∑ a : Fin b, Real.log (G.factor s a)) / (b : ℝ)) +
      ∑ a : Fin b, adaptiveAlphabetDiscrepancy G x s a n * Real.log (G.factor s a) := by
  rw [adaptiveRowLogScore_mean, adaptiveJointFrequency_marginal G x s n]
  unfold adaptiveAlphabetDiscrepancy
  let R : ℝ := ∑ v : Fin b, adaptiveJointFrequency G x s v n
  change (∑ a : Fin b, adaptiveJointFrequency G x s a n * Real.log (G.factor s a)) =
    R * ((∑ a : Fin b, Real.log (G.factor s a)) / (b : ℝ)) +
      ∑ a : Fin b, (adaptiveJointFrequency G x s a n - R / (b : ℝ)) *
        Real.log (G.factor s a)
  calc
    _ = ∑ a : Fin b, (R / (b : ℝ) * Real.log (G.factor s a) +
        (adaptiveJointFrequency G x s a n - R / (b : ℝ)) * Real.log (G.factor s a)) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- A vanishing discrepancy makes its contribution to the row rate vanish. -/
theorem adaptiveDiscrepancyScore_tendsto {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (s : Fin q)
    (H : ∀ a, Tendsto (adaptiveAlphabetDiscrepancy G x s a) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ a : Fin b, adaptiveAlphabetDiscrepancy G x s a n *
      Real.log (G.factor s a)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin b))
    (fun a _ => (H a).mul_const (Real.log (G.factor s a)))
  simpa only [zero_mul, Finset.sum_const_zero] using h

/-- Absolute-time state-letter balance characterizes full adaptive dimension.
The reverse direction uses full-support smoothing only for exponential gain. -/
theorem adaptiveAlphabetBalance {b h : ℕ} (hb : 2 ≤ b) (hh : 0 < h)
    (x : ℕ → Fin b) :
    DimensionNormal h x ↔
      ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (h-1)) s a,
        Tendsto (adaptiveAlphabetDiscrepancy G x s a) atTop (𝓝 0) := by
  constructor
  · intro hd q G s a
    exact adaptiveAlphabetBalance_of_dimensionNormal hb hh x hd G s a
  · intro hbal
    change adim h {x} = 1
    apply le_antisymm (adim_le_one hb hh {x})
    apply le_of_not_gt
    intro hlt
    have hne : (adaptiveSuccessParameters h ({x} : Set (ℕ → Fin b))).Nonempty :=
      ⟨2,adaptiveParameters_above_one hb hh {x} (by norm_num : (1 : ℝ) < 2)⟩
    change sInf (adaptiveSuccessParameters h ({x} : Set (ℕ → Fin b))) < 1 at hlt
    obtain ⟨s,hs,hslt⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hs with ⟨_,_,q,_,G,C,hC,hwin⟩
    obtain ⟨t,hst,ht⟩ := exists_between hslt
    obtain ⟨F,hpos,hgain⟩ := exists_positiveSelectionCapital hb G x C s t hC hst
      (hwin x (by simp))
    have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hbpos : (0 : ℝ) < b := zero_lt_one.trans hbR
    have hp (u : Fin q) (a : Fin b) : 0 < F.factor u a := by
      unfold AdaptiveMultiheadGambler.factor
      exact mul_pos (Nat.cast_pos.mpr (show 0 < Fintype.card (Fin b) from by
        rw [Fintype.card_fin]
        omega)) (by exact_mod_cast hpos u a)
    let E (u : Fin q) (n : ℕ) : ℝ :=
      ∑ a : Fin b, adaptiveAlphabetDiscrepancy F x u a n * Real.log (F.factor u a)
    have hE (u : Fin q) : Tendsto (E u) atTop (𝓝 0) :=
      adaptiveDiscrepancyScore_tendsto F x u (hbal q F u)
    have hsum : Tendsto (fun n => ∑ u : Fin q, E u n) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum (Finset.univ : Finset (Fin q)) (fun u _ => hE u))
    have hupper (n : ℕ) :
        Real.log (F.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) ≤
          ∑ u : Fin q, E u n := by
      rw [adaptiveTapeLogCapital_rows F x (fun j => hp _ _) n, Finset.sum_div]
      apply Finset.sum_le_sum
      intro u _
      rw [adaptiveRowLogScore_decompose]
      exact add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos
          (frequency_mem_unitInterval (fun j => F.betState x j = u) n).1
          (adaptiveAlphabetLogMean hb F u (hp u)).1)
    let c : ℝ := (1-t) * Real.log b
    have hc : 0 < c := mul_pos (sub_pos.mpr ht) (Real.log_pos hbR)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hsum.eventually (Iio_mem_nhds hc))
    obtain ⟨n,hn,hraw⟩ := hgain (max N 1)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hbpos ((1-t)*(n : ℝ))) hraw
    rw [Real.log_rpow hbpos] at hlog
    have hlo : c ≤ Real.log (F.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) := by
      apply (le_div_iff₀ hnR).mpr
      calc
        c * (n : ℝ) = ((1-t)*(n : ℝ)) * Real.log b := by dsimp [c]; ring
        _ ≤ _ := hlog
    exact (not_lt_of_ge (hlo.trans (hupper n))) (hN n ((le_max_left N 1).trans hn))

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.adaptiveJointFrequency_marginal
#print axioms Agafonov.Algthermo.adaptiveTapeCapital_pos
#print axioms Agafonov.Algthermo.adaptiveTapeLogCapital
#print axioms Agafonov.Algthermo.adaptiveAlphabetBalance_of_dimensionNormal
#print axioms Agafonov.Algthermo.adaptiveRowLogScore_mean
#print axioms Agafonov.Algthermo.adaptiveTapeLogCapital_rows
#print axioms Agafonov.Algthermo.adaptiveAlphabetLogMean
#print axioms Agafonov.Algthermo.adaptiveRowLogScore_decompose
#print axioms Agafonov.Algthermo.adaptiveDiscrepancyScore_tendsto
#print axioms Agafonov.Algthermo.adaptiveAlphabetBalance
