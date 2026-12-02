import Agafonov.DimensionBaseline
import Agafonov.FSD.BHVLogLoss
import Agafonov.FSD.FrequencyDimension
import Agafonov.FSD.UniformGambler

/-!
# Log-loss dimensions and finite-state gales

Bourke, Hitchcock and Vinodchandran (2005), Section 2.1 and Theorem 6.1.
The finite-word likelihood identifies predictor loss and unit-seed gale
capital. Taking infima of strict covering thresholds preserves the dimension.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped ENNReal

noncomputable section

private def likelihoodGale (P : Predictor) (s : ℝ) (w : Word) : ℝ :=
  (2 : ℝ) ^ (s * (w.length : ℝ)) * P.wordProbability w

private theorem weighted_gale_eq {Q : Type} (G : WeightedGambler
    (LetterDistribution.uniform 2 (by decide)) Q)
    (s : ℝ) (w : Word) :
    G.galeValue s G.start (w.map encodeBit) =
      (2 : ℝ) ^ (s * (w.length : ℝ)) *
        ((LetterDistribution.uniform 2 (by decide)).wordMass (w.map encodeBit) *
          G.capital G.start (w.map encodeBit)) := by
  have hm : (LetterDistribution.uniform 2 (by decide)).wordMass (w.map encodeBit) = (2 : ℝ) ^ (-(w.length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), LetterDistribution.uniform_wordMass,
      List.length_map, Real.rpow_natCast]
    rfl
  unfold WeightedGambler.galeValue
  rw [hm, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

private theorem word_loss_rate_of_pos (P : Predictor) (w : Word) (h : 0 < w.length)
    (hp : P.wordProbability w ≠ 0) :
    P.logLoss w / (w.length : ℝ≥0∞) =
      ENNReal.ofReal (-Real.logb 2 (P.wordProbability w) / (w.length : ℝ)) := by
  rw [Predictor.logLoss_eq_wordProbability, if_neg hp,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr h), ENNReal.ofReal_natCast]

private theorem short_loss_large_gale (P : Predictor) (w : Word) (hw : 0 < w.length)
    (s t : ℝ) (h : P.logLoss w / (w.length : ℝ≥0∞) < ENNReal.ofReal t) :
    (2 : ℝ) ^ ((s - t) * (w.length : ℝ)) < likelihoodGale P s w := by
  let p := P.wordProbability w
  have hp : p ≠ 0 := by
    intro hz
    rw [P.logLoss_eq_wordProbability, if_pos hz,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top w.length)] at h
    exact (not_lt_of_ge le_top) h
  have hp' : 0 < p := lt_of_le_of_ne (P.wordProbability_mem w).1 (Ne.symm hp)
  have h0 : 0 ≤ -Real.logb 2 p :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hp'.le (P.wordProbability_mem w).2)
  have hr : -Real.logb 2 p / (w.length : ℝ) < t := by
    rw [word_loss_rate_of_pos P w hw hp] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg h0 (Nat.cast_nonneg _))).mp h
  have hr' := (div_lt_iff₀ (Nat.cast_pos.mpr hw : (0 : ℝ) < w.length)).mp hr
  change (2 : ℝ) ^ ((s - t) * (w.length : ℝ)) < (2 : ℝ) ^ (s * (w.length : ℝ)) * p
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp',
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  linarith only [hr']

private theorem large_loss_small_gale (P : Predictor) (w : Word) (hw : 0 < w.length)
    (s : ℝ) (hs : 0 ≤ s)
    (h : ENNReal.ofReal s < P.logLoss w / (w.length : ℝ≥0∞)) :
    likelihoodGale P s w ≤ 1 := by
  let p := P.wordProbability w
  by_cases hp : P.wordProbability w = 0
  · simp only [likelihoodGale, hp, mul_zero, zero_le_one]
  have hp' : 0 < p := lt_of_le_of_ne (P.wordProbability_mem w).1 (Ne.symm hp)
  rw [word_loss_rate_of_pos P w hw hp] at h
  have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp h
  have he := (lt_div_iff₀ (Nat.cast_pos.mpr hw : (0 : ℝ) < w.length)).mp h'
  have hpow : (2 : ℝ) ^ (s * (w.length : ℝ) + Real.logb 2 p) ≤ (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [he])
  change (2 : ℝ) ^ (s * (w.length : ℝ)) * p ≤ 1
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp',
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simpa only [Real.rpow_zero] using hpow

private theorem gap_grows {s t : ℝ} (hst : t < s) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ ((s - t) * ((n + 1 : ℕ) : ℝ))) atTop atTop := by
  have hb : 1 < (2 : ℝ) ^ (s - t) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hst)
  have h := (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast] using h

private theorem succeeds_of_lowerLoss_lt (P : Predictor) (S : Sequence) {s : ℝ} (hs : 0 ≤ s)
    (h : P.lowerLoss S < ENNReal.ofReal s) : Succeeds (likelihoodGale P s) S := by
  obtain ⟨q, hlow, hhigh⟩ := exists_between h
  have hfin : q ≠ ∞ := (hhigh.trans ENNReal.ofReal_lt_top).ne
  let t := q.toReal
  have hts : t < s :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hhigh |>.trans_eq (ENNReal.toReal_ofReal hs)
  rw [← ENNReal.ofReal_toReal hfin] at hlow
  have hf : ∃ᶠ n : ℕ in atTop,
      P.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1) < ENNReal.ofReal t :=
    frequently_lt_of_liminf_lt (h := hlow)
  intro M N
  have hg := (gap_grows hts).eventually (eventually_gt_atTop M)
  obtain ⟨n, hn, hq, hM⟩ := frequently_atTop.mp (hf.and_eventually hg) N
  refine ⟨n + 1, hn.trans (Nat.le_succ n), hM.trans ?_⟩
  have hlen : (pref S (n + 1)).length = n + 1 := by simp only [pref, List.length_ofFn]
  simpa only [hlen] using short_loss_large_gale P (pref S (n + 1))
    (hlen.symm ▸ Nat.succ_pos n) s t (by simpa only [hlen, Nat.cast_add, Nat.cast_one] using hq)

private theorem lowerLoss_le_of_succeeds (P : Predictor) (S : Sequence) {s : ℝ} (hs : 0 ≤ s)
    (h : Succeeds (likelihoodGale P s) S) : P.lowerLoss S ≤ ENNReal.ofReal s := by
  by_contra! hn
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal s < P.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1) :=
    eventually_lt_of_lt_liminf hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨m, hm, hg⟩ := h 1 (N + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hlen : (pref S (n + 1)).length = n + 1 := by simp only [pref, List.length_ofFn]
  have hrate := hN n (by omega)
  have hsmall := large_loss_small_gale P (pref S (n + 1)) (hlen.symm ▸ Nat.succ_pos n) s hs
    (by simpa only [hlen, Nat.cast_add, Nat.cast_one] using hrate)
  exact (not_lt_of_ge hsmall) hg

private theorem upperLoss_le_of_strong_gale (P : Predictor) (S : Sequence) {s : ℝ} (hs : 0 ≤ s)
    (h : Tendsto (fun n => likelihoodGale P s (pref S n)) atTop atTop) :
    P.upperLoss S ≤ ENNReal.ofReal s := by
  by_contra! hn
  have hf : ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal s < P.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1) :=
    frequently_lt_of_lt_limsup (h := hn)
  have hlarge := (h.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop (1 : ℝ))
  obtain ⟨n, hn, hg⟩ := (hf.and_eventually hlarge).exists
  have hlen : (pref S (n + 1)).length = n + 1 := prefix_length S (n + 1)
  have hsmall := large_loss_small_gale P (pref S (n + 1)) (hlen.symm ▸ Nat.succ_pos n) s hs
    (by simpa only [hlen, Nat.cast_add, Nat.cast_one] using hn)
  exact (not_lt_of_ge hsmall) hg

/-- Ordinary and strong success of a rational uniform binary gambler
bound the corresponding loss rates of its predictor (Section 2.1). -/
theorem ofWeightedGambler_loss_le {Q : Type} [Fintype Q] (G : WeightedGambler binaryLaw Q)
    (hG : G.RationalWagers) (S : Sequence) {s : ℝ} (hs : 0 ≤ s) :
    (G.GaleSucceeds s (encodeBit ∘ S) →
      (FinitePredictor.ofWeightedGambler G hG).predictor.lowerLoss S ≤ ENNReal.ofReal s) ∧
    (G.GaleSucceedsStrongly s (encodeBit ∘ S) →
      (FinitePredictor.ofWeightedGambler G hG).predictor.upperLoss S ≤ ENNReal.ofReal s) := by
  let P := (FinitePredictor.ofWeightedGambler G hG).predictor
  have he (n : ℕ) :
      G.galeValue s G.start (prefixList (encodeBit ∘ S) n) = likelihoodGale P s (pref S n) := by
    have hmap : (pref S n).map encodeBit = prefixList (encodeBit ∘ S) n := List.map_ofFn
    rw [← hmap]
    change _ = (2 : ℝ) ^ (s * (pref S n).length) * P.wordProbability (pref S n)
    have hprob := FinitePredictor.ofWeightedGambler_probability G hG (pref S n)
    exact (weighted_gale_eq G s (pref S n)).trans (congrArg _ hprob.symm)
  constructor
  · intro h
    apply lowerLoss_le_of_succeeds P S hs
    intro M N
    obtain ⟨n, hn, hg⟩ := h M N
    exact ⟨n, hn, (he n) ▸ hg⟩
  · intro h
    apply upperLoss_le_of_strong_gale P S hs
    simpa only [WeightedGambler.GaleSucceedsStrongly, he] using h

private theorem oneAccount_of_predictor (P : FinitePredictor) :
    ∃ (G : Gambler), G.accounts = 1 ∧ ∀ s w, G.gale s w = likelihoodGale P.predictor s w := by
  obtain ⟨G, hone, _, he⟩ := exists_account_transport P.weightedGambler P.weightedGambler_rational
  refine ⟨G, hone, fun s w => ?_⟩
  exact (he s w).trans ((weighted_gale_eq P.weightedGambler s w).trans
    (congrArg (fun v : ℝ => (2 : ℝ) ^ (s * (w.length : ℝ)) * v)
      (P.weightedGambler_probability w)))

private theorem predictor_of_oneAccount (G : Gambler) (hone : G.accounts = 1) :
    ∃ P : FinitePredictor, ∀ s w,
      G.gale s w = (G.seed (G.sole hone) : ℝ) * likelihoodGale P.predictor s w := by
  obtain ⟨H, hr, hG⟩ := exists_weighted_transport G hone
  refine ⟨FinitePredictor.ofWeightedGambler H hr, fun s w => ?_⟩
  rw [hG]
  exact congrArg (fun v => (G.seed (G.sole hone) : ℝ) * v)
    ((weighted_gale_eq H s w).trans
      (congrArg _ (FinitePredictor.ofWeightedGambler_probability H hr w).symm))

/-- A predictor has a one-account realization with unit initial balance,
whose capital is its likelihood times the reciprocal uniform word mass (Section 2.1). -/
theorem exists_unit_account_of_predictor (P : FinitePredictor) :
    ∃ G : Gambler, G.accounts = 1 ∧ G.capital [] = 1 ∧
      ∀ w, (G.capital w : ℝ) = (2 : ℝ) ^ (w.length : ℝ) * P.predictor.wordProbability w := by
  obtain ⟨G, hG, he⟩ := oneAccount_of_predictor P
  have h (w : Word) : (G.capital w : ℝ) =
      (2 : ℝ) ^ (w.length : ℝ) * P.predictor.wordProbability w := by
    simpa only [Gambler.gale, likelihoodGale, sub_self, zero_mul, Real.rpow_zero, one_mul] using he 1 w
  have hs : (G.capital [] : ℝ) = 1 := by
    simpa [Predictor.wordProbability] using h []
  exact ⟨G, hG, by exact_mod_cast hs, h⟩

/-- A unit-seed one-account machine has a predictor that assigns its
normalized likelihood to every word (Section 2.1). -/
theorem exists_predictor_of_unit_account (G : Gambler) (hone : G.accounts = 1)
    (hseed : G.capital [] = 1) :
    ∃ P : FinitePredictor, ∀ w, (G.capital w : ℝ) =
      (2 : ℝ) ^ (w.length : ℝ) * P.predictor.wordProbability w := by
  obtain ⟨P, he⟩ := predictor_of_oneAccount G hone
  have hz : G.seed (G.sole hone) = 1 := by
    simpa only [G.capital_single hone [], Gambler.multiplier, mul_one] using hseed
  refine ⟨P, fun w => ?_⟩
  simpa only [Gambler.gale, likelihoodGale, hz, Rat.cast_one, sub_self, zero_mul,
    Real.rpow_zero, one_mul] using he 1 w

private theorem dimLoss_le_of_exponent (X : Set Sequence) {s : ℝ} (hs : s ∈ oneAccountExponents X) :
    (⨅ P : FinitePredictor, P.predictor.lowerLossOn X) ≤ ENNReal.ofReal s := by
  obtain ⟨hs, G, hone, hG⟩ := hs
  obtain ⟨P, he⟩ := predictor_of_oneAccount G hone
  refine (iInf_le _ P).trans (iSup_le fun S => ?_)
  have hp : (0 : ℝ) ≤ G.seed (G.sole hone) := by exact_mod_cast G.seed_nonneg (G.sole hone)
  by_cases hz : (G.seed (G.sole hone) : ℝ) = 0
  · obtain ⟨n, _, h⟩ := hG S.val S.property 0 0
    rw [he, hz, zero_mul] at h
    exact (lt_irrefl _ h).elim
  · apply lowerLoss_le_of_succeeds P.predictor S.val hs
    have h := hG S.val S.property
    have hEq : G.gale s = fun w => (G.seed (G.sole hone) : ℝ) * likelihoodGale P.predictor s w :=
      funext (he s)
    rw [hEq] at h
    exact (succeeds_mul_const (lt_of_le_of_ne hp (Ne.symm hz))).mp h

/-- The class log-loss dimension is its DLLM finite-state gale dimension
(Bourke, Hitchcock and Vinodchandran, 2005, Section 2.1). -/
theorem logLossDimension_holds : logLossDimensionStatement := by
  intro X
  let d : ℝ≥0∞ := ⨅ P : FinitePredictor, P.predictor.lowerLossOn X
  have d_ne_top : d ≠ ∞ := LT.lt.ne
    ((dimLoss_le_of_exponent X
      (mem_oneAccountExponents_of_dim_lt ((paperDim_le_one X).trans_lt (by norm_num : (1 : ℝ) < 2)))).trans_lt
        ENNReal.ofReal_lt_top)
  change d.toReal = paperDim X
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hx := mem_oneAccountExponents_of_dim_lt (X := X) (lt_add_of_pos_right (paperDim X) hε)
    have h := dimLoss_le_of_exponent X hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (paperDim_nonneg X) hε.le))
  · apply le_of_forall_pos_le_add
    intro ε hε
    let s := d.toReal + ε
    have hs : 0 ≤ s := add_nonneg ENNReal.toReal_nonneg hε.le
    have ht : d < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal d_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
        (lt_add_of_pos_right _ hε)
    obtain ⟨P, hP⟩ := iInf_lt_iff.mp ht
    obtain ⟨G, _, hG⟩ := oneAccount_of_predictor P
    apply paperDim_le_of_mem
    refine ⟨hs, G, fun S hS => ?_⟩
    have hL := (le_iSup (fun T : X => P.predictor.lowerLoss T.val) ⟨S, hS⟩).trans_lt hP
    have h := succeeds_of_lowerLoss_lt P.predictor S hs hL
    rw [show G.gale s = likelihoodGale P.predictor s from funext (hG s)]
    exact h

private theorem strongly_succeeds_of_upperLoss_lt (P : Predictor) (S : Sequence) {s : ℝ} (hs : 0 ≤ s)
    (h : P.upperLoss S < ENNReal.ofReal s) :
    Tendsto (fun n => likelihoodGale P s (pref S n)) atTop atTop := by
  obtain ⟨q, hlow, hhigh⟩ := exists_between h
  have hfin : q ≠ ∞ := (hhigh.trans ENNReal.ofReal_lt_top).ne
  let t := q.toReal
  have hts : t < s :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hhigh |>.trans_eq (ENNReal.toReal_ofReal hs)
  rw [← ENNReal.ofReal_toReal hfin] at hlow
  have he : ∀ᶠ n : ℕ in atTop,
      P.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1) < ENNReal.ofReal t :=
    eventually_lt_of_limsup_lt hlow
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_atTop_mono' atTop _ (gap_grows hts)
  filter_upwards [he] with n hn
  have hlen : (pref S (n + 1)).length = n + 1 := prefix_length S (n + 1)
  have h := short_loss_large_gale P (pref S (n + 1)) (hlen.symm ▸ Nat.succ_pos n) s t
    (by simpa only [hlen, Nat.cast_add, Nat.cast_one] using hn)
  simpa only [hlen] using h.le

private theorem strong_loss_singleton (S : Sequence) (P : Predictor) :
    P.upperLossOn {S} = P.upperLoss S := by
  unfold Predictor.upperLossOn
  exact le_antisymm (iSup_le fun T : ({S} : Set Sequence) =>
    (congrArg P.upperLoss (show T.val = S from T.property)).le)
      (le_iSup (fun T : ({S} : Set Sequence) => P.upperLoss T.val) ⟨S, rfl⟩)

/-- The rational-wager strong gale and rational predictor formulations
of the binary singleton dimension agree (Section 2.1). -/
theorem uniformStrongDimension_holds : uniformStrongDimensionStatement := by
  intro S
  unfold strongDimension
  simp only [strong_loss_singleton]
  let D : ℝ≥0∞ := ⨅ P : FinitePredictor, P.predictor.upperLoss S
  let T := finiteStateStrongSuccessExponents binaryLaw (encodeBit ∘ S)
  change D.toReal = sInf T
  have hfull : binaryLaw.FullSupport := by
    intro a
    change 0 < ((2 : ℕ) : ℝ)⁻¹
    norm_num
  have hT : T.Nonempty := finiteStateStrongSuccessExponents_nonempty (by decide) binaryLaw hfull (encodeBit ∘ S)
  have hD (s : ℝ) (hs : s ∈ T) : D ≤ ENNReal.ofReal s := by
    obtain ⟨hs0, Q, hQ, F, hF, h⟩ := hs
    letI : Fintype Q := hQ
    exact (iInf_le _ (FinitePredictor.ofWeightedGambler F hF)).trans
      ((ofWeightedGambler_loss_le F hF S hs0).2 h)
  have dtop : D ≠ ∞ := by
    obtain ⟨s, hs⟩ := hT
    exact LT.lt.ne ((hD s hs).trans_lt ENNReal.ofReal_lt_top)
  apply le_antisymm
  · apply le_csInf hT
    intro s hs
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD s hs)).trans_eq
      (ENNReal.toReal_ofReal hs.1)
  · apply le_of_forall_pos_le_add
    intro ε hε
    let s := D.toReal + ε
    have hs : 0 ≤ s := add_nonneg ENNReal.toReal_nonneg hε.le
    have hd : D < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal dtop]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
        (lt_add_of_pos_right _ hε)
    obtain ⟨P, hP⟩ := iInf_lt_iff.mp hd
    apply finiteStateStrongDimension_le_of_mem
    refine ⟨hs, Fin P.machine.states, inferInstance, P.weightedGambler,
      P.weightedGambler_rational, ?_⟩
    have he (n : ℕ) :
        P.weightedGambler.galeValue s P.weightedGambler.start (prefixList (encodeBit ∘ S) n) =
          likelihoodGale P.predictor s (pref S n) := by
      have hw : (pref S n).map encodeBit = prefixList (encodeBit ∘ S) n := List.map_ofFn
      rw [← hw]
      exact (weighted_gale_eq P.weightedGambler s (pref S n)).trans
        (congrArg (fun v : ℝ => (2 : ℝ) ^ (s * ((pref S n).length : ℝ)) * v)
          (P.weightedGambler_probability (pref S n)))
    change Tendsto (fun n => P.weightedGambler.galeValue s P.weightedGambler.start
      (prefixList (encodeBit ∘ S) n)) atTop atTop
    simp_rw [he]
    exact strongly_succeeds_of_upperLoss_lt P.predictor S hs hP

#print axioms ofWeightedGambler_loss_le
#print axioms exists_unit_account_of_predictor
#print axioms exists_predictor_of_unit_account
#print axioms logLossDimension_holds
#print axioms uniformStrongDimension_holds

end
end Agafonov.FSD.BHV
