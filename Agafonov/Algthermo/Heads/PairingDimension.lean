module
public import Agafonov.Algthermo.Heads.PairingDataLogBound
public import Agafonov.Algthermo.Heads.PairingGridInterpolation
public import Agafonov.Algthermo.Heads.AdaptiveFamily
@[expose] public section

/-!
# Full finite-head dimension of the pairing tape

The pairing law in the adaptive three-head separation (§7) has
subexponential flag and data capital for each fixed positive
betting table. A countable intersection gives one full dimension
tape at every finite head count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology
open scoped Classical

noncomputable section

private theorem pairingLogRate_ae {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hG : ∀ s b, 0 < G.bet s b) (c : ℝ) (hc : 0 < c) :
    ∀ᵐ z ∂pairingReferenceLaw, ∀ᶠ n : ℕ in atTop,
      Real.log (G.finiteNormalizedCapital (prefixList (pairedProductTape z) n))/(n : ℝ) < c := by
  let ε := c/4
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [pairingReference_fst_ae _ pairingGridContacts_ae,
    pairingFreshDataCapital_ae_uniform G ε hε,pairingFlagCapital_ae_subexponential G ε hε]
    with z hz hdata hflags
  let tape := pairedProductTape z
  let pos (i : Fin k) (n : ℕ) := (G.run tape n).2 i
  obtain ⟨h,hcontact⟩ := hz
  have hpos (i : Fin k) (n : ℕ) : pos i n ≤ n := G.position_le tape n i
  have hmove (i : Fin k) (n : ℕ) : pos i (n+1) ≤ pos i n+1 := by
    unfold pos
    rw [AdaptiveMultiheadGambler.run]
    exact Nat.add_le_add_left (Bool.toNat_le _) _
  let H (j : ℕ) := Real.log 2*((k+1 : ℝ)*pairingGridContactBound j+pairingGridWidth j)
  have hH (j : ℕ) : 0 ≤ H j := by
    unfold H pairingGridContactBound pairingStrideBandBound
    positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hdata.and (hcontact.and
    ((tendsto_order.1 (pairingGridOverhead_zero k)).2 (ε/65536) (by positivity))))
  have hL₀ (j : ℕ) : 0 < pairingGridWidth j := Nat.pow_pos (by decide : 0 < 4)
  filter_upwards [hflags,eventually_ge_atTop (pairingGridHorizon J+1)] with n hnflag hn
  have hn₁ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₁
  obtain ⟨j,hj,hnU,hUn⟩ := pairingGrid_enclosing J n (by omega)
  have hU₀ : 0 < (pairingGridHorizon j : ℝ) := hnR.trans_le (Nat.cast_le.mpr hnU)
  have hcj := (hJ j hj).2.1 k pos hpos hmove
  have hδ := (div_lt_iff₀ hU₀).mp ((hJ j hj).2.2)
  have hs : H j < ε*(n : ℝ) := by
    have H := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hUn) (show 0 ≤ ε/65536 by positivity)
    push_cast at H
    linarith only [hδ,H]
  have hblock := pairingDataLog_prefix_le G hG z h (pairingGridHorizon j) (pairingGridWidth j)
    (hL₀ j) ε hε.le (fun l hl =>
      ((hJ j hj).1 (l*pairingGridWidth j)
        ((Nat.mul_le_mul_right _ (Nat.le_succ l)).trans hl)).le) n hnU
  change Real.log (pairingDataCapital G (prefixList tape n)) ≤
    ε*(n : ℝ)+Real.log 2*((pairingGridContactCount h pos j : ℝ)+pairingGridWidth j) at hblock
  have hD : Real.log (pairingDataCapital G (prefixList tape n)) < 2*ε*(n : ℝ) := by
    have hlog₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hcharge := mul_le_mul_of_nonneg_left
      (add_le_add_left hcj (pairingGridWidth j : ℝ)) hlog₂
    change _ ≤ H j at hcharge
    linarith only [hblock,hcharge,hs]
  have hfactor (s : Fin q) (b : Fin 2) : 0 < G.factor s b := by
    unfold AdaptiveMultiheadGambler.factor
    exact mul_pos (by norm_num [Fintype.card_fin]) (by exact_mod_cast hG s b)
  have htotal := adaptiveTapeCapital_pos G tape (fun t => hfactor (G.betState tape t) (tape t)) n
  have hDpos := pairingDataCapital_pos G hG (prefixList tape n)
  have hFpos : 0 < pairingFlagCapital G (prefixList tape n) := by
    rw [pairingCapital_factorization] at htotal
    by_contra! h
    exact htotal.not_ge (mul_nonpos_of_nonpos_of_nonneg h hDpos.le)
  have hF := Real.log_lt_log hFpos hnflag
  rw [Real.log_exp] at hF
  rw [pairingCapital_factorization,Real.log_mul hFpos.ne' hDpos.ne']
  apply (div_lt_iff₀ hnR).2
  dsimp only [ε] at hD hF
  linarith only [hD,hF,show 0 < c*(n : ℝ) from mul_pos hc hnR]

/-- Almost every actual pairing tape has full adaptive dimension
at every positive finite head count. -/
theorem pairingTape_ae_allHeadNormal : ∀ᵐ z ∂pairingReferenceLaw, AllHeadNormal (pairedProductTape z) := by
  have hfamily (k q : ℕ) : ∀ᵐ z ∂pairingReferenceLaw,
      ∀ G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k, (∀ s b, 0 < G.bet s b) →
        ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
          Real.log (G.finiteNormalizedCapital (prefixList (pairedProductTape z) n))/(n : ℝ) < c := by
    let := adaptiveGambler_countable q k
    apply ae_all_iff.mpr
    intro G
    by_cases hG : ∀ s b, 0 < G.bet s b
    · have H (m : ℕ) := pairingLogRate_ae G hG (1/((m : ℝ)+1)) (by positivity)
      filter_upwards [ae_all_iff.mpr H] with z hz _ c hc
      obtain ⟨m,hm⟩ := exists_nat_gt (1/c)
      have hmc : 1/((m : ℝ)+1) < c := by
        apply (div_lt_iff₀ (by positivity)).2
        have H := (div_lt_iff₀ hc).1 hm
        linarith only [H,hc]
      exact (hz m).mono (fun _ hn => hn.trans hmc)
    · exact ae_of_all _ (fun _ hk => (hG hk).elim)
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (hfamily k))] with z hz
  exact allHeadNormal_of_logRate_bound (by decide) (pairedProductTape z) (fun h _ => hz (h-1))

end
end Agafonov.Algthermo.Heads
