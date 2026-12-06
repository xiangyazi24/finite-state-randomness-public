module
public import Agafonov.Algthermo.FiniteWordEntropyAssembly
public import Agafonov.Algthermo.PushdownDimension
@[expose] public section

/-! Necessary slice-cost conditions at equality in the half-barrier bound,
Proposition 9.2. At arbitrarily late successful aligned cutoffs, the
segment entropy is large and the paid-read deficit is small. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
open Agafonov.Algthermo.Storage.FiniteWordPieces
open Filter Topology
open scoped ENNReal Classical

noncomputable section

/-- A strict upper bound for unrestricted pushdown dimension admits a
successful gambler with a strictly smaller nonnegative exponent. -/
theorem exists_pushdown_success_of_dim_lt (τ : Timing) (x : Tape) (a : ℝ)
    (ha : pdDim τ false false x < a) :
    ∃ (G : PushdownGambler) (s : ℝ), G.InClass τ false ∧ 0 ≤ s ∧ s < a ∧
      succeeds false G.wordMass s x := by
  have hfin := pushdownExtendedDim_ne_top τ false false x
  have ha0 : 0 < a := ENNReal.toReal_nonneg.trans_lt ha
  have ht : extendedDim false (pdMasses τ false) x < ENNReal.ofReal a := by
    apply (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mp
    simpa only [pdDim, dimension, ENNReal.toReal_ofReal ha0.le] using ha
  unfold extendedDim at ht
  obtain ⟨_,⟨s,μ,hμ,hs,hw,rfl⟩,hlt⟩ := sInf_lt_iff.mp ht
  obtain ⟨G,hG,rfl⟩ := hμ
  have hslt : s < a := by
    have H := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top).mpr hlt
    simpa only [ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ha0.le] using H
  exact ⟨G,s,hG,hs,hslt,hw⟩

/-- A fixed multiple of the base-two logarithm is eventually at most
any prescribed positive linear overhead. -/
theorem logBits_eventually_le_linear (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, c * logBits (k : ℝ) ≤ ε * (k : ℝ) := by
  have hreal : Tendsto (fun t : ℝ => Real.log t ^ 1 / (1*t+0))
      atTop (𝓝 0) := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl : Tendsto (fun k : ℕ => Real.log (k : ℝ)/(k : ℝ)) atTop (𝓝 0) := by
    have h := hreal.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    change Tendsto (fun k : ℕ => Real.log (k : ℝ)^1/(1*(k : ℝ)+0))
      atTop (𝓝 0) at h
    simpa only [pow_one, one_mul, add_zero] using h
  have ht : Tendsto (fun k : ℕ => c*logBits (k : ℝ)/(k : ℝ)) atTop (𝓝 0) := by
    have H := hl.const_mul (c/Real.log 2)
    have E := H.congr (fun k : ℕ => show
      c/Real.log 2*(Real.log (k : ℝ)/(k : ℝ)) =
        c*logBits (k : ℝ)/(k : ℝ) by unfold logBits; ring)
    simpa only [mul_zero] using E
  filter_upwards [ht.eventually (eventually_lt_nhds hε),
    eventually_ge_atTop (1 : ℕ)] with k hk hk1
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hk1)).mp hk).le

/-- For a fixed gambler the logarithmic segment-description overhead and
the state-description cost are uniformly small at all large block widths. -/
theorem equality_overhead_eventually (G : PushdownGambler) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      2*sliceDescriptionOverhead G+3+
        2*logBits ((k : ℝ)+1)+
        4*logBits (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ)) ≤ ε*(k : ℝ) ∧
      logBits (G.states : ℝ) ≤ (ε/2)*(k : ℝ) := by
  let a := 2*sliceDescriptionOverhead G+3
  let C := a+2*2+4*(1+logBits (3+(pushdownTimeCoefficient G : ℝ)))
  have ha : 0 ≤ a := by
    dsimp only [a]
    linarith only [assembly_overhead_nonneg G]
  obtain ⟨L,hL⟩ := exists_nat_gt (logBits (G.states : ℝ)/(ε/2))
  have hL' : logBits (G.states : ℝ) ≤ (L : ℝ)*(ε/2) :=
    ((div_lt_iff₀ (half_pos hε)).mp hL).le
  filter_upwards [logBits_eventually_le_linear C ε hε,
    eventually_ge_atTop (max 2 L)] with k hk hkl
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hkl
  have hLk : L ≤ k := (le_max_right _ _).trans hkl
  have habsorb := (entropy_logarithmic_overhead_absorb a 2 4
    (pushdownTimeCoefficient G : ℝ) ha (by norm_num) (by norm_num)
    (Nat.cast_nonneg _)).2 k hk2
  change a+2*logBits ((k : ℝ)+1)+
    4*logBits (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ)) ≤
      C*logBits (k : ℝ) at habsorb
  refine ⟨?_,?_⟩
  · exact habsorb.trans hk
  · calc
      _ ≤ (L : ℝ)*(ε/2) := hL'
      _ ≤ (k : ℝ)*(ε/2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLk) (half_pos hε).le
      _ = _ := mul_comm _ _

/-- For any fixed positive width, the empirical entropy of all sufficiently
late aligned prefixes is no smaller than dimension minus a prescribed error. -/
theorem aligned_entropy_eventually_lower (x : Tape) (d ε : ℝ)
    (hd : fsDim false x = d) (hε : 0 < ε) (k : ℕ) (hk : 1 ≤ k) :
    ∃ L : ℕ, ∀ N ≥ L, 1 ≤ N →
      (d-ε/2)*(k : ℝ) ≤ alignedEntropy (prefixList x (N*k)) k N := by
  let f (n : ℕ) := (empiricalBlockLaw x k n).entropyBits
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have H := (alignedEntropyDimension x k hk).1
  rw [hd] at H
  change d ≤ liminf f atTop/(k : ℝ) at H
  have hlow : (d-ε/2)*(k : ℝ) < liminf f atTop :=
    (mul_lt_mul_of_pos_right (sub_lt_self d (half_pos hε)) hkr).trans_le
      ((le_div_iff₀ hkr).mp H)
  have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0, fun n => (empiricalBlockLaw x k n).entropyBits_nonneg⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlow hb)
  refine ⟨L+1, fun N hN hpos => ?_⟩
  rw [alignedEntropy_tape_eq x k N hpos]
  exact (hL (N-1) (by omega)).le

/-- The arithmetic consequences of the two finite-word segment estimates. -/
theorem equality_cost_at_aligned_word (G : PushdownGambler) (w : Word)
    (d ε : ℝ) (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hw : w.length = N*k) (hm : 0 < G.wordMass w)
    (hcost : logBits (1/G.wordMass w) ≤ (d/2+ε)*(N : ℝ)*(k : ℝ))
    (hent : (d-ε/2)*(k : ℝ) ≤ alignedEntropy w k N)
    (hstate : logBits (G.states : ℝ) ≤ (ε/2)*(k : ℝ))
    (hover : 2*sliceDescriptionOverhead G+3+
      2*logBits ((k : ℝ)+1)+
      4*logBits (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ)) ≤ ε*(k : ℝ)) :
    logBits (1/G.wordMass w) - pushCost G w k N ≤ 4*ε*(N : ℝ)*(k : ℝ) ∧
    (d/2-2*ε)*(k : ℝ) ≤ segmentEntropy G w k N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc := pushdown_entropy_le_segmentEntropy G k N w hN hw hm
  have hs := segmentEntropy_le_pushCost G w k N (by omega) hN hw hm
  have hcost' : logBits (1/G.wordMass w)/(N : ℝ) ≤ (d/2+ε)*(k : ℝ) := by
    apply (div_le_iff₀ hNr).mpr
    calc
      _ ≤ (d/2+ε)*(N : ℝ)*(k : ℝ) := hcost
      _ = _ := by ring
  have hseg : (d/2-2*ε)*(k : ℝ) ≤ segmentEntropy G w k N := by
    linarith only [hcost', hent, hstate, hc]
  have hseg' : segmentEntropy G w k N ≤ pushCost G w k N/(N : ℝ)+ε*(k : ℝ) := by
    linarith only [hs, hover]
  have hdef : logBits (1/G.wordMass w)/(N : ℝ) - pushCost G w k N/(N : ℝ) ≤
      4*ε*(k : ℝ) := by linarith only [hcost', hseg, hseg']
  refine ⟨?_,hseg⟩
  have h := mul_le_mul_of_nonneg_right hdef hNr.le
  rw [sub_mul, div_mul_cancel₀ _ hNr.ne', div_mul_cancel₀ _ hNr.ne'] at h
  calc
    _ ≤ 4*ε*(k : ℝ)*(N : ℝ) := h
    _ = _ := by ring

end
end Agafonov.Algthermo.Pushdown

namespace Agafonov.Algthermo.Storage

open Agafonov.Algthermo.Pushdown
open Filter
open scoped Classical

/-- Equality of the finite-state and doubled pushdown dimensions forces
near-total paid read cost and large segment entropy at cofinal cutoffs. -/
theorem equalityCost_holds : equalityCostStatement := by
  intro τ x d ε hd hpd _ hε _
  obtain ⟨G,s,hG,_,hslt,hwin⟩ := exists_pushdown_success_of_dim_lt τ x (d/2+ε/2)
    (by rw [hpd]; linarith only [hε])
  obtain ⟨K,hK⟩ := eventually_atTop.mp (equality_overhead_eventually G ε hε)
  obtain ⟨M,hM⟩ := exists_nat_gt (s/(ε/2))
  have hM' : s ≤ (M : ℝ)*(ε/2) := ((div_lt_iff₀ (half_pos hε)).mp hM).le
  refine ⟨G,max K 2,hG,le_max_right _ _,?_⟩
  intro k hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  obtain ⟨hover,hstate⟩ := hK k ((le_max_left _ _).trans hk)
  obtain ⟨L,hL⟩ := aligned_entropy_eventually_lower x d ε hd hε k hk1
  rw [frequently_atTop]
  intro P
  obtain ⟨N,hNbig,hN,hm,hc⟩ :=
    pushdownAlignedCost_cofinal G x s false hwin k (by omega) (max (max P L) M)
  have hPN : P ≤ N := (le_max_left P L).trans ((le_max_left _ _).trans hNbig)
  have hLN : L ≤ N := (le_max_right P L).trans ((le_max_left _ _).trans hNbig)
  have hMN : M ≤ N := (le_max_right _ _).trans hNbig
  have hNε : s ≤ (N : ℝ)*(ε/2) :=
    hM'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) (half_pos hε).le)
  have hcost : logBits (1/G.wordMass (prefixList x (N*k))) ≤
      (d/2+ε)*(N : ℝ)*(k : ℝ) := by
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ hkr.le)
    calc
      s*((N : ℝ)+1) = s*(N : ℝ)+s := by ring
      _ ≤ (d/2+ε/2)*(N : ℝ)+(N : ℝ)*(ε/2) :=
        add_le_add (mul_le_mul_of_nonneg_right hslt.le (Nat.cast_nonneg _)) hNε
      _ = _ := by ring
  have hE := hL N hLN hN
  obtain ⟨hgap,hseg⟩ := equality_cost_at_aligned_word G (prefixList x (N*k))
    d ε k N hk2 hN (prefix_length x (N*k)) hm hcost hE hstate hover
  exact ⟨N,hPN,hm,hcost,hgap,hseg⟩

end Agafonov.Algthermo.Storage
