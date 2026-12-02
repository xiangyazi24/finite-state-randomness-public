import Agafonov.Algthermo.CounterWordEntropy
import Agafonov.Algthermo.CounterMassInclusion
import Agafonov.Algthermo.AlignedEntropyDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Dimension of bounded counter predictors

The finite-word entropy estimate has coefficient one in the betting
cost. Its conditioning overhead is sublinear in the block length.
The two success modes use the corresponding aligned entropy extrema.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical ENNReal

noncomputable section

private def counterOverhead {m : ℕ} (G : CounterGambler m) (c k : ℕ) : ℝ :=
  logBits G.states + m * logBits (G.bound*(c+1)*(k+1)+2)

private theorem counterOverhead_small {m : ℕ} (G : CounterGambler m)
    (c : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ counterOverhead G c k/(k : ℝ) < ε := by
  let A : ℝ := (G.bound : ℝ)*((c : ℝ)+1)
  let B : ℝ := 2*A+2
  let C : ℝ := logBits G.states + (m : ℝ)*logBits B
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl : Tendsto (fun k : ℕ => Real.log (k : ℝ)/(k : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hconst : Tendsto (fun k : ℕ => C/(k : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  have ht : Tendsto (fun k : ℕ => C/(k : ℝ) +
      ((m : ℝ)/Real.log 2)*(Real.log (k : ℝ)/(k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      hconst.add (hl.const_mul ((m : ℝ)/Real.log 2))
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (ht.eventually (eventually_lt_nhds hε))).exists
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := zero_lt_one.trans_le hkR
  have ha : A ≤ A*(k : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR hA
  have hb : (2 : ℝ) ≤ 2*(k : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR (by norm_num : (0 : ℝ) ≤ 2)
  have hbound : A*((k : ℝ)+1)+2 ≤ B*(k : ℝ) := by
    calc
      _ = A*(k : ℝ)+(A+2) := by ring
      _ ≤ A*(k : ℝ)+(A*(k : ℝ)+2*(k : ℝ)) := add_le_add le_rfl (add_le_add ha hb)
      _ = _ := by dsimp only [B]; ring
  have hpos : 0 < A*((k : ℝ)+1)+2 := by positivity
  have hlg := Real.log_le_log hpos hbound
  rw [Real.log_mul hB.ne' hkp.ne'] at hlg
  have harg : (G.bound*(c+1)*(k+1)+2 : ℝ) = A*((k : ℝ)+1)+2 := by
    dsimp only [A]
  have hO : counterOverhead G c k ≤ C + ((m : ℝ)/Real.log 2)*Real.log (k : ℝ) := by
    unfold counterOverhead
    rw [harg]
    calc
      _ ≤ logBits G.states + (m : ℝ)*
          ((Real.log B+Real.log (k : ℝ))/Real.log 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlg hlog.le) (Nat.cast_nonneg m))
      _ = _ := by dsimp only [C,logBits]; ring
  refine ⟨k,hk,?_⟩
  calc
    _ ≤ (C+((m : ℝ)/Real.log 2)*Real.log (k : ℝ))/(k : ℝ) :=
      div_le_div_of_nonneg_right hO hkp.le
    _ = C/(k : ℝ)+((m : ℝ)/Real.log 2)*(Real.log (k : ℝ)/(k : ℝ)) := by ring
    _ < ε := he

private theorem counterCost_of_gale {m : ℕ} (G : CounterGambler m)
    (x : Tape) (s : ℝ) (n : ℕ)
    (h : 1 ≤ gale G.wordMass s (prefixList x n)) :
    0 < G.wordMass (prefixList x n) ∧
      logBits (1/G.wordMass (prefixList x n)) ≤ s*(n : ℝ) := by
  let z := G.wordMass (prefixList x n)
  let p := (2 : ℝ)^(s*(n : ℝ))
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hprod : 1 ≤ p*z := by
    unfold gale at h
    rw [prefix_length] at h
    exact h
  have hz : 0 < z := pos_of_mul_pos_right (zero_lt_one.trans_le hprod) hp.le
  have hdiv : 1/z ≤ p := (div_le_iff₀ hz).2 hprod
  refine ⟨hz,?_⟩
  change logBits (1/z) ≤ s*(n : ℝ)
  unfold logBits
  calc
    _ ≤ Real.log p/Real.log 2 := div_le_div_of_nonneg_right
      (Real.log_le_log (one_div_pos.mpr hz) hdiv) (Real.log_pos (by norm_num)).le
    _ = _ := by
      dsimp only [p]
      rw [Real.log_rpow (by norm_num : (0 : ℝ)<2),
        mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

private theorem counterCost_prefix {m : ℕ} (G : CounterGambler m)
    (x : Tape) (a n : ℕ) (han : a ≤ n)
    (h : 0 < G.wordMass (prefixList x n)) :
    0 < G.wordMass (prefixList x a) ∧
      logBits (1/G.wordMass (prefixList x a)) ≤
        logBits (1/G.wordMass (prefixList x n)) := by
  have hm := counterMass_prefix_mono G x a n han
    (counterMass_defined G _ h)
  have hp := h.trans_le hm
  refine ⟨hp,?_⟩
  unfold logBits
  rw [Real.log_div one_ne_zero hp.ne',Real.log_div one_ne_zero h.ne']
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.log_le_log h hm) _) (Real.log_pos (by norm_num)).le

private theorem counterEntropy_alignedCut {m : ℕ} (G : CounterGambler m)
    (c : ℕ) (hc : G.toCounterMachine.control.Bounded c)
    (x : Tape) (s ε : ℝ) (hs : 0 ≤ s)
    (k N n : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hsmall : s/(N : ℝ) ≤ ε)
    (hO : counterOverhead G c k/(k : ℝ) < ε)
    (hlo : N*k ≤ n) (hhi : n ≤ (N+1)*k)
    (hg : 1 ≤ gale G.wordMass s (prefixList x n)) :
    (empiricalBlockLaw x k (N-1)).entropyBits ≤ (s+2*ε)*(k : ℝ) := by
  obtain ⟨hpos,hcost⟩ := counterCost_of_gale G x s n hg
  obtain ⟨hpos',hcost'⟩ := counterCost_prefix G x (N*k) n hlo hpos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnr : (n : ℝ) ≤ (N : ℝ)*(k : ℝ)+(k : ℝ) := by
    exact_mod_cast (show n ≤ N*k+k by simpa only [Nat.succ_mul] using hhi)
  have hcostBound : logBits (1/G.wordMass (prefixList x (N*k)))/(N : ℝ) ≤
      s*(k : ℝ)+(s/(N : ℝ))*(k : ℝ) := by
    calc
      _ ≤ s*(n : ℝ)/(N : ℝ) :=
        div_le_div_of_nonneg_right (hcost'.trans hcost) hNpos.le
      _ ≤ s*((N : ℝ)*(k : ℝ)+(k : ℝ))/(N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hs) hNpos.le
      _ = ((s*(k : ℝ))*(N : ℝ)+s*(k : ℝ))/(N : ℝ) := by ring
      _ = s*(k : ℝ)+s*(k : ℝ)/(N : ℝ) := by
        rw [add_div,mul_div_cancel_right₀ _ hNpos.ne']
      _ = _ := by ring
  have hcharge : counterOverhead G c k ≤ ε*(k : ℝ) :=
    ((div_lt_iff₀ hkpos).1 hO).le
  calc
    _ ≤ logBits (1/G.wordMass (prefixList x (N*k)))/(N : ℝ) +
        logBits G.states + m*logBits (G.bound*(c+1)*(k+1)+2) :=
      counterWindow_entropy G c hc x k N hN hpos'
    _ = logBits (1/G.wordMass (prefixList x (N*k)))/(N : ℝ) +
        counterOverhead G c k := by dsimp only [counterOverhead]; ring
    _ ≤ (s*(k : ℝ)+(s/(N : ℝ))*(k : ℝ))+ε*(k : ℝ) :=
      add_le_add hcostBound hcharge
    _ ≤ (s*(k : ℝ)+ε*(k : ℝ))+ε*(k : ℝ) :=
      add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hsmall hkpos.le)) le_rfl
    _ = _ := by ring

/-- A nonnegative successful counter exponent bounds the corresponding
finite-state dimension. Only the coefficient-one entropy bound and
the vanishing per-letter conditioning overhead enter this step. -/
theorem counterSuccess_fsDim_le {m : ℕ} (G : CounterGambler m)
    (c : ℕ) (hc : G.toCounterMachine.control.Bounded c)
    (x : Tape) (s : ℝ) (strong : Bool) (hs : 0 ≤ s)
    (hwin : succeeds strong G.wordMass s x) : fsDim strong x ≤ s := by
  apply le_of_forall_gt
  intro t ht
  let ε : ℝ := (t-s)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr ht) (by norm_num)
  have hgap : s+2*ε < t := by
    have h := lt_add_of_pos_right (s+2*ε) hε
    have he : s+2*ε+ε = t := by dsimp only [ε]; ring
    rwa [he] at h
  obtain ⟨k,hk,hO⟩ := counterOverhead_small G c ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (s/ε)
  have hMbound : s ≤ (M : ℝ)*ε := ((div_lt_iff₀ hε).1 hM).le
  have hsmall (N : ℕ) (hN : 1 ≤ N) (hMN : M ≤ N) : s/(N : ℝ) ≤ ε := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (show 0 < N by omega))).2
    calc
      s ≤ (M : ℝ)*ε := hMbound
      _ ≤ (N : ℝ)*ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) hε.le
      _ = _ := mul_comm _ _
  let H : ℕ → ℝ := fun p => (empiricalBlockLaw x k p).entropyBits
  have hHnonneg : ∀ p, 0 ≤ H p := fun p =>
    (empiricalBlockLaw x k p).entropyBits_nonneg
  have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) H :=
    Filter.isBoundedUnder_of ⟨0,hHnonneg⟩
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  cases strong with
  | false =>
      have hcofinal : Multihead.LimsupInfinite (gale G.wordMass s) x :=
        (Multihead.success_iff_limsupInfinite _ _).mp hwin
      have hf : ∃ᶠ p in atTop, H p ≤ (s+2*ε)*(k : ℝ) := by
        rw [frequently_atTop]
        intro p
        let J := max (M+1) (p+1)
        obtain ⟨n,hn,hg⟩ := hcofinal 1 (J*k)
        let N := n/k
        have hJN : J ≤ N := (Nat.le_div_iff_mul_le hkpos).2 hn
        have hMN : M ≤ N := by
          have h := (le_max_left (M+1) (p+1)).trans hJN
          omega
        have hpn : p ≤ N-1 := by
          have h := (le_max_right (M+1) (p+1)).trans hJN
          omega
        have hN : 1 ≤ N := by
          have h := (le_max_left (M+1) (p+1)).trans hJN
          omega
        have hlo : N*k ≤ n := Nat.div_mul_le_self _ _
        have hhi : n ≤ (N+1)*k := by
          have hmod := Nat.mod_lt n hkpos
          have hdecomp := Nat.mod_add_div n k
          rw [Nat.mul_comm k (n/k)] at hdecomp
          change n ≤ (n/k+1)*k
          rw [Nat.succ_mul]
          omega
        exact ⟨N-1,hpn,counterEntropy_alignedCut G c hc x s ε hs k N n hk hN
          (hsmall N hN hMN) hO hlo hhi hg⟩
      have hlim : liminf H atTop ≤ (s+2*ε)*(k : ℝ) :=
        liminf_le_of_frequently_le hf hlower
      have hdim : fsDim false x ≤ s+2*ε := by
        apply (alignedEntropyDimension x k hk).1.trans
        change liminf H atTop/(k : ℝ) ≤ s+2*ε
        exact (div_le_iff₀ hkR).2 hlim
      exact hdim.trans_lt hgap
  | true =>
      change Tendsto (fun n : ℕ => gale G.wordMass s (prefixList x n)) atTop atTop at hwin
      obtain ⟨L,hL⟩ := eventually_atTop.mp
        (hwin.eventually (eventually_ge_atTop (1 : ℝ)))
      have hf : ∀ᶠ p in atTop, H p ≤ (s+2*ε)*(k : ℝ) := by
        filter_upwards [eventually_ge_atTop (max L M)] with p hp
        let N := p+1
        have hN : 1 ≤ N := by dsimp only [N]; omega
        have hMN : M ≤ N := by
          have h := (le_max_right L M).trans hp
          dsimp only [N]
          omega
        have hLN : L ≤ N := by
          have h := (le_max_left L M).trans hp
          dsimp only [N]
          omega
        have hmul : N ≤ N*k := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hk
        have hg := hL (N*k) (hLN.trans hmul)
        have hhi : N*k ≤ (N+1)*k := Nat.mul_le_mul_right k (Nat.le_succ N)
        have h := counterEntropy_alignedCut G c hc x s ε hs k N (N*k) hk hN
          (hsmall N hN hMN) hO le_rfl hhi hg
        simpa only [N,Nat.add_sub_cancel] using h
      have hlim : limsup H atTop ≤ (s+2*ε)*(k : ℝ) :=
        limsup_le_of_le hlower.isCobounded_flip hf
      have hdim : fsDim true x ≤ s+2*ε := by
        apply (alignedEntropyDimension x k hk).2.trans
        change limsup H atTop/(k : ℝ) ≤ s+2*ε
        exact (div_le_iff₀ hkR).2 hlim
      exact hdim.trans_lt hgap

/-- The bounded counter class has exactly finite-state dimension for
both notions of success, including the zero-counter case. -/
theorem counterClass_dimension (m : ℕ) (x : Tape) (strong : Bool) :
    dimension strong (counterMasses m true) x = fsDim strong x := by
  apply le_antisymm (counterDimension_le_fsDim m x strong)
  have hlow : ENNReal.ofReal (fsDim strong x) ≤
      extendedDim strong (counterMasses m true) x := by
    unfold extendedDim
    apply le_sInf
    intro v hv
    obtain ⟨s,μ,hμ,hs,hwin,rfl⟩ := hv
    obtain ⟨G,rfl,hG⟩ := hμ
    obtain ⟨c,hc⟩ := hG rfl
    exact ENNReal.ofReal_le_ofReal (counterSuccess_fsDim_le G c hc x s strong hs hwin)
  have hn : 0 ≤ fsDim strong x := by
    cases strong with
    | false => exact finiteStateDimension_nonneg fairLaw x
    | true => exact finiteStateStrongDimension_nonneg fairLaw x
  have h := ENNReal.toReal_mono (counterExtendedDim_ne_top m x strong) hlow
  simpa only [dimension,ENNReal.toReal_ofReal hn] using h

/-- One is admissible by the dimension identity, and a binary normal
tape excludes every larger comparison constant. -/
theorem counterBestConstant_eq_one (m : ℕ) : bestConstant (counterMasses m true) = 1 := by
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : Tape, a*fsDim false x ≤
    dimension false (counterMasses m true) x}
  have hmem : (1 : ℝ) ∈ S := by
    refine ⟨zero_le_one,?_⟩
    intro x
    rw [one_mul,counterClass_dimension]
  obtain ⟨x,_,hx⟩ := exists_normal_fsDimension_one
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    intro a ha
    have h := ha.2 x
    rw [counterClass_dimension,hx,mul_one] at h
    exact h
  exact le_antisymm (counterBestConstant_le_one m) (le_csSup hb hmem)

/-- Bounded silent stretches and bounded counter increments preserve
both finite-state dimensions, with exact coefficient one. -/
theorem counterDimension : counterDimensionStatement := by
  constructor
  · intro m G c hc k N w hk hN hw hmass
    exact counterFiniteWord_entropy m G c hc k N hk hN w hw hmass
  · intro m
    exact ⟨counterClass_dimension m,counterBestConstant_eq_one m⟩

end
end Agafonov.Algthermo.Storage

#check (Agafonov.Algthermo.Storage.counterDimension :
  Agafonov.Algthermo.Storage.counterDimensionStatement)
#print axioms Agafonov.Algthermo.Storage.counterSuccess_fsDim_le
#print axioms Agafonov.Algthermo.Storage.counterClass_dimension
#print axioms Agafonov.Algthermo.Storage.counterBestConstant_eq_one
#print axioms Agafonov.Algthermo.Storage.counterDimension
