import Agafonov.Algthermo.StorageMassBounds
import Agafonov.Algthermo.AlignedEntropyDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Ring

/-!
# Pushdown success exponents and aligned entropy rates

The finite-word cost comparison is separated from the limiting
argument. Ordinary success supplies cofinal aligned cuts, whereas
strong success supplies all sufficiently late aligned cuts. A
stable single-cell fair gambler makes each named class finite.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Classical ENNReal

noncomputable section

/-- Unit gale capital entails positive word mass and the matching
upper bound on its base-two surprisal. -/
theorem pushdownCost_of_gale (G : PushdownGambler) (x : Tape)
    (s : ℝ) (n : ℕ) (h : 1 ≤ gale G.wordMass s (prefixList x n)) :
    0 < G.wordMass (prefixList x n) ∧
      logBits (1 / G.wordMass (prefixList x n)) ≤ s * (n : ℝ) := by
  let z := G.wordMass (prefixList x n)
  let p := (2 : ℝ) ^ (s * (n : ℝ))
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hprod : 1 ≤ p*z := by
    unfold gale at h
    rw [prefix_length] at h
    exact h
  have hz : 0 < z := pos_of_mul_pos_right (zero_lt_one.trans_le hprod) hp.le
  have hdiv : 1/z ≤ p := (div_le_iff₀ hz).2 hprod
  refine ⟨hz, ?_⟩
  change logBits (1/z) ≤ s*(n : ℝ)
  unfold logBits
  calc
    _ ≤ Real.log p / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (one_div_pos.mpr hz) hdiv) (Real.log_pos (by norm_num)).le
    _ = _ := by
      dsimp only [p]
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Shortening a positive-mass word to an earlier tape cutoff
cannot increase its surprisal. -/
theorem pushdownCost_tape_mono (G : PushdownGambler) (x : Tape)
    (a n : ℕ) (han : a ≤ n) (h : 0 < G.wordMass (prefixList x n)) :
    0 < G.wordMass (prefixList x a) ∧
      logBits (1/G.wordMass (prefixList x a)) ≤
        logBits (1/G.wordMass (prefixList x n)) := by
  have hm := pushdownMass_tape_mono G x a n han
  have hp := h.trans_le hm
  refine ⟨hp, ?_⟩
  unfold logBits
  rw [Real.log_div one_ne_zero hp.ne', Real.log_div one_ne_zero h.ne']
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.log_le_log h hm) _) (Real.log_pos (by norm_num)).le

/-- Cofinal success provides arbitrarily many complete blocks with
cost bounded by the successful exponent times at most one extra block. -/
theorem pushdownAlignedCost_cofinal (G : PushdownGambler) (x : Tape)
    (s : ℝ) (strong : Bool) (hwin : succeeds strong G.wordMass s x)
    (k : ℕ) (hk : 0 < k) (P : ℕ) :
    ∃ N ≥ P, 1 ≤ N ∧ 0 < G.wordMass (prefixList x (N*k)) ∧
      logBits (1/G.wordMass (prefixList x (N*k))) ≤ s*((N : ℝ)+1)*(k : ℝ) := by
  have hs := pushdown_success_nonneg G x s strong hwin
  let J := max P 1
  obtain ⟨n, hn, hg⟩ := storage_success_cofinal strong G.wordMass s x hwin 1 (J*k)
  let N := n/k
  have hJN : J ≤ N := (Nat.le_div_iff_mul_le hk).2 hn
  have hN : 1 ≤ N := (le_max_right P 1).trans hJN
  have hlo : N*k ≤ n := Nat.div_mul_le_self _ _
  have hhi : n ≤ (N+1)*k := by
    have hmod := Nat.mod_lt n hk
    have hdecomp := Nat.mod_add_div n k
    rw [Nat.mul_comm k (n/k)] at hdecomp
    change n ≤ (n/k+1)*k
    rw [Nat.succ_mul]
    omega
  obtain ⟨hp, hc⟩ := pushdownCost_of_gale G x s n hg
  obtain ⟨hp', hc'⟩ := pushdownCost_tape_mono G x (N*k) n hlo hp
  have hnr : (n : ℝ) ≤ ((N : ℝ)+1)*(k : ℝ) := by exact_mod_cast hhi
  refine ⟨N, (le_max_left P 1).trans hJN, hN, hp', ?_⟩
  calc
    _ ≤ s*(n : ℝ) := hc'.trans hc
    _ ≤ s*(((N : ℝ)+1)*(k : ℝ)) := mul_le_mul_of_nonneg_left hnr hs
    _ = _ := (mul_assoc _ _ _).symm

/-- Strong success gives a cost bound at every sufficiently large
complete-block cutoff, with no rounding loss. -/
theorem pushdownAlignedCost_eventually (G : PushdownGambler) (x : Tape)
    (s : ℝ) (hwin : succeeds true G.wordMass s x)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 0 < G.wordMass (prefixList x (N*k)) ∧
      logBits (1/G.wordMass (prefixList x (N*k))) ≤ s*(N : ℝ)*(k : ℝ) := by
  change Multihead.StrongSuccess (gale G.wordMass s) x at hwin
  obtain ⟨L, hL⟩ := Filter.tendsto_atTop_atTop.mp hwin 1
  filter_upwards [eventually_ge_atTop (max L 1)] with N hN
  have hn : 1 ≤ N := (le_max_right L 1).trans hN
  have hmul : N ≤ N*k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hk
  obtain ⟨hp, hc⟩ := pushdownCost_of_gale G x s (N*k)
    (hL _ (((le_max_left L 1).trans hN).trans hmul))
  refine ⟨hn, hp, ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using hc

/-- The entropy of exactly N complete blocks in a finite tape window
equals the empirical law at index N-1. -/
theorem alignedEntropy_tape_eq (x : Tape) (k N : ℕ) (hN : 1 ≤ N) :
    alignedEntropy (prefixList x (N*k)) k N =
      (empiricalBlockLaw x k (N-1)).entropyBits := by
  let y : Tape := fun i => ((prefixList x (N*k))[i]?).getD 0
  have hword : prefixList y (N*k) = prefixList x (N*k) := by
    apply List.ext_getElem
    · simp
    · intro i _hi _hj
      simp [y, prefixList]
  have hcount (v : Word) (hv : v.length = k) :
      stepBlockCount y v k 0 N = stepBlockCount x v k 0 N := by
    unfold stepBlockCount
    apply Finset.sum_congr rfl
    intro j hj
    have hbound : j*k+v.length ≤ N*k := by
      have H := Nat.mul_le_mul_right k (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [hv]
      simp only [Nat.succ_mul] at H
      omega
    simp only [Nat.zero_add]
    rw [← finiteBlockIndicator_prefix y v (N*k) (j*k) hbound,
      ← finiteBlockIndicator_prefix x v (N*k) (j*k) hbound, hword]
  have hprob (i : Fin (Fintype.card (Fin k → Bit))) :
      (empiricalBlockLaw y k (N-1)).prob i =
        (empiricalBlockLaw x k (N-1)).prob i := by
    have hc := hcount (List.ofFn (blockWordEquiv 2 k i)) (by simp)
    dsimp only [empiricalBlockLaw]
    rw [Nat.sub_add_cancel hN, hc]
  change (empiricalBlockLaw y k (N-1)).entropyBits =
    (empiricalBlockLaw x k (N-1)).entropyBits
  unfold LetterDistribution.entropyBits
  congr 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [hprob i]

private theorem log_over_width_small (c ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ c*logBits k/(k : ℝ) < ε := by
  have hreal : Tendsto (fun t : ℝ => Real.log t ^ 1 / (1*t+0))
      atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl : Tendsto (fun k : ℕ => Real.log (k : ℝ)/(k : ℝ)) atTop (𝓝 0) := by
    have h := hreal.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    change Tendsto (fun k : ℕ => Real.log (k : ℝ) ^ 1 / (1*(k : ℝ)+0))
      atTop (𝓝 0) at h
    simpa only [pow_one, one_mul, add_zero] using h
  have H := hl.const_mul (c/Real.log 2)
  have ht : Tendsto (fun k : ℕ => c*logBits k/(k : ℝ)) atTop (𝓝 0) := by
    have h := H.congr (fun k : ℕ => show c/Real.log 2*(Real.log (k : ℝ)/(k : ℝ)) =
      c*logBits k/(k : ℝ) by unfold logBits; ring)
    simpa only [mul_zero] using h
  obtain ⟨k, hk, hsmall⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and (ht.eventually (eventually_lt_nhds hε))).exists
  exact ⟨k, hk, hsmall⟩

/-- An entropy comparison on the positive aligned words of one tape
transfers to the appropriate dimension bound. The coefficient and
the overhead constant need not be universal across machines. -/
theorem pushdownSuccess_fsDim_le_of_alignedCost
    (G : PushdownGambler) (x : Tape) (s a c : ℝ) (strong : Bool)
    (ha : 0 ≤ a) (hwin : succeeds strong G.wordMass s x)
    (hE : ∀ k N : ℕ, 2 ≤ k → 1 ≤ N →
      0 < G.wordMass (prefixList x (N*k)) →
      alignedEntropy (prefixList x (N*k)) k N ≤
        a/(N : ℝ)*logBits (1/G.wordMass (prefixList x (N*k))) + c*logBits k) :
    fsDim strong x ≤ a*s := by
  have hs := pushdown_success_nonneg G x s strong hwin
  apply le_of_forall_gt
  intro t ht
  let ε : ℝ := (t-a*s)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr ht) (by norm_num)
  have hgap : a*s+2*ε < t := by
    have H := lt_add_of_pos_right (a*s+2*ε) hε
    have he : a*s+2*ε+ε = t := by dsimp only [ε]; ring
    rwa [he] at H
  obtain ⟨k, hk, hsmall⟩ := log_over_width_small c ε hε
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hcharge : c*logBits k ≤ ε*(k : ℝ) := ((div_lt_iff₀ hkR).mp hsmall).le
  obtain ⟨M, hM⟩ := exists_nat_gt (a*s/ε)
  have hMbound : a*s ≤ (M : ℝ)*ε := ((div_lt_iff₀ hε).mp hM).le
  let H : ℕ → ℝ := fun p => (empiricalBlockLaw x k p).entropyBits
  have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) H :=
    Filter.isBoundedUnder_of ⟨0, fun p => (empiricalBlockLaw x k p).entropyBits_nonneg⟩
  have hcut (N : ℕ) (hN : 1 ≤ N) (hMN : M ≤ N)
      (hp : 0 < G.wordMass (prefixList x (N*k)))
      (hc : logBits (1/G.wordMass (prefixList x (N*k))) ≤ s*((N : ℝ)+1)*(k : ℝ)) :
      H (N-1) ≤ (a*s+2*ε)*(k : ℝ) := by
    have hnR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNsmall : a*s/(N : ℝ) ≤ ε := by
      apply (div_le_iff₀ hnR).mpr
      calc
        _ ≤ (M : ℝ)*ε := hMbound
        _ ≤ (N : ℝ)*ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMN) hε.le
        _ = _ := mul_comm _ _
    change (empiricalBlockLaw x k (N-1)).entropyBits ≤ _
    rw [← alignedEntropy_tape_eq x k N hN]
    calc
      _ ≤ a/(N : ℝ)*logBits (1/G.wordMass (prefixList x (N*k))) + c*logBits k :=
        hE k N hk hN hp
      _ ≤ a/(N : ℝ)*(s*((N : ℝ)+1)*(k : ℝ)) + ε*(k : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hc (div_nonneg ha hnR.le)) hcharge
      _ = (a*s+a*s/(N : ℝ))*(k : ℝ) + ε*(k : ℝ) := by
        have he : a/(N : ℝ)*(s*((N : ℝ)+1)*(k : ℝ)) =
            ((a*s)*(k : ℝ))*((N : ℝ)+1)/(N : ℝ) := by ring
        rw [he, mul_add, mul_one, add_div, mul_div_cancel_right₀ _ hnR.ne']
        ring
      _ ≤ (a*s+ε)*(k : ℝ) + ε*(k : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add (le_refl (a*s)) hNsmall) hkR.le)
          le_rfl
      _ = _ := by ring
  cases strong with
  | false =>
      have hf : ∃ᶠ p in atTop, H p ≤ (a*s+2*ε)*(k : ℝ) := by
        rw [frequently_atTop]
        intro p
        obtain ⟨N, hN, hn, hp, hc⟩ :=
          pushdownAlignedCost_cofinal G x s false hwin k hkpos (max M (p+1))
        have hMN := (le_max_left M (p+1)).trans hN
        have hpN := (le_max_right M (p+1)).trans hN
        exact ⟨N-1, by omega, hcut N hn hMN hp hc⟩
      have hlim : liminf H atTop ≤ (a*s+2*ε)*(k : ℝ) :=
        liminf_le_of_frequently_le hf hlower
      have hdim : fsDim false x ≤ a*s+2*ε := by
        apply (alignedEntropyDimension x k (by omega)).1.trans
        change liminf H atTop/(k : ℝ) ≤ a*s+2*ε
        exact (div_le_iff₀ hkR).2 hlim
      exact hdim.trans_lt hgap
  | true =>
      obtain ⟨L, hL⟩ := eventually_atTop.mp
        (pushdownAlignedCost_eventually G x s hwin k (by omega))
      have hf : ∀ᶠ p in atTop, H p ≤ (a*s+2*ε)*(k : ℝ) := by
        filter_upwards [eventually_ge_atTop (max L M)] with p hp
        let N := p+1
        have hLN : L ≤ N := ((le_max_left L M).trans hp).trans (Nat.le_succ p)
        have hMN : M ≤ N := ((le_max_right L M).trans hp).trans (Nat.le_succ p)
        obtain ⟨hn, hpos, hc⟩ := hL N hLN
        have hc' : logBits (1/G.wordMass (prefixList x (N*k))) ≤
            s*((N : ℝ)+1)*(k : ℝ) :=
          hc.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs) hkR.le)
        have hh := hcut N hn hMN hpos hc'
        simpa only [N, Nat.add_sub_cancel] using hh
      have hlim : limsup H atTop ≤ (a*s+2*ε)*(k : ℝ) :=
        limsup_le_of_le hlower.isCobounded_flip hf
      have hdim : fsDim true x ≤ a*s+2*ε := by
        apply (alignedEntropyDimension x k (by omega)).2.trans
        change limsup H atTop/(k : ℝ) ≤ a*s+2*ε
        exact (div_le_iff₀ hkR).2 hlim
      exact hdim.trans_lt hgap

/-- A fair rational wager on the binary alphabet. -/
def storageFairWager : Wager where
  weight := fun _ => 1/2
  nonneg _ := by norm_num
  total := by norm_num [Fin.sum_univ_two]

/-- A one-state, one-cell gambler that reads in real time and leaves
its stack unchanged. -/
def fairPushdownGambler (τ : Timing) : PushdownGambler where
  states := 1
  symbols := 1
  start := ⟨0,0,[]⟩
  table q a e := e.map (fun _ => (q,[a]))
  exclusive := by
    intro q a h
    cases h
  timing := τ
  start_late := by
    intro _
    rfl
  bet _ _ := storageFairWager

/-- In the absence of silent steps, every defined trace has read
rank exactly equal to the physical clock. -/
theorem Control.trace_rank_eq_time_of_noSilent {C : Type}
    (M : Control C) (hs : ∀ c, M.silent c = false) (w : Word) :
    ∀ t c r, M.trace w t = some (c,r) → r = t := by
  intro t
  induction t with
  | zero =>
      intro c r h
      change some (M.initial,0) = some (c,r) at h
      exact (congrArg Prod.snd (Option.some.inj h)).symm
  | succ t ih =>
      intro c r h
      obtain ⟨d,u,hu⟩ := Control.trace_exists_before M w (Nat.le_succ t) h
      have H := ih d u hu
      rcases Control.trace_adjacent_cases M w t d c u r hu h with hsil | hread
      · have hfalse := hsil.1
        rw [hs d] at hfalse
        cases hfalse
      · obtain ⟨_,_,_,_,hr⟩ := hread
        omega

/-- The fair machine exists through each available read and retains
the one-cell initial configuration. -/
theorem fairPushdown_trace (τ : Timing) (w : Word) :
    ∀ n ≤ w.length,
      (fairPushdownGambler τ).toPushdown.control.trace w n =
        some ((fairPushdownGambler τ).start,n) := by
  let G := fairPushdownGambler τ
  intro n
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hn
      have hlt : n < w.length := by omega
      have hw : w[n]? = some w[n] := List.getElem?_eq_getElem hlt
      change G.toPushdown.control.trace w (n+1) = some (G.start,n+1)
      rw [Control.trace, ih hlt.le]
      change (w[n]?).bind (fun _ : Bit => some (G.start,n+1)) =
        some (G.start,n+1)
      exact congrArg (fun o : Option Bit =>
        o.bind (fun _ => some (G.start,n+1))) hw

/-- Early and late snapshots of the fair machine have the same
constant configuration at every available rank. -/
theorem fairPushdown_snapshot (τ : Timing) (w : Word) (r : ℕ) (hr : r ≤ w.length) :
    (fairPushdownGambler τ).toPushdown.control.snapshot τ w r =
      some (fairPushdownGambler τ).start := by
  let G := fairPushdownGambler τ
  have hs (c : G.toPushdown.Config) : G.toPushdown.control.silent c = false := rfl
  apply Control.snapshot_eq_first_candidate G.toPushdown.control τ w r r G.start
    (fairPushdown_trace τ w r hr) (fun _ => hs G.start)
  intro j hj
  obtain ⟨c,hc,_⟩ := hj
  exact (Control.trace_rank_eq_time_of_noSilent G.toPushdown.control hs w j c r hc).le

/-- The fair machine is in every requested bounded or unrestricted
class with its designated timing. -/
theorem fairPushdown_inClass (τ : Timing) (bounded : Bool) :
    (fairPushdownGambler τ).InClass τ bounded := by
  let G := fairPushdownGambler τ
  have hs (c : G.toPushdown.Config) : G.toPushdown.control.silent c = false := rfl
  have hi : G.toPushdown.Initialized :=
    ⟨hs G.start, ⟨G.start.state,G.start.top,0,rfl⟩⟩
  change G.timing = τ ∧
    (if bounded && decide (τ = .early) then G.start.tail = [] else G.toPushdown.Initialized) ∧
    (bounded = true → ∃ d, G.toPushdown.control.Bounded d)
  refine ⟨rfl,?_,?_⟩
  · split
    · rfl
    · exact hi
  · intro _
    refine ⟨0,?_⟩
    intro w t n c d r hc hd
    have H := Control.trace_rank_eq_time_of_noSilent G.toPushdown.control hs w t c r hc
    have H' := Control.trace_rank_eq_time_of_noSilent G.toPushdown.control hs w (t+n) d r hd
    omega

/-- The fair machine assigns exactly the binary uniform mass to
every finite word. -/
theorem fairPushdown_mass (τ : Timing) (w : Word) :
    (fairPushdownGambler τ).wordMass w = (2 : ℝ)^(-(w.length : ℝ)) := by
  let G := fairPushdownGambler τ
  have hd : G.toPushdown.control.Defined G.timing w := by
    intro r hr
    exact congrArg Option.isSome (fairPushdown_snapshot τ w r hr)
  change G.wordMass w = _
  unfold PushdownGambler.wordMass mass
  rw [if_pos hd]
  calc
    _ = ∏ _r : Fin w.length, (2 : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro r _
      have hr : G.toPushdown.control.snapshot G.timing w r.val = some G.start :=
        fairPushdown_snapshot τ w r.val r.isLt.le
      rw [hr]
      change (((1/2 : ℚ) : ℝ)) = (2 : ℝ)⁻¹
      norm_num
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

/-- Every exponent strictly greater than one strongly succeeds for
the fair one-cell machine, and therefore succeeds ordinarily as well. -/
theorem fairPushdown_success (τ : Timing) (x : Tape) (s : ℝ) (hs : 1 < s)
    (strong : Bool) : succeeds strong (fairPushdownGambler τ).wordMass s x := by
  have he (n : ℕ) : gale (fairPushdownGambler τ).wordMass s (prefixList x n) =
      (2 : ℝ)^((s-1)*(n : ℝ)) := by
    rw [gale, fairPushdown_mass, prefix_length, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show s*(n : ℝ) + -(n : ℝ) = (s-1)*(n : ℝ) by ring]
  have hlin : Tendsto (fun n : ℕ => (s-1)*(n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (sub_pos.mpr hs)
  have hscaled := hlin.atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hstrong : Multihead.StrongSuccess (gale (fairPushdownGambler τ).wordMass s) x := by
    unfold Multihead.StrongSuccess
    apply (Real.tendsto_exp_atTop.comp hscaled).congr
    intro n
    change Real.exp ((s-1)*(n : ℝ)*Real.log 2) =
      gale (fairPushdownGambler τ).wordMass s (prefixList x n)
    rw [he, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_comm (Real.log 2)]
  cases strong with
  | false => exact Multihead.strongSuccess_implies_success _ _ hstrong
  | true => exact hstrong

/-- The named pushdown classes have finite extended dimensions,
so conversion to real dimension does not discard infinity. -/
theorem pushdownExtendedDim_ne_top (τ : Timing) (bounded strong : Bool) (x : Tape) :
    extendedDim strong (pdMasses τ bounded) x ≠ ⊤ := by
  let G := fairPushdownGambler τ
  have hmem : G.wordMass ∈ pdMasses τ bounded :=
    ⟨G, fairPushdown_inClass τ bounded, rfl⟩
  have hwin : succeeds strong G.wordMass 2 x :=
    fairPushdown_success τ x 2 (by norm_num) strong
  have hle : extendedDim strong (pdMasses τ bounded) x ≤ ENNReal.ofReal 2 := by
    unfold extendedDim
    exact sInf_le ⟨2,G.wordMass,hmem,by norm_num,hwin,rfl⟩
  exact ne_of_lt (hle.trans_lt (by simp))

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.pushdownCost_of_gale
#print axioms Agafonov.Algthermo.Storage.pushdownCost_tape_mono
#print axioms Agafonov.Algthermo.Storage.pushdownAlignedCost_cofinal
#print axioms Agafonov.Algthermo.Storage.pushdownAlignedCost_eventually
#print axioms Agafonov.Algthermo.Storage.alignedEntropy_tape_eq
#print axioms Agafonov.Algthermo.Storage.pushdownSuccess_fsDim_le_of_alignedCost
#print axioms Agafonov.Algthermo.Storage.Control.trace_rank_eq_time_of_noSilent
#print axioms Agafonov.Algthermo.Storage.fairPushdown_trace
#print axioms Agafonov.Algthermo.Storage.fairPushdown_snapshot
#print axioms Agafonov.Algthermo.Storage.fairPushdown_inClass
#print axioms Agafonov.Algthermo.Storage.fairPushdown_mass
#print axioms Agafonov.Algthermo.Storage.fairPushdown_success
#print axioms Agafonov.Algthermo.Storage.pushdownExtendedDim_ne_top
