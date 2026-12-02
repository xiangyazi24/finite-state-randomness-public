import Agafonov.Algthermo.ClockedWindowLift
import Agafonov.Algthermo.AffineCycleBoundedness
import Agafonov.BlockGamblerRealization
import Agafonov.RationalWeightedGambler
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators ENNReal

noncomputable section

/-- Nonnormality has a strictly positive rational one-head exponential
winner. The state alphabet is reindexed without changing its factors. -/
theorem exists_positiveOneHead_exponentialGain {b : ℕ}
    (hb : 2 ≤ b) (y : ℕ → Fin b) (hy : ¬ IsNormal y) :
    ∃ r : ℕ, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0,
      (∀ s a, 0 < H.bet s a) ∧
      ExponentialGain (fun n => H.finiteNormalizedCapital (prefixList y n)) := by
  classical
  have hbpos : 0 < b := by omega
  let A : LetterDistribution b := LetterDistribution.uniform b hbpos
  have hfull : A.FullSupport := by
    intro a
    change 0 < (b : ℝ)⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr hbpos)
  have hnot : ¬ IsWeightedNormal A y := by
    intro h
    exact hy ((isWeightedNormal_uniform_iff hbpos y).mp h)
  have hD := upperDivergence_pos_of_not_normal A hfull y hnot
  have hfin : upperDivergence y A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (upperDivergence_le_maxLetterInformation hb A hfull y)
  have hDpos : 0 < (upperDivergence y A).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hD, lt_top_iff_ne_top.mpr hfin⟩
  let δ : ℝ := (upperDivergence y A).toReal / 2
  have hδ : 0 < δ := div_pos hDpos (by norm_num)
  have hδD : ENNReal.ofReal δ < upperDivergence y A := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal hδ.le hfin).2
    exact div_lt_self hDpos (by norm_num)
  obtain ⟨Q, hQ, W, hWpos, hWrat, hgain⟩ :=
    exists_finiteState_exponential_gain_of_lt_upperDivergence A hfull y δ hδ hδD
  letI : Fintype Q := hQ
  obtain ⟨β, hβ, hβsum, hβfactor⟩ := hWrat.exists_betting_distribution hfull
  let e := Fintype.equivFin Q
  let H : AdaptiveMultiheadGambler (Fin b) (Fin (Fintype.card Q)) 0 :=
    { alphabet_card := by simpa only [Fintype.card_fin] using hb
      start := e W.start
      step := fun s _ a => (e (W.step (e.symm s) a), Fin.elim0)
      bet := fun s a => β (e.symm s) a
      bet_nonneg := fun s a => hβ (e.symm s) a
      bet_sum := fun s => hβsum (e.symm s) }
  have hpos (s : Fin (Fintype.card Q)) (a : Fin b) : 0 < H.bet s a := by
    have hf : 0 < W.factor (e.symm s) a := hWpos _ _
    rw [hβfactor] at hf
    have hp := (lt_div_iff₀ (hfull a)).mp hf
    have hp' : (0 : ℝ) < (β (e.symm s) a : ℝ) := by
      simpa only [zero_mul] using hp
    change 0 < β (e.symm s) a
    exact_mod_cast hp'
  have hf (p : Q) (a : Fin b) : H.factor (e p) a = W.factor p a := by
    change (Fintype.card (Fin b) : ℝ) * (β (e.symm (e p)) a : ℝ) = W.factor p a
    rw [Fintype.card_fin, Equiv.symm_apply_apply, hβfactor]
    change (b : ℝ) * (β p a : ℝ) = (β p a : ℝ) / (b : ℝ)⁻¹
    rw [div_eq_mul_inv, inv_inv, mul_comm]
  have hstate (w : List (Fin b)) :
      H.finiteBetState w = e (W.run W.start w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
        unfold AdaptiveMultiheadGambler.finiteBetState
        rw [AdaptiveMultiheadGambler.wordTrace_snoc]
        change e (W.step (e.symm (H.finiteBetState w)) a) =
          e (W.run W.start (w ++ [a]))
        rw [ih, Equiv.symm_apply_apply]
        exact congrArg e (W.machine.run_append W.start w [a]).symm
  have hcapital (w : List (Fin b)) :
      H.finiteNormalizedCapital w = W.capital W.start w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
        rw [H.finiteNormalizedCapital_snoc, ih, hstate w, hf, W.capital_append]
        change W.capital W.start w * W.factor (W.run W.start w) a =
          W.capital W.start w * (W.factor (W.run W.start w) a * 1)
        rw [mul_one]
  refine ⟨Fintype.card Q, H, hpos, ?_⟩
  obtain ⟨c, hc, hcGain⟩ := hgain
  refine ⟨c, hc, ?_⟩
  intro N
  obtain ⟨n, hn, hv⟩ := hcGain N
  refine ⟨n, hn, ?_⟩
  change c ^ n ≤ H.finiteNormalizedCapital (prefixList y n)
  rw [hcapital]
  exact hv

/-- The finite observation history of the ordinal presentation of an
oblivious driver is exactly its original physical observation history. -/
theorem history_reindexedOblivious {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (n : ℕ) :
    history (reindexAdaptive (ofOblivious G) finProdFinEquiv) x n =
      prefixList (fun j => ((fun i => x (G.position j i)), x j)) n := by
  let D : AdaptiveMultiheadGambler (Fin b) (Fin (t * q)) k :=
    reindexAdaptive (ofOblivious G) finProdFinEquiv
  have hpos (j : ℕ) : (D.run x j).2 = G.position j := by
    calc
      _ = (D.wordTrace (prefixList x j)).pos := (D.wordTrace_prefix x j).2.symm
      _ = G.position j := by
        change ((reindexAdaptive (ofOblivious G) finProdFinEquiv).wordTrace
          (prefixList x j)).pos = G.position j
        rw [reindexAdaptive_trace, ofOblivious_trace, prefix_length]
  change history D x n = _
  unfold history
  have E : (fun j => ((fun i => x (D.position x j i)), x j)) =
      (fun j => ((fun i => x (G.position j i)), x j)) := by
    funext j
    simp only [AdaptiveMultiheadGambler.position, hpos j]
  rw [E]

/-- The residual-state lift on an autonomous clock has precisely the
output gambler's capital at the number of letters retained so far. -/
theorem clockedSelectionBets_capital {b t q k r : ℕ}
    (hb : 2 ≤ b) (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (L : Set (List (View b k))) (x : ℕ → Fin b)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin r) 0)
    (hpos : ∀ s a, 0 < H.bet s a) (n : ℕ) :
    ((selectionBets hb L H hpos).virtualCapital
        (selectionBets hb L H hpos).start (clockedWindow G x 0 n) : ℝ) =
      H.finiteNormalizedCapital
        (prefixList
          (output x (fun t =>
            prefixList (fun j => ((fun i => x (G.position j i)), x j)) t ∈ L))
          (retained (fun t =>
            prefixList (fun j => ((fun i => x (G.position j i)), x j)) t ∈ L) n)) := by
  let D : AdaptiveMultiheadGambler (Fin b) (Fin (t * q)) k :=
    reindexAdaptive (ofOblivious G) finProdFinEquiv
  have hhist (j : ℕ) : history D x j =
      prefixList (fun m => ((fun i => x (G.position m i)), x m)) j :=
    history_reindexedOblivious G x j
  have hwindow : history D x n = clockedWindow G x 0 n := by
    simpa only [clockedWindow, Nat.zero_add] using hhist n
  have hP : (fun j => history D x j ∈ L) =
      (fun t => prefixList (fun j => ((fun i => x (G.position j i)), x j)) t ∈ L) := by
    funext j
    rw [hhist j]
  have hcap := selectionBets_capital hb D L x H hpos n
  rw [hP, hwindow] at hcap
  exact hcap

/-- The initial cost of the finite bank is linear in the window length,
and is dominated by any prescribed exponential at a sufficiently
large positive window length. -/
theorem exists_window_length_of_exponential_bound (K a : ℝ)
    (ha : 1 < a) :
    ∃ m : ℕ, 0 < m ∧ 1 + (m : ℝ) * K ≤ a ^ m := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let C : ℝ := max K 0 + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (le_max_right K 0) zero_lt_one
  have hKC : K + 1 ≤ C := add_le_add (le_max_left K 0) le_rfl
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) / a ^ m) atTop (𝓝 0) := by
    simpa only [pow_one] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 ha)
  have hsmall : ∀ᶠ m : ℕ in atTop, (m : ℝ) / a ^ m < 1 / C :=
    hlim.eventually (gt_mem_nhds (div_pos zero_lt_one hC))
  obtain ⟨m, hm, hsm⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hmpos : 0 < m := Nat.zero_lt_one.trans_le hm
  have hmone : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hprod : (m : ℝ) < (1 / C) * a ^ m :=
    (div_lt_iff₀ (pow_pos ha0 m)).mp hsm
  have hmul : (m : ℝ) * C < a ^ m := by
    calc
      _ < ((1 / C) * a ^ m) * C := mul_lt_mul_of_pos_right hprod hC
      _ = ((1 / C) * C) * a ^ m := by ring
      _ = a ^ m := by rw [div_mul_cancel₀ _ hC.ne', one_mul]
  refine ⟨m, hmpos, ?_⟩
  calc
    1 + (m : ℝ) * K ≤ (m : ℝ) + (m : ℝ) * K :=
      add_le_add hmone le_rfl
    _ = (m : ℝ) * (K + 1) := by ring
    _ ≤ (m : ℝ) * C := mul_le_mul_of_nonneg_left hKC (Nat.cast_nonneg _)
    _ ≤ a ^ m := hmul.le

/-- On a jointly affine-normal tape, a virtual observation gambler
with finitely many active states cannot have cofinal exponential gain.
The finite-window approximants use exactly the original head motion. -/
theorem not_exponentialGain_clockedVirtualCapital {b h t q k : ℕ} {Q : Type}
    (hb : 2 ≤ b) (hk : k + 1 ≤ h) (x : ℕ → Fin b) (hx : JointNormal h x)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q)
    (hout : ∀ s ∉ B, ∀ a, R.multiplier s a = 1) :
    ¬ ExponentialGain (fun n => (R.virtualCapital R.start (clockedWindow G x 0 n) : ℝ)) := by
  intro hgain
  obtain ⟨c, hc, hcGain⟩ := hgain
  obtain ⟨a, ha, hac⟩ := exists_between hc
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨m, hm, hmBound⟩ :=
    exists_window_length_of_exponential_bound (B.card : ℝ) a ha
  obtain ⟨p, H, _, hdom⟩ := exists_clockedWindow_domination G R B hout m hm x
  let C : ℝ := 1 + (m : ℝ) * (B.card : ℝ)
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hpow (n : ℕ) : C ^ (n / m + 1) ≤ a ^ (n + m) := by
    have he : m * (n / m + 1) ≤ n + m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m (n / m)]
      exact Nat.add_le_add_right (Nat.div_mul_le_self n m) m
    calc
      C ^ (n / m + 1) ≤ (a ^ m) ^ (n / m + 1) :=
        pow_le_pow_left₀ hC0 hmBound _
      _ = a ^ (m * (n / m + 1)) := (pow_mul a m (n / m + 1)).symm
      _ ≤ a ^ (n + m) := pow_right_mono₀ ha.le he
  have hbad : ExponentialGain (fun n => H.normalizedCapital x n * a ^ m) := by
    refine ⟨c / a, (one_lt_div ha0).2 hac, ?_⟩
    intro N
    obtain ⟨n, hn, hv⟩ := hcGain N
    refine ⟨n, hn, ?_⟩
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos ha0 n)).2
    calc
      c ^ n ≤ H.normalizedCapital x n * C ^ (n / m + 1) :=
        hv.trans (hdom n)
      _ ≤ H.normalizedCapital x n * a ^ (n + m) :=
        mul_le_mul_of_nonneg_left (hpow n) (H.normalizedCapital_nonneg x n)
      _ = (H.normalizedCapital x n * a ^ m) * a ^ n := by
        rw [pow_add]
        ring
  have hbounded : BddAbove (Set.range (fun n => H.normalizedCapital x n * a ^ m)) := by
    obtain ⟨M, hM⟩ := jointNormal_bddAbove_capital hb hk x hx H
    refine ⟨M * a ^ m, ?_⟩
    rintro z ⟨n, rfl⟩
    exact mul_le_mul_of_nonneg_right (hM (Set.mem_range_self n)) (pow_nonneg ha0.le m)
  exact (exponentialGain_not_bddAbove hbad) hbounded

/-- Positive-density language selection by a finite autonomous
positional clock preserves ordinary normality under joint normality. -/
theorem clockedLanguageSelection : ClockedLanguageSelectionStatement := by
  intro b h hb hh t q G L hL x hx
  let P : ℕ → Prop :=
    fun n => prefixList (fun j => ((fun i => x (G.position j i)), x j)) n ∈ L
  change PositiveDensity P → IsNormal (output x P)
  intro hP
  by_cases hy : IsNormal (output x P)
  · exact hy
  · obtain ⟨r, H, hpos, hgain⟩ :=
      exists_positiveOneHead_exponentialGain hb (output x P) hy
    let R := selectionBets hb L H hpos
    obtain ⟨B, hB⟩ := selectionBets_finite_active hb L hL H hpos
    have hraw : ExponentialGain
        (fun n => H.finiteNormalizedCapital (prefixList (output x P) (retained P n))) :=
      exponentialGain_retained P hP
        (fun j => H.finiteNormalizedCapital (prefixList (output x P) j)) hgain
    have E : (fun n => (R.virtualCapital R.start (clockedWindow G x 0 n) : ℝ)) =
        (fun n => H.finiteNormalizedCapital
          (prefixList (output x P) (retained P n))) := by
      funext n
      exact clockedSelectionBets_capital hb G L x H hpos n
    have hvirtual : ExponentialGain
        (fun n => (R.virtualCapital R.start (clockedWindow G x 0 n) : ℝ)) := by
      rw [E]
      exact hraw
    exact (not_exponentialGain_clockedVirtualCapital hb (by omega) x hx G R B hB
      hvirtual).elim

end
end Agafonov.Algthermo

#check (Agafonov.Algthermo.clockedLanguageSelection :
  Agafonov.Algthermo.ClockedLanguageSelectionStatement)
#print axioms Agafonov.Algthermo.exists_positiveOneHead_exponentialGain
#print axioms Agafonov.Algthermo.history_reindexedOblivious
#print axioms Agafonov.Algthermo.clockedSelectionBets_capital
#print axioms Agafonov.Algthermo.exists_window_length_of_exponential_bound
#print axioms Agafonov.Algthermo.not_exponentialGain_clockedVirtualCapital
#print axioms Agafonov.Algthermo.clockedLanguageSelection
