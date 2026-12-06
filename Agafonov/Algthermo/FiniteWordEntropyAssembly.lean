module
public import Agafonov.Algthermo.FiniteWordEmpiricalEntropy
public import Agafonov.Algthermo.FiniteWordSilentTime
public import Agafonov.Algthermo.FiniteWordDescriptions
@[expose] public section

/-! Segment entropy, uniform logarithmic overhead, and the finite-word inequality. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical
open Agafonov.Algthermo.Storage.FiniteWordPieces

noncomputable section

private theorem assembly_logBits_nonneg (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ logBits x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_nonneg (by norm_num))

private theorem assembly_logBits_mono {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : logBits x ≤ logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_nonneg (by norm_num))

private theorem assembly_logBits_mul {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : logBits (x*y) = logBits x + logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem assembly_logBits_two : logBits 2 = 1 := by
  unfold logBits
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private theorem assembly_states_log_nonneg (G : PushdownGambler) :
    0 ≤ logBits (G.states : ℝ) := by
  have h : 1 ≤ G.states := Nat.zero_lt_of_lt G.start.state.isLt
  apply assembly_logBits_nonneg
  exact_mod_cast h

theorem assembly_overhead_nonneg (G : PushdownGambler) :
    0 ≤ sliceDescriptionOverhead G := by
  have hI : 0 < initialSliceFields G := by
    unfold initialSliceFields
    exact pow_pos (by omega) 2
  have h : 1 ≤ initialSliceFields G + localSliceFields G := by omega
  have hr : (1 : ℝ) ≤ ((initialSliceFields G + localSliceFields G : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold sliceDescriptionOverhead
  linarith [assembly_logBits_nonneg _ hr]

theorem segmentEntropy_le_pushCost
    (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hlen : w.length = N*k) (hm : 0 < G.wordMass w) :
    segmentEntropy G w k N ≤
      pushCost G w k N/(N : ℝ) +
        2*sliceDescriptionOverhead G+3+
        2*logBits ((k : ℝ)+1) +
        4*logBits
          (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ)) := by
  classical
  let T := snapshotClock G w w.length
  let D := FiniteDescriptionList (SliceDescription G k T) N
  let p : D → ℝ :=
    finiteDescriptionListWeight (sliceDescriptionWeight G k T)
  let decode : D → Option (List (Fin G.symbols)) :=
    decodeDescriptionList (sliceDescriptionDecode G k T)
  have hdesc (i : ℕ) (hi : i ∈ Finset.range N) :
      ∃ d : D, decode d = some (consumedSegment G w k i) ∧
        0 < p d ∧ logBits (1/p d) ≤ blockDescriptionCharge G w k i :=
    segment_description G w k N i hk hN hlen (Finset.mem_range.mp hi) hm
  have hzero : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  let desc (i : ℕ) : D :=
    if hi : i ∈ Finset.range N then Classical.choose (hdesc i hi)
    else Classical.choose (hdesc 0 hzero)
  have hchosen (i : ℕ) (hi : i ∈ Finset.range N) :
      decode (desc i) = some (consumedSegment G w k i) ∧
        0 < p (desc i) ∧
        logBits (1/p (desc i)) ≤ blockDescriptionCharge G w k i := by
    simpa only [desc, dite_eq_left hi] using Classical.choose_spec (hdesc i hi)
  obtain ⟨hp, hsum⟩ := sliceDescriptionWeight_subprob G k T
  have hlist := finiteDescriptionListWeight_subprob
    (sliceDescriptionWeight G k T) hp hsum N
  have hcost := empiricalSurprisal_le_description_cost
    (Finset.range N) ⟨0, hzero⟩ (consumedSegment G w k)
    desc decode p hlist.1 hlist.2
    (fun i hi => (hchosen i hi).1) (fun i hi => (hchosen i hi).2.1)
  have hcharge :
      (∑ i ∈ Finset.range N, logBits (1/p (desc i))) ≤
        (∑ i ∈ Finset.range N, blockDescriptionCharge G w k i) :=
    Finset.sum_le_sum fun i hi => (hchosen i hi).2.2
  have hd := defined_of_wordMass_pos G w hm
  have hclock := snapshotClock_le_linear G w hd
  have htotal :
      (∑ x ∈ positiveSlices G w k N, sliceDuration G w k x.1 x.2) ≤
        pushdownTimeCoefficient G*(N*k+1)+2*N := by
    calc
      _ ≤ snapshotClock G w w.length+2*N :=
        slice_duration_sum_le G w k N hd hlen
      _ ≤ _ := by
        rw [← hlen]
        exact Nat.add_le_add_right hclock _
  have hlogs := interval_log_sum_bound (positiveSlices G w k N)
    (fun x => sliceDuration G w k x.1 x.2)
    (pushdownTimeCoefficient G) k N hN hk
    (positiveSlices_card_le G w k N) htotal
  have hbudget :
      (∑ i ∈ Finset.range N, blockDescriptionCharge G w k i) ≤
        pushCost G w k N +
          (2 : ℝ)*N*
            (sliceDescriptionOverhead G+1+logBits ((k : ℝ)+1)) +
          (N : ℝ) +
          2*((2*(N : ℝ))*logBits
            (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ))) :=
    (blockDescriptionCharge_sum_le G w k N).trans
      (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hlogs (by norm_num : (0 : ℝ) ≤ 2)))
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  calc
    segmentEntropy G w k N =
        empiricalSurprisal (Finset.range N) (consumedSegment G w k) :=
      segmentEntropy_eq_empiricalSurprisal G w k N
    _ ≤ (∑ i ∈ Finset.range N, logBits (1/p (desc i))) / (N : ℝ) := by
      simpa only [Finset.card_range] using hcost
    _ ≤ (∑ i ∈ Finset.range N, blockDescriptionCharge G w k i) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcharge hNr.le
    _ ≤ (pushCost G w k N +
          (2 : ℝ)*N*
            (sliceDescriptionOverhead G+1+logBits ((k : ℝ)+1)) +
          (N : ℝ) +
          2*((2*(N : ℝ))*logBits
            (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ)))) / (N : ℝ) :=
      div_le_div_of_nonneg_right hbudget hNr.le
    _ = _ := by
      field_simp [hNr.ne']
      ring

theorem entropy_logarithmic_overhead_absorb
    (a b d c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    let C := a+2*b+d*(1+logBits (3+c))
    0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      a+b*logBits ((k : ℝ)+1)+
        d*logBits (3+c*(k : ℝ)) ≤ C*logBits (k : ℝ) := by
  dsimp only
  have hbase : 0 ≤ logBits (3+c) :=
    assembly_logBits_nonneg _ (by linarith)
  constructor
  · exact add_nonneg (add_nonneg ha (mul_nonneg (by norm_num) hb))
      (mul_nonneg hd (by linarith))
  · intro k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    have hlogk : 1 ≤ logBits (k : ℝ) := calc
      1 = logBits 2 := assembly_logBits_two.symm
      _ ≤ logBits (k : ℝ) := assembly_logBits_mono (by norm_num) hkR
    have hsmall : logBits ((k : ℝ)+1) ≤ 2*logBits (k : ℝ) := by
      have hquad : 0 ≤ ((k : ℝ)-2)*((k : ℝ)+1) :=
        mul_nonneg (by linarith) (by linarith)
      calc
        _ ≤ logBits ((k : ℝ)*(k : ℝ)) :=
          assembly_logBits_mono (by linarith) (by nlinarith only [hquad])
        _ = _ := by
          rw [assembly_logBits_mul hkpos hkpos]
          ring
    have hlarge : logBits (3+c*(k : ℝ)) ≤
        (1+logBits (3+c))*logBits (k : ℝ) := by
      have hprod : 0 ≤ c*(k : ℝ) := mul_nonneg hc hkpos.le
      calc
        _ ≤ logBits ((3+c)*(k : ℝ)) :=
          assembly_logBits_mono (by linarith) (by linarith)
        _ = logBits (3+c)+logBits (k : ℝ) :=
          assembly_logBits_mul (by linarith) hkpos
        _ ≤ _ := by
          nlinarith only [mul_nonneg hbase (sub_nonneg.mpr hlogk)]
    have hconst : a ≤ a*logBits (k : ℝ) := by
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hlogk)]
    calc
      _ ≤ a*logBits (k : ℝ) + b*(2*logBits (k : ℝ)) +
          d*((1+logBits (3+c))*logBits (k : ℝ)) :=
        add_le_add (add_le_add hconst (mul_le_mul_of_nonneg_left hsmall hb))
          (mul_le_mul_of_nonneg_left hlarge hd)
      _ = _ := by ring

def finiteWordEntropyConstant (G : PushdownGambler) : ℝ :=
  logBits (G.states : ℝ) +
    2*sliceDescriptionOverhead G+3+
    4*logBits (3+(pushdownTimeCoefficient G : ℝ))+8

theorem finiteWordEntropyConstant_nonneg (G : PushdownGambler) :
    0 ≤ finiteWordEntropyConstant G := by
  have hc : (0 : ℝ) ≤ (pushdownTimeCoefficient G : ℝ) :=
    Nat.cast_nonneg _
  have hlog : 0 ≤ logBits (3+(pushdownTimeCoefficient G : ℝ)) :=
    assembly_logBits_nonneg _ (by linarith)
  unfold finiteWordEntropyConstant
  linarith [assembly_states_log_nonneg G, assembly_overhead_nonneg G]

theorem finiteWordEntropy_holds : finiteWordEntropyStatement := by
  intro G
  refine ⟨finiteWordEntropyConstant G, finiteWordEntropyConstant_nonneg G, ?_⟩
  intro k N w hk hN hlen hm
  have hseg := segmentEntropy_le_pushCost G w k N (by omega) hN hlen hm
  have hentropy := pushdown_entropy_le_segmentEntropy G k N w hN hlen hm
  have hpush :
      pushCost G w k N / (N : ℝ) ≤ logBits (1/G.wordMass w) / (N : ℝ) :=
    div_le_div_of_nonneg_right (pushCost_le_logMass G w k N hlen hm)
      (Nat.cast_nonneg _)
  let a := logBits (G.states : ℝ) + 2*sliceDescriptionOverhead G+3
  have ha : 0 ≤ a := by
    dsimp only [a]
    linarith [assembly_states_log_nonneg G, assembly_overhead_nonneg G]
  have hlog := (entropy_logarithmic_overhead_absorb a 2 4
    (pushdownTimeCoefficient G : ℝ) ha (by norm_num) (by norm_num)
    (Nat.cast_nonneg _)).2 k hk
  change a+2*logBits ((k : ℝ)+1)+
    4*logBits (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ)) ≤
      (a+2*2+4*(1+logBits (3+(pushdownTimeCoefficient G : ℝ)))) *
        logBits (k : ℝ) at hlog
  have hC : a+2*2+4*(1+logBits (3+(pushdownTimeCoefficient G : ℝ))) =
      finiteWordEntropyConstant G := by
    unfold finiteWordEntropyConstant a
    ring
  rw [hC] at hlog
  calc
    alignedEntropy w k N ≤
        logBits (1/G.wordMass w) / (N : ℝ) + logBits (G.states : ℝ) +
          (logBits (1/G.wordMass w) / (N : ℝ) +
            2*sliceDescriptionOverhead G+3+
            2*logBits ((k : ℝ)+1)+
            4*logBits (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ))) := by
      linarith only [hentropy, hseg, hpush]
    _ = (2 : ℝ)/N * logBits (1/G.wordMass w) +
          (a+2*logBits ((k : ℝ)+1)+
            4*logBits (3+(pushdownTimeCoefficient G : ℝ)*(k : ℝ))) := by
      dsimp only [a]
      ring
    _ ≤ _ := add_le_add (le_refl _) hlog

end
end Agafonov.Algthermo.Storage
