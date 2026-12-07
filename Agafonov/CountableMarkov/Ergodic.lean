module
public import Agafonov.CountableMarkov.Excursion
public import Agafonov.CountableMarkov.Renewal
@[expose] public section

/-!
# The ergodic theorem for Markov chains on a countable state space

HLMS Theorem A.2, Norris, *Markov Chains*, Theorem 1.10.2: for an irreducible
transition matrix `P`, every `Markov(ν, P)` chain satisfies, for every state `j`,
`V_j(n) / n → 1 / m_j` almost surely, where `V_j(n)` is the number of visits to `j` before time
`n` and `m_j ∈ [1, ∞]` is the mean return time (`1 / ∞ = 0`).

Proof.
* Transient `j`: there are finitely many visits a.s., and `m_j = ∞`.
* Recurrent `j` (then every state is recurrent and the chain visits `j` infinitely often a.s.):
  the gaps `τ_{k+1} - τ_k` between consecutive visits (`visitGap`) are pairwise independent with
  common law `f^(·)_{jj}`, which we derive from the strong Markov property at the visit times.
  The strong law of large numbers (finite mean) or `ae_tendsto_sum_div_atTop` (infinite mean)
  gives `τ_r / r → m_j`, and `Nat.tendsto_count_div` turns this into `V_j(n) / n → 1 / m_j`.

Main results:
* `IsMarkovChain.ae_tendsto_visits_div`: the ergodic theorem.
* `TransMatrix.tendsto_cesaro_step`: the Cesàro form `(1/n) ∑_{k<n} p^(k)_{ij} → 1 / m_j`
  (HLMS Theorem A.3), by dominated convergence.
* `TransMatrix.summable_invMeanReturn`, `TransMatrix.tsum_invMeanReturn_le_one`:
  `∑_j 1 / m_j ≤ 1`.
-/

namespace Agafonov.Markov

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → I} {ν : PMF I}
  {P : TransMatrix I}

/-! ### The mean return time -/

namespace TransMatrix

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem firstPassage_zero (j i : I) : P.firstPassage j 0 i = 0 := rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem returnProb_le_tsum_mul (j : I) :
    P.returnProb j ≤ ∑' n : ℕ, (n : ℝ≥0∞) * P.firstPassage j n j := by
  refine tsum_le_tsum fun n => ?_
  rcases n with _ | n
  · rw [firstPassage_zero]; exact zero_le
  · exact le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.succ_pos n)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
/-- For a recurrent state, `m_j = ∑ₙ n f^(n)_{jj}`. -/
theorem meanReturn_of_recurrent {j : I} (hj : P.IsRecurrent j) :
    P.meanReturn j = ∑' n : ℕ, (n : ℝ≥0∞) * P.firstPassage j n j := by
  rw [meanReturn, hj, tsub_self, mul_zero, add_zero]

/-- For a transient state, `m_j = ∞`. -/
theorem meanReturn_eq_top_of_not_recurrent {j : I} (hj : ¬ P.IsRecurrent j) :
    P.meanReturn j = ∞ := by
  have h : 1 - P.returnProb j ≠ 0 := by
    rw [Ne, tsub_eq_zero_iff_le]
    exact fun h => hj (le_antisymm (P.returnProb_le_one j) h)
  rw [meanReturn, ENNReal.top_mul h, add_top]

/-- `m_j ≥ 1`. -/
theorem one_le_meanReturn (j : I) : 1 ≤ P.meanReturn j := by
  by_cases hj : P.IsRecurrent j
  · rw [meanReturn_of_recurrent hj, ← hj]
    exact P.returnProb_le_tsum_mul j
  · rw [meanReturn_eq_top_of_not_recurrent hj]
    exact le_top

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem invMeanReturn_nonneg (j : I) : 0 ≤ P.invMeanReturn j := ENNReal.toReal_nonneg

theorem invMeanReturn_of_not_recurrent {j : I} (hj : ¬ P.IsRecurrent j) :
    P.invMeanReturn j = 0 := by
  rw [invMeanReturn, meanReturn_eq_top_of_not_recurrent hj, ENNReal.inv_top,
    ENNReal.toReal_zero]

end TransMatrix

/-! ### Visits and the counting function -/

section Counting

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω]

variable {j : I}

open Classical in
theorem visits_eq_count (n : ℕ) (ω : Ω) :
    visits X j n ω = Nat.count (fun k => X k ω = j) n := by
  rw [Nat.count_eq_card_filter_range]
  rfl

/-- If `τ_r = n`, then `n` is the `r`-th element of `{k | X k ω = j}`. -/
theorem nth_eq_of_mem_visitAt {r n : ℕ} {ω : Ω} (h : ω ∈ visitAt X j r n) :
    Nat.nth (fun k => X k ω = j) r = n := by
  classical
  have := Nat.nth_count (p := fun k => X k ω = j) h.1
  rwa [← visits_eq_count, h.2] at this

theorem visits_le (n : ℕ) (ω : Ω) : visits X j n ω ≤ n := by
  classical
  calc visits X j n ω ≤ (range n).card := card_filter_le _ _
    _ = n := card_range n

end Counting

/-! ### The gaps between consecutive visits -/

/-- The gap `τ_{k+1} - τ_k` between the visits to `j` with indices `k` and `k + 1`, as a natural
number (it is `0` when `τ_{k+1} = ∞`). -/
noncomputable def visitGap (X : ℕ → Ω → I) (j : I) (k : ℕ) (ω : Ω) : ℕ :=
  (visitTime X j (k + 1) ω).toNat - (visitTime X j k ω).toNat

/-- The event `τ_{k+1} = τ_k + a` with `τ_k < ∞`. -/
def gapAt (X : ℕ → Ω → I) (j : I) (k a : ℕ) : Set Ω :=
  ⋃ n, visitAt X j k n ∩ visitAt X j (k + 1) (a + n)

section Gaps

variable {j : I}

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem visitGap_eq_of_mem {k n m : ℕ} {ω : Ω} (hn : ω ∈ visitAt X j k n)
    (hm : ω ∈ visitAt X j (k + 1) m) : visitGap X j k ω = m - n := by
  rw [visitGap, visitTime_eq_of_mem hm, visitTime_eq_of_mem hn, ENat.toNat_natCast, ENat.toNat_natCast]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem preimage_visitGap {k a : ℕ} (ha : a ≠ 0) :
    visitGap X j k ⁻¹' {a} = gapAt X j k a := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, gapAt, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro h
    by_cases hex : ∃ m, ω ∈ visitAt X j (k + 1) m
    · obtain ⟨m, hm⟩ := hex
      obtain ⟨n, -, hn⟩ := exists_visitAt_of_le hm (Nat.le_succ k)
      rw [visitGap_eq_of_mem hn hm] at h
      have hnm := visitAt_lt hm hn (Nat.lt_succ_self k)
      refine ⟨n, hn, ?_⟩
      rwa [show a + n = m by omega]
    · rw [visitGap, visitTime_eq_top hex, ENat.toNat_top, zero_tsub] at h
      exact absurd h.symm ha
  · rintro ⟨n, hn, hm⟩
    rw [visitGap_eq_of_mem hn hm, Nat.add_sub_cancel]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem visitGap_ne_zero {k m : ℕ} {ω : Ω} (hm : ω ∈ visitAt X j (k + 1) m) :
    visitGap X j k ω ≠ 0 := by
  obtain ⟨n, -, hn⟩ := exists_visitAt_of_le hm (Nat.le_succ k)
  have := visitAt_lt hm hn (Nat.lt_succ_self k)
  rw [visitGap_eq_of_mem hn hm]
  omega

theorem measurable_visitGap (hm : ∀ n, Measurable (X n)) (j : I) (k : ℕ) :
    Measurable (visitGap X j k) := by
  have h : Measurable fun ω =>
      ((visitTime X j (k + 1) ω).toNat, (visitTime X j k ω).toNat) :=
    ((measurable_of_countable _).comp (measurable_visitTime hm j (k + 1))).prodMk
      ((measurable_of_countable _).comp (measurable_visitTime hm j k))
  exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp h

theorem measurableSet_gapAt (hm : ∀ n, Measurable (X n)) (j : I) (k a : ℕ) :
    MeasurableSet (gapAt X j k a) :=
  .iUnion fun n => (measurableSet_visitAt hm j k n).inter (measurableSet_visitAt hm j (k + 1) _)

/-- **Strong Markov property at `τ_l`, gap form.** If `E` is determined by the path up to
`τ_l`, then `P(E, τ_{l+1} = τ_l + b) = P(E, τ_l < ∞) f^(b)_{jj}`. -/
theorem IsMarkovChain.measure_inter_gapAt (hX : IsMarkovChain μ X ν P) (j : I) {l : ℕ}
    {E : Set Ω} (hE : ∀ n, Determined X n (E ∩ visitAt X j l n)) (b : ℕ) :
    μ (E ∩ gapAt X j l b) =
      μ (E ∩ {ω | ∃ n, ω ∈ visitAt X j l n}) * P.firstPassage j b j := by
  have e1 : E ∩ gapAt X j l b =
      ⋃ n, (E ∩ visitAt X j l n) ∩ visitAt (fun k => X (k + n)) j 1 b := by
    ext ω
    simp only [gapAt, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hE, n, hn, hb⟩
      exact ⟨n, ⟨hE, hn⟩, (visitAt_shift hn 1 b).1 hb⟩
    · rintro ⟨n, ⟨hE, hn⟩, hb⟩
      exact ⟨hE, n, hn, (visitAt_shift hn 1 b).2 hb⟩
  have e2 : E ∩ {ω | ∃ n, ω ∈ visitAt X j l n} = ⋃ n, E ∩ visitAt X j l n := by
    ext ω; simp
  rw [e1, e2, measure_iUnion, measure_iUnion, ← ENNReal.tsum_mul_right]
  · congr 1
    funext n
    exact hX.measure_inter_restart (hE n) (fun ω hω => hω.2.1)
      fun μ' hμ' => hμ'.measure_visitAt_one_pure b
  · intro n m hnm
    exact (visitAt_disjoint hnm).mono Set.inter_subset_right Set.inter_subset_right
  · exact fun n => (hE n).measurableSet hX.measurable
  · intro n m hnm
    exact (visitAt_disjoint hnm).mono (Set.inter_subset_left.trans Set.inter_subset_right)
      (Set.inter_subset_left.trans Set.inter_subset_right)
  · exact fun n => ((hE n).measurableSet hX.measurable).inter
      (measurableSet_visitAt (fun k => hX.measurable (k + n)) j 1 b)

/-- Under "every visit time is finite a.s.", the gap `τ_{k+1} - τ_k` is `0` with probability
`0`. -/
theorem IsMarkovChain.measure_visitGap_zero (hX : IsMarkovChain μ X ν P)
    (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) (k : ℕ) :
    μ (visitGap X j k ⁻¹' {0}) = 0 := by
  have := hX.isProbabilityMeasure
  refine measure_mono_null (fun ω hω => ?_) ((prob_compl_eq_zero_iff
    (measurableSet_exists_visitAt hX.measurable j (k + 1))).2 (hall (k + 1)))
  rintro ⟨m, hm⟩
  exact visitGap_ne_zero hm hω

/-- **The law of a gap**: `P(τ_{l+1} - τ_l = b) = f^(b)_{jj}`. -/
theorem IsMarkovChain.measure_visitGap (hX : IsMarkovChain μ X ν P)
    (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) (l b : ℕ) :
    μ (visitGap X j l ⁻¹' {b}) = P.firstPassage j b j := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [hX.measure_visitGap_zero hall]
    rfl
  · rw [preimage_visitGap hb.ne']
    have := hX.measure_inter_gapAt j (E := Set.univ) (l := l)
      (fun n => (determined_univ n).inter (determined_visitAt j l n)) b
    rwa [Set.univ_inter, Set.univ_inter, hall, one_mul] at this

/-- **Independence of two gaps**: for `k < l`,
`P(τ_{k+1} - τ_k = a, τ_{l+1} - τ_l = b) = f^(a)_{jj} f^(b)_{jj}`. -/
theorem IsMarkovChain.measure_visitGap_inter (hX : IsMarkovChain μ X ν P)
    (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) {k l : ℕ} (hkl : k < l) (a b : ℕ) :
    μ (visitGap X j k ⁻¹' {a} ∩ visitGap X j l ⁻¹' {b}) =
      P.firstPassage j a j * P.firstPassage j b j := by
  have := hX.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [TransMatrix.firstPassage_zero, zero_mul]
    exact measure_mono_null Set.inter_subset_left (hX.measure_visitGap_zero hall k)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [TransMatrix.firstPassage_zero, mul_zero]
    exact measure_mono_null Set.inter_subset_right (hX.measure_visitGap_zero hall l)
  have hdet : ∀ n, Determined X n (gapAt X j k a ∩ visitAt X j l n) := by
    rintro n ω ω' h ⟨hg, hl⟩
    obtain ⟨m, hm, hm1⟩ := Set.mem_iUnion.1 hg
    have hle : a + m ≤ n := visitAt_le hl hm1 (by omega)
    exact ⟨Set.mem_iUnion.2 ⟨m,
      determined_visitAt j k m ω ω' (fun i hi => h i (by omega)) hm,
      determined_visitAt j (k + 1) (a + m) ω ω' (fun i hi => h i (by omega)) hm1⟩,
      determined_visitAt j l n ω ω' h hl⟩
  have hc : μ {ω | ∃ n, ω ∈ visitAt X j l n}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_exists_visitAt hX.measurable j l)).2 (hall l)
  rw [preimage_visitGap ha.ne', preimage_visitGap hb.ne', hX.measure_inter_gapAt j hdet b,
    measure_inter_conull hc, ← preimage_visitGap ha.ne', hX.measure_visitGap hall]

/-- The gaps are pairwise independent. -/
theorem IsMarkovChain.indepFun_visitGap (hX : IsMarkovChain μ X ν P)
    (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) {k l : ℕ} (hkl : k ≠ l) :
    IndepFun (visitGap X j k) (visitGap X j l) μ := by
  have := hX.isProbabilityMeasure
  have hk := measurable_visitGap hX.measurable j k
  have hl := measurable_visitGap hX.measurable j l
  rw [indepFun_iff_map_prod_eq_prod_map_map hk.aemeasurable hl.aemeasurable]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ => ?_
  rw [Measure.map_apply (hk.prodMk hl) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply hk (measurableSet_singleton _),
    Measure.map_apply hl (measurableSet_singleton _), hX.measure_visitGap hall,
    hX.measure_visitGap hall]
  have e : (fun ω => (visitGap X j k ω, visitGap X j l ω)) ⁻¹' ({a} ×ˢ {b}) =
      visitGap X j k ⁻¹' {a} ∩ visitGap X j l ⁻¹' {b} := by
    ext ω; simp
  rw [e]
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · exact hX.measure_visitGap_inter hall h a b
  · rw [Set.inter_comm, hX.measure_visitGap_inter hall h b a, mul_comm]

/-- The gaps are identically distributed. -/
theorem IsMarkovChain.identDistrib_visitGap (hX : IsMarkovChain μ X ν P)
    (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) (k : ℕ) :
    IdentDistrib (visitGap X j k) (visitGap X j 0) μ μ where
  aemeasurable_fst := (measurable_visitGap hX.measurable j k).aemeasurable
  aemeasurable_snd := (measurable_visitGap hX.measurable j 0).aemeasurable
  map_eq := Measure.ext_of_singleton fun b => by
    rw [Measure.map_apply (measurable_visitGap hX.measurable j k) (measurableSet_singleton _),
      Measure.map_apply (measurable_visitGap hX.measurable j 0) (measurableSet_singleton _),
      hX.measure_visitGap hall, hX.measure_visitGap hall]

/-- The mean gap: `E (τ₁ - τ₀) = ∑ₙ n f^(n)_{jj}`. -/
theorem IsMarkovChain.lintegral_visitGap (hX : IsMarkovChain μ X ν P)
    (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) (k : ℕ) :
    ∫⁻ ω, (visitGap X j k ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, (n : ℝ≥0∞) * P.firstPassage j n j := by
  have hk := measurable_visitGap hX.measurable j k
  rw [← lintegral_map (f := fun b : ℕ => (b : ℝ≥0∞)) (measurable_of_countable _) hk,
    lintegral_countable']
  congr 1
  funext n
  rw [Measure.map_apply hk (measurableSet_singleton _), hX.measure_visitGap hall]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
/-- Along a path with infinitely many visits, `τ_r = τ₀ + ∑_{k<r} (τ_{k+1} - τ_k)`. -/
theorem nth_eq_add_sum {ω : Ω} (hω : ∀ r, ∃ n, ω ∈ visitAt X j r n) (r : ℕ) :
    (Nat.nth (fun t => X t ω = j) r : ℝ) =
      Nat.nth (fun t => X t ω = j) 0 + ∑ k ∈ range r, (visitGap X j k ω : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨n, hn⟩ := hω r
    obtain ⟨m, hm⟩ := hω (r + 1)
    have h1 : Nat.nth (fun t => X t ω = j) (r + 1) =
        Nat.nth (fun t => X t ω = j) r + visitGap X j r ω := by
      rw [nth_eq_of_mem_visitAt hn, nth_eq_of_mem_visitAt hm, visitGap_eq_of_mem hn hm]
      have := visitAt_lt hm hn (Nat.lt_succ_self r)
      omega
    rw [h1, Nat.cast_add, ih, sum_range_succ]
    ring

end Gaps

/-! ### The ergodic theorem -/

section Ergodic

variable {j : I}

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
/-- Along a path with infinitely many visits, `r / τ_r → c` implies `V_j(n) / n → c`. -/
theorem tendsto_visits_div_of_nth {ω : Ω} (hω : ∀ r, ∃ n, ω ∈ visitAt X j r n) {c : ℝ}
    (h : Tendsto (fun r : ℕ => (r : ℝ) / Nat.nth (fun t => X t ω = j) r) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (visits X j n ω : ℝ) / n) atTop (𝓝 c) := by
  classical
  have hinf : (Set.ofPred fun t => X t ω = j).Infinite :=
    Nat.frequently_atTop_iff_infinite.1 ((frequently_iff_forall_exists_visitAt j ω).2 hω)
  simp_rw [visits_eq_count]
  exact Nat.tendsto_count_div hinf h

/-- **Ergodic theorem, recurrent case.** If `j` is recurrent and the chain visits `j` infinitely
often a.s., then `V_j(n) / n → 1 / m_j` a.s. -/
theorem IsMarkovChain.ae_tendsto_visits_div_of_recurrent (hX : IsMarkovChain μ X ν P)
    (hj : P.IsRecurrent j) (hall : ∀ r, μ {ω | ∃ n, ω ∈ visitAt X j r n} = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (visits X j n ω : ℝ) / n) atTop (𝓝 (P.invMeanReturn j)) := by
  have := hX.isProbabilityMeasure
  set Y : ℕ → Ω → ℝ := fun k ω => (visitGap X j k ω : ℝ) with hY
  have hcast : Measurable fun n : ℕ => (n : ℝ) := measurable_of_countable _
  have hindep : Pairwise fun k l => IndepFun (Y k) (Y l) μ := fun k l hkl =>
    (hX.indepFun_visitGap hall hkl).comp hcast hcast
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := fun k =>
    (hX.identDistrib_visitGap hall k).comp hcast
  have hgood : ∀ᵐ ω ∂μ, ∀ r, ∃ n, ω ∈ visitAt X j r n :=
    ae_all_iff.2 fun r => MeasureTheory.ae_iff.2 ((prob_compl_eq_zero_iff
      (measurableSet_exists_visitAt hX.measurable j r)).2 (hall r))
  have hm := TransMatrix.meanReturn_of_recurrent hj
  have hlin : ∫⁻ ω, (visitGap X j 0 ω : ℝ≥0∞) ∂μ = P.meanReturn j := by
    rw [hX.lintegral_visitGap hall, hm]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂μ = P.meanReturn j := by
    simp only [hY, ENNReal.ofReal_natCast]
    exact hlin
  by_cases htop : P.meanReturn j = ∞
  · have hslln := ae_tendsto_sum_div_atTop Y (fun k ω => Nat.cast_nonneg _) hindep hident
      (hlint.trans htop)
    filter_upwards [hgood, hslln] with ω hω hs
    refine tendsto_visits_div_of_nth hω ?_
    rw [TransMatrix.invMeanReturn, htop, ENNReal.inv_top, ENNReal.toReal_zero]
    have hge : Tendsto (fun r : ℕ => (Nat.nth (fun t => X t ω = j) r : ℝ) / r) atTop atTop := by
      refine tendsto_atTop_mono (fun r => ?_) hs
      rw [nth_eq_add_sum hω r]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (Nat.cast_nonneg r)
    exact (tendsto_inv_atTop_zero.comp hge).congr fun r => inv_div _ _
  · have hY0 : Y 0 = fun ω => ((visitGap X j 0 ω : ℝ≥0∞)).toReal := by
      funext ω; simp [hY]
    have hmeas : AEMeasurable (fun ω => (visitGap X j 0 ω : ℝ≥0∞)) μ :=
      ((measurable_of_countable _).comp (measurable_visitGap hX.measurable j 0)).aemeasurable
    have hint : Integrable (Y 0) μ := by
      rw [hY0]
      exact integrable_toReal_of_lintegral_ne_top hmeas (hlin ▸ htop)
    have hmean : μ[Y 0] = (P.meanReturn j).toReal := by
      rw [hY0, integral_toReal hmeas (ae_of_all _ fun ω => ENNReal.natCast_lt_top _), hlin]
    have hslln := strong_law_ae_real Y hint hindep hident
    rw [hmean] at hslln
    filter_upwards [hgood, hslln] with ω hω hs
    refine tendsto_visits_div_of_nth hω ?_
    have hpos : (P.meanReturn j).toReal ≠ 0 :=
      (ENNReal.toReal_pos (zero_lt_one.trans_le (P.one_le_meanReturn j)).ne' htop).ne'
    have h1 : Tendsto (fun r : ℕ => (Nat.nth (fun t => X t ω = j) r : ℝ) / r) atTop
        (𝓝 (P.meanReturn j).toReal) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat
        (Nat.nth (fun t => X t ω = j) 0 : ℝ)).add hs
      rw [zero_add] at this
      refine this.congr fun r => ?_
      rw [nth_eq_add_sum hω r, add_div]
    rw [TransMatrix.invMeanReturn, ENNReal.toReal_inv]
    exact (h1.inv₀ hpos).congr fun r => inv_div _ _

/-- **Ergodic theorem, transient case.** If `j` is transient, then `V_j(n) / n → 0 = 1 / m_j`
a.s. -/
theorem IsMarkovChain.ae_tendsto_visits_div_of_not_recurrent (hX : IsMarkovChain μ X ν P)
    (hj : ¬ P.IsRecurrent j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (visits X j n ω : ℝ) / n) atTop (𝓝 (P.invMeanReturn j)) := by
  have h := measure_eq_zero_iff_ae_notMem.1 (hX.measure_frequently_of_not_recurrent hj)
  filter_upwards [h] with ω hω
  classical
  rw [TransMatrix.invMeanReturn_of_not_recurrent hj]
  have hfin : (Set.ofPred fun t => X t ω = j).Finite := by
    rw [← Set.not_infinite, ← Nat.frequently_atTop_iff_infinite]
    exact hω
  simp_rw [visits_eq_count]
  exact Nat.tendsto_count_div_of_finite hfin

/-- **Ergodic theorem** (HLMS Theorem A.2; Norris, Theorem 1.10.2). For an
irreducible `P`, every `Markov(ν, P)` chain and every state `j`,
`V_j(n) / n → 1 / m_j` almost surely (with `1 / ∞ = 0`). -/
theorem IsMarkovChain.ae_tendsto_visits_div (hX : IsMarkovChain μ X ν P) (hP : P.Irreducible)
    (j : I) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (visits X j n ω : ℝ) / n) atTop (𝓝 (P.invMeanReturn j)) := by
  have := hX.isProbabilityMeasure
  by_cases hj : P.IsRecurrent j
  · refine hX.ae_tendsto_visits_div_of_recurrent hj fun r => le_antisymm prob_le_one ?_
    rw [← hX.measure_frequently_of_irreducible hP hj j, setOf_frequently_eq]
    exact measure_mono (Set.iInter_subset _ r)
  · exact hX.ae_tendsto_visits_div_of_not_recurrent hj

end Ergodic

end Agafonov.Markov
