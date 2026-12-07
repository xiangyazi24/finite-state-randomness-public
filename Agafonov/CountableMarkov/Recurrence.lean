module
public import Agafonov.CountableMarkov.MarkovProperty
@[expose] public section

/-!
# Visits, visit times and the recurrence criterion

For `Markov(ν, P)` chains on a countable state space (Norris, *Markov Chains*, §1.5):
* visit times: `visitAt X j r n` is the event `τ_r = n` (`τ₀` = first visit at a time `≥ 0`),
  `visitTime X j r : Ω → ℕ∞` the visit time as a random variable;
* `IsMarkovChain.measure_exists_visitAt_pure`: `P_j(at least r returns) = f_j ^ r`;
  `measure_frequently_of_recurrent`, `measure_frequently_of_not_recurrent`,
  `isRecurrent_iff_measure_frequently`;
* `TransMatrix.tsum_step_eq_tsum_pow`, `TransMatrix.isRecurrent_iff_tsum_step` (Norris 1.5.3).
-/

namespace Agafonov.Markov

open MeasureTheory Filter
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → I} {ν : PMF I}
  {P : TransMatrix I}

/-! ### Visits and visit times -/

section Visits

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω]

variable {j : I} {ω : Ω}

theorem visits_zero : visits X j 0 ω = 0 := by simp [visits]

open Classical in
theorem visits_eq_sum (n : ℕ) :
    visits X j n ω = ∑ k ∈ Finset.range n, if X k ω = j then 1 else 0 := by
  rw [visits, Finset.card_filter]

theorem visits_succ_of_eq {n : ℕ} (h : X n ω = j) : visits X j (n + 1) ω = visits X j n ω + 1 := by
  classical
  rw [visits_eq_sum, visits_eq_sum, Finset.sum_range_succ, ite_eq_left h]

theorem visits_succ_of_ne {n : ℕ} (h : X n ω ≠ j) : visits X j (n + 1) ω = visits X j n ω := by
  classical
  rw [visits_eq_sum, visits_eq_sum, Finset.sum_range_succ, ite_eq_right h, add_zero]

theorem visits_succ_le (n : ℕ) : visits X j (n + 1) ω ≤ visits X j n ω + 1 := by
  by_cases h : X n ω = j
  · rw [visits_succ_of_eq h]
  · rw [visits_succ_of_ne h]; omega

/-- Visits up to time `m + n` = visits up to time `n` + visits of the shifted chain. -/
theorem visits_add (m n : ℕ) :
    visits X j (m + n) ω = visits X j n ω + visits (fun k => X (k + n)) j m ω := by
  induction m with
  | zero => simp [visits_zero]
  | succ m ih =>
    rw [Nat.succ_add]
    by_cases h : X (m + n) ω = j
    · rw [visits_succ_of_eq h, visits_succ_of_eq (X := fun k => X (k + n)) h, ih, add_assoc]
    · rw [visits_succ_of_ne h, visits_succ_of_ne (X := fun k => X (k + n)) h, ih]

theorem visits_mono {n m : ℕ} (h : n ≤ m) : visits X j n ω ≤ visits X j m ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [visits_add]
  omega

theorem visits_lt_of_eq {n m : ℕ} (h : X n ω = j) (hnm : n < m) :
    visits X j n ω < visits X j m ω := by
  have := visits_mono (X := X) (j := j) (ω := ω) (Nat.succ_le_of_lt hnm)
  rw [visits_succ_of_eq h] at this
  omega

theorem visits_eq_zero_iff (n : ℕ) : visits X j n ω = 0 ↔ ∀ k < n, X k ω ≠ j := by
  induction n with
  | zero => simp [visits_zero]
  | succ n ih =>
    by_cases h : X n ω = j
    · rw [visits_succ_of_eq h]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff, not_forall]
      exact ⟨n, by omega, fun h' => h' h⟩
    · rw [visits_succ_of_ne h, ih]
      constructor
      · intro h' k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h' k hk
        · exact h
      · exact fun h' k hk => h' k (by omega)

theorem visits_congr {n : ℕ} {ω' : Ω} (h : ∀ k < n, X k ω = X k ω') :
    visits X j n ω = visits X j n ω' := by
  classical
  rw [visits_eq_sum, visits_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.1 hk)]

/-- Every value below `V_j(n)` is the visit count at an earlier visit to `j`. -/
theorem exists_visit_of_lt_visits {s n : ℕ} (h : s < visits X j n ω) :
    ∃ m < n, X m ω = j ∧ visits X j m ω = s := by
  induction n with
  | zero => simp [visits_zero] at h
  | succ n ih =>
    by_cases hs : s < visits X j n ω
    · obtain ⟨m, hm, hm'⟩ := ih hs
      exact ⟨m, by omega, hm'⟩
    · have hle := visits_succ_le (X := X) (j := j) (ω := ω) n
      by_cases hn : X n ω = j
      · exact ⟨n, by omega, hn, by omega⟩
      · rw [visits_succ_of_ne hn] at h
        exact absurd h hs

end Visits

/-- `τ_r = n`: the visit to `j` with index `r` (indices start at `0`, times at `0`) is at time
`n`. So `τ₀` is the first hitting time of `j` at a time `≥ 0`, and for a chain started at `j`,
`τ_r` is the time of the `r`-th return. -/
def visitAt (X : ℕ → Ω → I) (j : I) (r n : ℕ) : Set Ω :=
  {ω | X n ω = j ∧ visits X j n ω = r}

section VisitAt

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω]

variable {j : I} {ω : Ω}

theorem determined_visitAt (j : I) (r n : ℕ) : Determined X n (visitAt X j r n) := by
  rintro ω ω' h ⟨h1, h2⟩
  refine ⟨by rw [← h n le_rfl]; exact h1, ?_⟩
  rw [← visits_congr fun k hk => h k hk.le]
  exact h2

theorem visitAt_unique {r n m : ℕ} (hn : ω ∈ visitAt X j r n) (hm : ω ∈ visitAt X j r m) :
    n = m := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := visits_lt_of_eq hn.1 h; have := hn.2; have := hm.2; omega
  · have := visits_lt_of_eq hm.1 h; have := hn.2; have := hm.2; omega

theorem visitAt_disjoint {r n m : ℕ} (h : n ≠ m) :
    Disjoint (visitAt X j r n) (visitAt X j r m) :=
  Set.disjoint_left.2 fun _ hn hm => h (visitAt_unique hn hm)

theorem visitAt_disjoint_index {r s n : ℕ} (h : r ≠ s) :
    Disjoint (visitAt X j r n) (visitAt X j s n) :=
  Set.disjoint_left.2 fun _ hr hs => h (hr.2.symm.trans hs.2)

theorem visitAt_lt {r s n m : ℕ} (hn : ω ∈ visitAt X j r n) (hm : ω ∈ visitAt X j s m)
    (hsr : s < r) : m < n := by
  by_contra h
  have := visits_mono (X := X) (j := j) (ω := ω) (not_lt.1 h)
  rw [hn.2, hm.2] at this
  omega

theorem visitAt_le {r s n m : ℕ} (hn : ω ∈ visitAt X j r n) (hm : ω ∈ visitAt X j s m)
    (hsr : s ≤ r) : m ≤ n := by
  rcases hsr.lt_or_eq with h | rfl
  · exact (visitAt_lt hn hm h).le
  · exact (visitAt_unique hm hn).le

/-- After `τ_r = n`, the later visits of `X` are the visits of `k ↦ X (k + n)`. -/
theorem visitAt_shift {r n : ℕ} (hn : ω ∈ visitAt X j r n) (s m : ℕ) :
    ω ∈ visitAt X j (r + s) (m + n) ↔ ω ∈ visitAt (fun k => X (k + n)) j s m := by
  simp only [visitAt, Set.mem_ofPred_eq, visits_add, hn.2]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

theorem exists_visitAt_of_lt_visits {s n : ℕ} (h : s < visits X j n ω) :
    ∃ m < n, ω ∈ visitAt X j s m :=
  exists_visit_of_lt_visits h

theorem exists_visitAt_of_le {r s n : ℕ} (hn : ω ∈ visitAt X j r n) (hsr : s ≤ r) :
    ∃ m ≤ n, ω ∈ visitAt X j s m := by
  rcases hsr.lt_or_eq with h | rfl
  · obtain ⟨m, hm, hm'⟩ := exists_visitAt_of_lt_visits (s := s) (n := n) (by rw [hn.2]; exact h)
    exact ⟨m, hm.le, hm'⟩
  · exact ⟨n, le_rfl, hn⟩

theorem exists_visitAt_iff (r : ℕ) :
    (∃ n, ω ∈ visitAt X j r n) ↔ ∃ n, r < visits X j n ω := by
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨n + 1, by rw [visits_succ_of_eq h1]; omega⟩
  · rintro ⟨n, h⟩
    obtain ⟨m, -, hm⟩ := exists_visitAt_of_lt_visits h
    exact ⟨m, hm⟩

theorem visitAt_zero_iff {n : ℕ} : ω ∈ visitAt X j 0 n ↔ X n ω = j ∧ ∀ k < n, X k ω ≠ j := by
  simp [visitAt, visits_eq_zero_iff]

theorem mem_visitAt_zero_zero (h : X 0 ω = j) : ω ∈ visitAt X j 0 0 :=
  ⟨h, visits_zero⟩

/-- For a path started at `j`, the visit with index `1` is the first return. -/
theorem visitAt_one_iff_hitsAt (h0 : X 0 ω = j) (m : ℕ) :
    ω ∈ visitAt X j 1 m ↔ ω ∈ hitsAt X j m := by
  rcases m with _ | m
  · simp [visitAt, hitsAt, visits_zero]
  · have h1 : visits X j 1 ω = 1 := by rw [visits_succ_of_eq h0, visits_zero]
    have hv := visits_add (X := X) (j := j) (ω := ω) m 1
    rw [h1] at hv
    have e : visits X j (m + 1) ω = 1 ↔ visits (fun k => X (k + 1)) j m ω = 0 := by
      rw [hv]; constructor <;> intro <;> omega
    simp only [visitAt, hitsAt, Set.mem_ofPred_eq, e, visits_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, fun k hk1 hk2 => ?_, h1⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact h2 k' (by omega)
    · rintro ⟨-, h2, h3⟩
      exact ⟨h3, fun k hk => h2 (k + 1) (by omega) (by omega)⟩

end VisitAt

theorem measurableSet_visitAt (hm : ∀ n, Measurable (X n)) (j : I) (r n : ℕ) :
    MeasurableSet (visitAt X j r n) :=
  (determined_visitAt j r n).measurableSet hm

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem setOf_exists_visitAt (j : I) (r : ℕ) :
    {ω | ∃ n, ω ∈ visitAt X j r n} = ⋃ n, visitAt X j r n := by
  ext; simp

theorem measurableSet_exists_visitAt (hm : ∀ n, Measurable (X n)) (j : I) (r : ℕ) :
    MeasurableSet {ω | ∃ n, ω ∈ visitAt X j r n} := by
  rw [setOf_exists_visitAt]
  exact .iUnion fun n => measurableSet_visitAt hm j r n

/-- `P(τ_r < ∞) = ∑ₙ P(τ_r = n)`. -/
theorem measure_exists_visitAt (hm : ∀ n, Measurable (X n)) (j : I) (r : ℕ) :
    μ {ω | ∃ n, ω ∈ visitAt X j r n} = ∑' n, μ (visitAt X j r n) := by
  rw [setOf_exists_visitAt, measure_iUnion (fun n m h => visitAt_disjoint h)
    (measurableSet_visitAt hm j r)]

/-! #### The visit times as random variables -/

/-- The visit time `τ_r ∈ ℕ∞` (`⊤` if there are at most `r` visits). -/
noncomputable def visitTime (X : ℕ → Ω → I) (j : I) (r : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ω ∈ visitAt X j r n), (n : ℕ∞)

section VisitTime

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω]

variable {j : I} {ω : Ω}

theorem visitTime_eq_of_mem {r n : ℕ} (h : ω ∈ visitAt X j r n) : visitTime X j r ω = n :=
  le_antisymm (iInf₂_le n h) (le_iInf₂ fun m hm => by rw [visitAt_unique h hm])

theorem visitTime_eq_top {r : ℕ} (h : ¬ ∃ n, ω ∈ visitAt X j r n) : visitTime X j r ω = ⊤ := by
  push Not at h
  simp [visitTime, h]

theorem visitTime_eq_coe_iff {r n : ℕ} : visitTime X j r ω = n ↔ ω ∈ visitAt X j r n := by
  refine ⟨fun h => ?_, visitTime_eq_of_mem⟩
  by_cases hex : ∃ m, ω ∈ visitAt X j r m
  · obtain ⟨m, hm⟩ := hex
    rw [visitTime_eq_of_mem hm, Nat.cast_inj] at h
    exact h ▸ hm
  · rw [visitTime_eq_top hex] at h
    exact absurd h.symm (ENat.natCast_ne_top n)

theorem visitTime_lt_top_iff {r : ℕ} : visitTime X j r ω < ⊤ ↔ ∃ n, ω ∈ visitAt X j r n := by
  constructor
  · intro h
    by_contra hex
    rw [visitTime_eq_top hex] at h
    exact lt_irrefl _ h
  · rintro ⟨n, hn⟩
    rw [visitTime_eq_of_mem hn]
    exact ENat.natCast_lt_top n

end VisitTime

theorem measurable_visitTime (hm : ∀ n, Measurable (X n)) (j : I) (r : ℕ) :
    Measurable (visitTime X j r) := by
  refine measurable_to_countable' fun x => ?_
  induction x using ENat.recTopCoe with
  | top =>
    have : visitTime X j r ⁻¹' {⊤} = {ω | ∃ n, ω ∈ visitAt X j r n}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [← visitTime_lt_top_iff, lt_top_iff_ne_top, not_not]
    rw [this]
    exact (measurableSet_exists_visitAt hm j r).compl
  | coe n =>
    have : visitTime X j r ⁻¹' {(n : ℕ∞)} = visitAt X j r n := by
      ext ω
      exact visitTime_eq_coe_iff
    rw [this]
    exact measurableSet_visitAt hm j r n

/-! ### Multiple returns -/

/-- For a chain started at `j`, the probability that the visit with index `1` exists is the
return probability. -/
theorem IsMarkovChain.measure_exists_visitAt_one {j : I}
    (hX : IsMarkovChain μ X (PMF.pure j) P) :
    μ {ω | ∃ m, ω ∈ visitAt X j 1 m} = P.returnProb j := by
  rw [← hX.measure_X0_inter_pure, ← hX.measure_return, ← hX.measure_X0_inter_pure
    {ω | ∃ n, 1 ≤ n ∧ X n ω = j}, ← iUnion_hitsAt]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, m, hm⟩
    exact ⟨h0, m, (visitAt_one_iff_hitsAt h0 m).1 hm⟩
  · rintro ⟨h0, m, hm⟩
    exact ⟨h0, m, (visitAt_one_iff_hitsAt h0 m).2 hm⟩

/-- **Strong Markov at the visit times.** `P(τ_{r+1} < ∞) = P(τ_r < ∞) f_j`. -/
theorem IsMarkovChain.measure_exists_visitAt_succ (hX : IsMarkovChain μ X ν P) (j : I)
    (r : ℕ) :
    μ {ω | ∃ n, ω ∈ visitAt X j (r + 1) n} =
      μ {ω | ∃ n, ω ∈ visitAt X j r n} * P.returnProb j := by
  have e : {ω | ∃ n, ω ∈ visitAt X j (r + 1) n} =
      ⋃ n, visitAt X j r n ∩ {ω | ∃ m, ω ∈ visitAt (fun k => X (k + n)) j 1 m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨n', h'⟩
      obtain ⟨n, hn, hr⟩ := exists_visitAt_of_le h' (Nat.le_succ r)
      refine ⟨n, hr, n' - n, ?_⟩
      rw [← visitAt_shift hr, Nat.sub_add_cancel hn]
      exact h'
    · rintro ⟨n, hr, m, hm⟩
      exact ⟨m + n, (visitAt_shift hr 1 m).2 hm⟩
  have hY : ∀ n k, Measurable (X (k + n)) := fun n k => hX.measurable (k + n)
  rw [e, measure_iUnion, measure_exists_visitAt hX.measurable, ← ENNReal.tsum_mul_right]
  · congr 1
    funext n
    exact hX.measure_inter_restart (determined_visitAt j r n) (fun ω hω => hω.1)
      fun μ' hμ' => hμ'.measure_exists_visitAt_one
  · intro n m hnm
    exact (visitAt_disjoint hnm).mono Set.inter_subset_left Set.inter_subset_left
  · exact fun n => (measurableSet_visitAt hX.measurable j r n).inter
      (measurableSet_exists_visitAt (hY n) j 1)

/-- `P(τ_r < ∞) = P(τ₀ < ∞) f_j ^ r`. -/
theorem IsMarkovChain.measure_exists_visitAt_eq (hX : IsMarkovChain μ X ν P) (j : I) (r : ℕ) :
    μ {ω | ∃ n, ω ∈ visitAt X j r n} =
      μ {ω | ∃ n, ω ∈ visitAt X j 0 n} * P.returnProb j ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [hX.measure_exists_visitAt_succ, ih, pow_succ, mul_assoc]

/-- For a chain started at `j`, `τ₀ = 0` almost surely. -/
theorem IsMarkovChain.measure_exists_visitAt_zero_pure {j : I}
    (hX : IsMarkovChain μ X (PMF.pure j) P) : μ {ω | ∃ n, ω ∈ visitAt X j 0 n} = 1 := by
  have := hX.isProbabilityMeasure
  refine le_antisymm prob_le_one ?_
  rw [← hX.measure_X_zero_pure]
  exact measure_mono fun ω h => ⟨0, mem_visitAt_zero_zero h⟩

/-- **Multiple returns.** For a chain started at `j`, `P_j(at least r returns) = f_j ^ r`;
here "at least `r` returns at times `≥ 1`" is `τ_r < ∞`. -/
theorem IsMarkovChain.measure_exists_visitAt_pure {j : I}
    (hX : IsMarkovChain μ X (PMF.pure j) P) (r : ℕ) :
    μ {ω | ∃ n, ω ∈ visitAt X j r n} = P.returnProb j ^ r := by
  rw [hX.measure_exists_visitAt_eq, hX.measure_exists_visitAt_zero_pure, one_mul]

/-- **Multiple returns**, counting form: for a chain started at `j`,
`P_j(V_j(n) > r for some n) = f_j ^ r` (`V_j(n)` counts visits at times `0, …, n - 1`, and
the visit at time `0` is not a return). -/
theorem IsMarkovChain.measure_lt_visits_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P)
    (r : ℕ) : μ {ω | ∃ n, r < visits X j n ω} = P.returnProb j ^ r := by
  rw [← hX.measure_exists_visitAt_pure r]
  congr 1
  ext ω
  exact (exists_visitAt_iff r).symm

/-! ### Infinitely many visits -/

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem frequently_iff_forall_exists_visitAt (j : I) (ω : Ω) :
    (∃ᶠ n in atTop, X n ω = j) ↔ ∀ r, ∃ n, ω ∈ visitAt X j r n := by
  rw [Filter.frequently_atTop]
  constructor
  · intro h r
    rw [exists_visitAt_iff]
    induction r with
    | zero =>
      obtain ⟨b, -, hb⟩ := h 0
      exact ⟨b + 1, by rw [visits_succ_of_eq hb]; omega⟩
    | succ r ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨b, hb, hbj⟩ := h n
      have := visits_mono (X := X) (j := j) (ω := ω) hb
      exact ⟨b + 1, by rw [visits_succ_of_eq hbj]; omega⟩
  · intro h a
    obtain ⟨n, hn1, hn2⟩ := h (visits X j a ω)
    refine ⟨n, ?_, hn1⟩
    by_contra hlt
    have := visits_lt_of_eq hn1 (not_le.1 hlt)
    omega

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem setOf_frequently_eq (j : I) :
    {ω | ∃ᶠ n in atTop, X n ω = j} = ⋂ r, {ω | ∃ n, ω ∈ visitAt X j r n} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact frequently_iff_forall_exists_visitAt j ω

theorem measurableSet_frequently (hm : ∀ n, Measurable (X n)) (j : I) :
    MeasurableSet {ω | ∃ᶠ n in atTop, X n ω = j} := by
  rw [setOf_frequently_eq]
  exact .iInter fun r => measurableSet_exists_visitAt hm j r

/-- If `j` is recurrent and `τ₀ < ∞` a.s., then `j` is visited infinitely often a.s. -/
theorem IsMarkovChain.measure_frequently_of_recurrent (hX : IsMarkovChain μ X ν P) {j : I}
    (hj : P.IsRecurrent j) (h0 : μ {ω | ∃ n, ω ∈ visitAt X j 0 n} = 1) :
    μ {ω | ∃ᶠ n in atTop, X n ω = j} = 1 := by
  have := hX.isProbabilityMeasure
  rw [← prob_compl_eq_zero_iff (measurableSet_frequently hX.measurable j),
    setOf_frequently_eq, Set.compl_iInter]
  refine measure_iUnion_null fun r => ?_
  rw [prob_compl_eq_zero_iff (measurableSet_exists_visitAt hX.measurable j r),
    hX.measure_exists_visitAt_eq, h0, hj, one_pow, one_mul]

/-- If `j` is transient, it is visited only finitely often a.s. (for any initial law). -/
theorem IsMarkovChain.measure_frequently_of_not_recurrent (hX : IsMarkovChain μ X ν P) {j : I}
    (hj : ¬ P.IsRecurrent j) : μ {ω | ∃ᶠ n in atTop, X n ω = j} = 0 := by
  have := hX.isProbabilityMeasure
  have hf : P.returnProb j < 1 := lt_of_le_of_ne (P.returnProb_le_one j) hj
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hf)
    fun r => ?_) bot_le
  rw [setOf_frequently_eq]
  calc μ (⋂ r, {ω | ∃ n, ω ∈ visitAt X j r n}) ≤ μ {ω | ∃ n, ω ∈ visitAt X j r n} :=
        measure_mono (Set.iInter_subset _ r)
    _ = μ {ω | ∃ n, ω ∈ visitAt X j 0 n} * P.returnProb j ^ r := hX.measure_exists_visitAt_eq j r
    _ ≤ 1 * P.returnProb j ^ r := by gcongr; exact prob_le_one
    _ = P.returnProb j ^ r := one_mul _

/-- For a chain started at `j`: `P_j(Xₙ = j i.o.) = 1` if `j` is recurrent. -/
theorem IsMarkovChain.measure_frequently_pure_of_recurrent {j : I}
    (hX : IsMarkovChain μ X (PMF.pure j) P) (hj : P.IsRecurrent j) :
    μ {ω | ∃ᶠ n in atTop, X n ω = j} = 1 :=
  hX.measure_frequently_of_recurrent hj hX.measure_exists_visitAt_zero_pure

/-- Recurrence in path form (HLMS Appendix A): for a chain started at `j`, `j` is recurrent iff
`P_j(Xₙ = j for infinitely many n) = 1`. -/
theorem IsMarkovChain.isRecurrent_iff_measure_frequently {j : I}
    (hX : IsMarkovChain μ X (PMF.pure j) P) :
    P.IsRecurrent j ↔ μ {ω | ∃ᶠ n in atTop, X n ω = j} = 1 := by
  refine ⟨hX.measure_frequently_pure_of_recurrent, fun h => ?_⟩
  by_contra hj
  rw [hX.measure_frequently_of_not_recurrent hj] at h
  exact zero_ne_one h

/-! ### The recurrence criterion -/

/-- For a chain started at `j`: `∑ₙ p^(n)_{jj} = ∑_r f_j ^ r` (expected number of visits). -/
theorem IsMarkovChain.tsum_step_eq_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P) :
    ∑' n, P.step n j j = ∑' r : ℕ, P.returnProb j ^ r := by
  have h1 : ∀ n, P.step n j j = ∑' r, μ (visitAt X j r n) := by
    intro n
    have e : {ω | X n ω = j} = ⋃ r, visitAt X j r n := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, visitAt]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [← tsum_pure_mul j (fun i => P.step n i j), ← hX.measure_X, e,
      measure_iUnion (fun r s h => visitAt_disjoint_index h)
        (fun r => measurableSet_visitAt hX.measurable j r n)]
  simp_rw [h1]
  rw [tsum_comm]
  congr 1
  funext r
  rw [← measure_exists_visitAt hX.measurable, hX.measure_exists_visitAt_pure]

namespace TransMatrix

/-- `∑ₙ p^(n)_{jj} = ∑_r f_j ^ r`. -/
theorem tsum_step_eq_tsum_pow (P : TransMatrix I) (j : I) :
    ∑' n, P.step n j j = ∑' r : ℕ, P.returnProb j ^ r :=
  (isMarkovChain_pathMeasure (PMF.pure j) P).tsum_step_eq_pure

/-- `∑ₙ p^(n)_{jj} = (1 - f_j)⁻¹` in `ℝ≥0∞`. -/
theorem tsum_step_eq_inv (P : TransMatrix I) (j : I) :
    ∑' n, P.step n j j = (1 - P.returnProb j)⁻¹ := by
  rw [tsum_step_eq_tsum_pow, ENNReal.tsum_geometric]

/-- **Recurrence criterion** (Norris, Theorem 1.5.3): `j` is recurrent iff
`∑ₙ p^(n)_{jj} = ∞`. -/
theorem isRecurrent_iff_tsum_step (P : TransMatrix I) (j : I) :
    P.IsRecurrent j ↔ ∑' n, P.step n j j = ∞ := by
  rw [tsum_step_eq_inv, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, IsRecurrent]
  exact ⟨fun h => h.ge, fun h => le_antisymm (P.returnProb_le_one j) h⟩

end TransMatrix

end Agafonov.Markov
