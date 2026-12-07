module
public import Agafonov.CountableMarkov.Recurrence
@[expose] public section

/-!
# Excursions of a Markov chain on a countable state space

The excursion structure of `Markov(ν, P)` chains on a countable state space (Norris, *Markov
Chains*, §1.5 and §1.10):
* `IsMarkovChain.measure_visitTimes` / `measure_visitTime_gaps` (gaps between visits are
  independent with law `f^(·)_{jj}`), `IsMarkovChain.measure_excursions` (excursion words, with
  law `TransMatrix.excursionProb`), `IsMarkovChain.measure_excursions_pure`;
* `TransMatrix.isRecurrent_of_irreducible` (class property),
  `IsMarkovChain.measure_frequently_of_irreducible` (Norris 1.5.7);
* `IsMarkovChain.lintegral_returnTime` (`E_j T_j = m_j`),
  `TransMatrix.irreducible_iff_forall_chain`.
-/

namespace Agafonov.Markov

universe u

open MeasureTheory Filter
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → I} {ν : PMF I}
  {P : TransMatrix I}

/-! ### Excursion factorisation: the gaps between visits -/

/-- For a chain started at `j`, the probability that the visit with index `1` is at time `a`
is `f^(a)_{jj}`. -/
theorem IsMarkovChain.measure_visitAt_one_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P)
    (a : ℕ) : μ (visitAt X j 1 a) = P.firstPassage j a j := by
  rw [← hX.measure_X0_inter_pure, ← hX.measure_hitsAt_pure j a,
    ← hX.measure_X0_inter_pure (hitsAt X j a)]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, (visitAt_one_iff_hitsAt h0 _).1 h1⟩,
    fun ⟨h0, h1⟩ => ⟨h0, (visitAt_one_iff_hitsAt h0 _).2 h1⟩⟩

/-- **Excursion factorisation, gap form.** The probability that `τ₀ = h` and that the first `r`
gaps `τ_{k+1} - τ_k` are `a₀, …, a_{r-1}` is `P(τ₀ = h) ∏_k f^(a_k)_{jj}`. -/
theorem IsMarkovChain.measure_visitTimes (hX : IsMarkovChain μ X ν P) (j : I) (h : ℕ)
    (a : ℕ → ℕ) (r : ℕ) :
    μ {ω | ∀ k ≤ r, ω ∈ visitAt X j k (h + ∑ l ∈ Finset.range k, a l)} =
      μ (visitAt X j 0 h) * ∏ l ∈ Finset.range r, P.firstPassage j (a l) j := by
  induction r with
  | zero =>
    rw [Finset.prod_range_zero, mul_one]
    congr 1
    ext ω
    simp
  | succ r ih =>
    set n := h + ∑ l ∈ Finset.range r, a l with hn
    set E := {ω | ∀ k ≤ r, ω ∈ visitAt X j k (h + ∑ l ∈ Finset.range k, a l)} with hEdef
    have hEn : E ⊆ visitAt X j r n := fun ω hω => hω r le_rfl
    have hE : Determined X n E := by
      intro ω ω' hω hω' k hk
      refine determined_visitAt j k _ ω ω' (fun i hi => hω i (hi.trans ?_)) (hω' k hk)
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hk)) h
    have hsum : h + ∑ l ∈ Finset.range (r + 1), a l = a r + n := by
      rw [Finset.sum_range_succ, hn]; ring
    have e : {ω | ∀ k ≤ r + 1, ω ∈ visitAt X j k (h + ∑ l ∈ Finset.range k, a l)} =
        E ∩ visitAt (fun m => X (m + n)) j 1 (a r) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro hω
        have hE' : ω ∈ E := fun k hk => hω k (by omega)
        refine ⟨hE', ?_⟩
        have := hω (r + 1) le_rfl
        rw [hsum] at this
        exact (visitAt_shift (hEn hE') 1 (a r)).1 this
      · rintro ⟨hE', h1⟩ k hk
        rcases Nat.lt_or_ge k (r + 1) with hk' | hk'
        · exact hE' k (by omega)
        · obtain rfl : k = r + 1 := by omega
          rw [hsum]
          exact (visitAt_shift (hEn hE') 1 (a r)).2 h1
    rw [e, hX.measure_inter_restart hE (fun ω hω => (hEn hω).1)
      (c := P.firstPassage j (a r) j) fun μ' hμ' => hμ'.measure_visitAt_one_pure (a r), ih,
      Finset.prod_range_succ, mul_assoc]

/-- **Excursion factorisation for a chain started at `j`**: the first `r` excursion lengths
`τ_{k+1} - τ_k` have joint law `∏_k f^(a_k)_{jj}` (i.i.d. with law `f^(·)_{jj}`). -/
theorem IsMarkovChain.measure_visitTimes_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P)
    (a : ℕ → ℕ) (r : ℕ) :
    μ {ω | ∀ k ≤ r, ω ∈ visitAt X j k (∑ l ∈ Finset.range k, a l)} =
      ∏ l ∈ Finset.range r, P.firstPassage j (a l) j := by
  have := hX.measure_visitTimes j 0 a r
  simp only [zero_add] at this
  rw [this]
  have h0 : μ (visitAt X j 0 0) = 1 := by
    rw [← hX.measure_X_zero_pure]
    congr 1
    ext ω
    exact ⟨fun h => h.1, mem_visitAt_zero_zero⟩
  rw [h0, one_mul]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
/-- The gap event in terms of the visit times `τ_k ∈ ℕ∞`. -/
theorem visitTimes_iff (j : I) (h : ℕ) (a : ℕ → ℕ) (r : ℕ) (ω : Ω) :
    (∀ k ≤ r, ω ∈ visitAt X j k (h + ∑ l ∈ Finset.range k, a l)) ↔
      visitTime X j 0 ω = h ∧ ∀ k < r, visitTime X j (k + 1) ω = visitTime X j k ω + a k := by
  simp_rw [← visitTime_eq_coe_iff]
  constructor
  · intro H
    refine ⟨by simpa using H 0 (Nat.zero_le _), fun k hk => ?_⟩
    rw [H (k + 1) hk, H k hk.le, Finset.sum_range_succ]
    push_cast
    ring
  · rintro ⟨H0, H⟩ k hk
    induction k with
    | zero => simpa using H0
    | succ k ih =>
      rw [H k (by omega), ih (by omega), Finset.sum_range_succ]
      push_cast
      ring

/-- **Excursion factorisation, visit-time form.**
`P(τ₀ = h, τ_{k+1} = τ_k + a_k for k < r) = P(τ₀ = h) ∏_{k<r} f^(a_k)_{jj}`. -/
theorem IsMarkovChain.measure_visitTime_gaps (hX : IsMarkovChain μ X ν P) (j : I) (h : ℕ)
    (a : ℕ → ℕ) (r : ℕ) :
    μ {ω | visitTime X j 0 ω = h ∧
        ∀ k < r, visitTime X j (k + 1) ω = visitTime X j k ω + a k} =
      μ {ω | visitTime X j 0 ω = h} * ∏ l ∈ Finset.range r, P.firstPassage j (a l) j := by
  have e1 : {ω | visitTime X j 0 ω = h ∧
      ∀ k < r, visitTime X j (k + 1) ω = visitTime X j k ω + a k} =
      {ω | ∀ k ≤ r, ω ∈ visitAt X j k (h + ∑ l ∈ Finset.range k, a l)} := by
    ext ω
    exact (visitTimes_iff j h a r ω).symm
  have e2 : {ω | visitTime X j 0 ω = h} = visitAt X j 0 h := by
    ext ω
    exact visitTime_eq_coe_iff
  rw [e1, e2, hX.measure_visitTimes]

/-! ### Excursion factorisation: excursion words -/

/-- The word `[Xₙ, X_{n+1}, …, X_{n+a}]`. -/
def pathWord (X : ℕ → Ω → I) (n a : ℕ) (ω : Ω) : List I :=
  List.ofFn fun l : Fin (a + 1) => X (l + n) ω

/-- The excursion with index `k` (from `τ_k` to `τ_{k+1}`, both ends included) exists and its
word `[X_{τ_k}, …, X_{τ_{k+1}}]` lies in `W`. -/
def excursionIn (X : ℕ → Ω → I) (j : I) (k : ℕ) (W : Set (List I)) : Set Ω :=
  {ω | ∃ n a, ω ∈ visitAt X j k n ∧ ω ∈ visitAt X j (k + 1) (a + n) ∧ pathWord X n a ω ∈ W}

open Classical in
/-- The probability, computed from `P`, that the first excursion from `j` returns to `j` and
has its word in `W`: the sum over excursion words `j = x₀, x₁, …, x_a = j` (with `a ≥ 1` and
no interior `j`) in `W` of `∏ p_{x_l x_{l+1}}`. -/
noncomputable def TransMatrix.excursionProb (P : TransMatrix I) (j : I) (W : Set (List I)) :
    ℝ≥0∞ :=
  ∑' a : ℕ, ∑' x : Fin (a + 1) → I,
    if 1 ≤ a ∧ x 0 = j ∧ x (Fin.last a) = j ∧
        (∀ l : Fin (a + 1), 0 < (l : ℕ) → (l : ℕ) < a → x l ≠ j) ∧ List.ofFn x ∈ W then
      ∏ l : Fin a, P (x l.castSucc) (x l.succ)
    else 0

/-- The law of `(X₀, …, Xₙ)`: `P((X₀, …, Xₙ) ∈ S) = ∑_{x ∈ S} ν(x₀) ∏ p_{x_k x_{k+1}}`. -/
theorem IsMarkovChain.measure_path_mem (hX : IsMarkovChain μ X ν P) (n : ℕ)
    (S : Set (Fin (n + 1) → I)) :
    μ {ω | (fun k : Fin (n + 1) => X k ω) ∈ S} =
      ∑' x : Fin (n + 1) → I,
        S.indicator (fun x => ν (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)) x := by
  have hS : Determined X n {ω | (fun k : Fin (n + 1) => X k ω) ∈ S} := by
    intro ω ω' h hω
    have : (fun k : Fin (n + 1) => X k ω') = fun k : Fin (n + 1) => X k ω :=
      funext fun k => (h k (Nat.lt_succ_iff.1 k.isLt)).symm
    show (fun k : Fin (n + 1) => X k ω') ∈ S
    rw [this]
    exact hω
  rw [measure_eq_tsum_cyl hX.measurable n (hS.measurableSet hX.measurable)]
  congr 1
  funext x
  have hcx : ∀ ω ∈ cyl X n x, (fun k : Fin (n + 1) => X k ω) = x := fun ω hω => funext hω
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, ← hX.measure_cyl]
    congr 1
    refine Set.inter_eq_right.2 fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, hcx ω hω]
    exact hx
  · rw [Set.indicator_of_notMem hx]
    convert measure_empty (μ := μ)
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    rw [hcx ω h2] at h1
    exact hx h1

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem pathWord_congr {n a : ℕ} {ω ω' : Ω} (h : ∀ k ≤ a + n, X k ω = X k ω') :
    pathWord X n a ω = pathWord X n a ω' := by
  simp only [pathWord]
  congr 1
  funext l
  exact h _ (by omega)

/-- For a chain started at `j`, `P_j(first excursion has word in W) = excursionProb P j W`. -/
theorem IsMarkovChain.measure_excursionIn_zero_pure {j : I}
    (hX : IsMarkovChain μ X (PMF.pure j) P) (W : Set (List I)) :
    μ (excursionIn X j 0 W) = P.excursionProb j W := by
  classical
  let S : (a : ℕ) → Set (Fin (a + 1) → I) := fun a => {x | 1 ≤ a ∧ x 0 = j ∧
    x (Fin.last a) = j ∧ (∀ l : Fin (a + 1), 0 < (l : ℕ) → (l : ℕ) < a → x l ≠ j) ∧
    List.ofFn x ∈ W}
  have e : {ω | X 0 ω = j} ∩ excursionIn X j 0 W =
      ⋃ a, {ω | (fun k : Fin (a + 1) => X k ω) ∈ S a} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, excursionIn, S]
    constructor
    · rintro ⟨h0, n, a, hn, ha, hw⟩
      obtain rfl : n = 0 := visitAt_unique hn (mem_visitAt_zero_zero h0)
      have hh := (visitAt_one_iff_hitsAt h0 a).1 ha
      refine ⟨a, hh.1, h0, hh.2.2, fun l hl1 hl2 => hh.2.1 l hl1 hl2, hw⟩
    · rintro ⟨a, h1, h0, ha, hl, hw⟩
      refine ⟨h0, 0, a, mem_visitAt_zero_zero h0, ?_, hw⟩
      refine (visitAt_one_iff_hitsAt h0 a).2 ⟨h1, fun l hl1 hl2 => ?_, by simpa using ha⟩
      exact hl ⟨l, by omega⟩ hl1 hl2
  have hdisj : Pairwise (Function.onFun Disjoint
      fun a => {ω | (fun k : Fin (a + 1) => X k ω) ∈ S a}) := by
    intro a b hab
    refine Set.disjoint_left.2 ?_
    rintro ω ⟨ha1, ha0, ha, hal, -⟩ ⟨hb1, hb0, hb, hbl, -⟩
    simp only [Fin.val_last] at ha hb
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact hbl ⟨a, by omega⟩ (by simp; omega) (by simpa using h) ha
    · exact hal ⟨b, by omega⟩ (by simp; omega) (by simpa using h) hb
  have hmeas : ∀ a, MeasurableSet {ω | (fun k : Fin (a + 1) => X k ω) ∈ S a} := fun a =>
    (Measurable.of_eval (f := fun ω (k : Fin (a + 1)) => X k ω) fun k => hX.measurable k)
      (S a).to_countable.measurableSet
  rw [← hX.measure_X0_inter_pure, e, measure_iUnion hdisj hmeas, TransMatrix.excursionProb]
  congr 1
  funext a
  rw [hX.measure_path_mem]
  congr 1
  funext x
  by_cases hx : x ∈ S a
  · rw [Set.indicator_of_mem hx]
    split_ifs with hc
    · rw [hc.2.1, PMF.pure_apply, ite_eq_left rfl, one_mul]
    · exact absurd hx hc
  · rw [Set.indicator_of_notMem hx]
    split_ifs with hc
    · exact absurd hc hx
    · rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
/-- The word of an excursion starting at `τ_r = n` is the word of the first excursion of the
restarted chain `k ↦ X (k + n)`. -/
theorem excursionIn_shift {j : I} {r n : ℕ} {ω : Ω} (hn : ω ∈ visitAt X j r n)
    (W : Set (List I)) :
    ω ∈ excursionIn X j r W ↔ ω ∈ excursionIn (fun k => X (k + n)) j 0 W := by
  have hY0 : ω ∈ visitAt (fun k => X (k + n)) j 0 0 :=
    mem_visitAt_zero_zero (X := fun k => X (k + n)) (by simpa using hn.1)
  constructor
  · rintro ⟨n', a, hn', ha, hw⟩
    obtain rfl := visitAt_unique hn hn'
    exact ⟨0, a, hY0, (visitAt_shift hn 1 a).1 ha, hw⟩
  · rintro ⟨n', a, hn', ha, hw⟩
    obtain rfl := visitAt_unique hY0 hn'
    exact ⟨n, a, hn, (visitAt_shift hn 1 a).2 ha, hw⟩

theorem measurableSet_excursionIn (hm : ∀ n, Measurable (X n)) (j : I) (k : ℕ)
    (W : Set (List I)) : MeasurableSet (excursionIn X j k W) := by
  have : excursionIn X j k W = ⋃ n, ⋃ a, visitAt X j k n ∩ visitAt X j (k + 1) (a + n) ∩
      {ω | pathWord X n a ω ∈ W} := by
    ext ω
    simp [excursionIn, and_assoc]
  rw [this]
  refine .iUnion fun n => .iUnion fun a => ?_
  refine ((measurableSet_visitAt hm j k n).inter (measurableSet_visitAt hm j (k + 1) _)).inter ?_
  have hd : Determined X (a + n) {ω | pathWord X n a ω ∈ W} := fun ω ω' h hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← pathWord_congr h]
    exact hω
  exact hd.measurableSet hm

/-- **Excursion factorisation, word form.** Fix `τ₀ = h` and sets of words `W₀, W₁, …`. The
probability that `τ₀ = h` and that for each `k < r` the excursion with index `k` exists with
word in `W_k` is `P(τ₀ = h) ∏_{k<r} excursionProb P j W_k`. Taking `W_k` to be the words of a
given length gives the gap form; taking `W_k` to be the words with a given number of visits to
`i` gives the renewal–reward form. -/
theorem IsMarkovChain.measure_excursions (hX : IsMarkovChain μ X ν P) (j : I) (h : ℕ)
    (W : ℕ → Set (List I)) (r : ℕ) :
    μ (visitAt X j 0 h ∩ {ω | ∀ k < r, ω ∈ excursionIn X j k (W k)}) =
      μ (visitAt X j 0 h) * ∏ k ∈ Finset.range r, P.excursionProb j (W k) := by
  induction r with
  | zero =>
    rw [Finset.prod_range_zero, mul_one]
    congr 1
    ext ω
    simp
  | succ r ih =>
    set E := visitAt X j 0 h ∩ {ω | ∀ k < r, ω ∈ excursionIn X j k (W k)} with hEdef
    have hEr : ∀ ω ∈ E, ∃ n, ω ∈ visitAt X j r n := by
      rintro ω ⟨h0, hk⟩
      rcases r with _ | r
      · exact ⟨h, h0⟩
      · obtain ⟨n, a, -, ha, -⟩ := hk r (by omega)
        exact ⟨a + n, ha⟩
    have hdet : ∀ n, Determined X n (E ∩ visitAt X j r n) := by
      intro n ω ω' hωω' ⟨⟨h0, hk⟩, hn⟩
      have hn' := determined_visitAt j r n ω ω' hωω' hn
      refine ⟨⟨determined_visitAt j 0 h ω ω'
        (fun i hi => hωω' i (hi.trans (visitAt_le hn h0 (Nat.zero_le r)))) h0,
        fun k hk' => ?_⟩, hn'⟩
      obtain ⟨m, a, hm, ha, hw⟩ := hk k hk'
      have hle : a + m ≤ n := visitAt_le hn ha (by omega)
      refine ⟨m, a, determined_visitAt j k m ω ω' (fun i hi => hωω' i (by omega)) hm,
        determined_visitAt j (k + 1) (a + m) ω ω' (fun i hi => hωω' i (by omega)) ha, ?_⟩
      rw [← pathWord_congr fun i hi => hωω' i (by omega)]
      exact hw
    have e : visitAt X j 0 h ∩ {ω | ∀ k < r + 1, ω ∈ excursionIn X j k (W k)} =
        ⋃ n, (E ∩ visitAt X j r n) ∩ excursionIn (fun k => X (k + n)) j 0 (W r) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, hEdef]
      constructor
      · rintro ⟨h0, hk⟩
        have hE : ω ∈ E := ⟨h0, fun k hk' => hk k (by omega)⟩
        obtain ⟨n, hn⟩ := hEr ω hE
        exact ⟨n, ⟨⟨h0, fun k hk' => hk k (by omega)⟩, hn⟩,
          (excursionIn_shift hn (W r)).1 (hk r (by omega))⟩
      · rintro ⟨n, ⟨⟨h0, hk⟩, hn⟩, hw⟩
        refine ⟨h0, fun k hk' => ?_⟩
        rcases Nat.lt_or_ge k r with hkr | hkr
        · exact hk k hkr
        · obtain rfl : k = r := by omega
          exact (excursionIn_shift hn (W k)).2 hw
    have hEm : MeasurableSet E :=
      (measurableSet_visitAt hX.measurable j 0 h).inter (by
        have : {ω | ∀ k < r, ω ∈ excursionIn X j k (W k)} =
            ⋂ k ∈ Finset.range r, excursionIn X j k (W k) := by
          ext ω; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun k _ =>
          measurableSet_excursionIn hX.measurable j k (W k))
    have hE_sum : μ E = ∑' n, μ (E ∩ visitAt X j r n) := by
      rw [← measure_iUnion (fun n m hnm => (visitAt_disjoint hnm).mono
        Set.inter_subset_right Set.inter_subset_right)
        fun n => hEm.inter (measurableSet_visitAt hX.measurable j r n)]
      congr 1
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hω => (hEr ω hω).imp fun n hn => ⟨hω, hn⟩, fun ⟨_, hω, _⟩ => hω⟩
    rw [e, measure_iUnion, Finset.prod_range_succ, ← mul_assoc, ← ih, hE_sum,
      ← ENNReal.tsum_mul_right]
    · congr 1
      funext n
      exact hX.measure_inter_restart (hdet n) (fun ω hω => hω.2.1)
        fun μ' hμ' => hμ'.measure_excursionIn_zero_pure (W r)
    · intro n m hnm
      exact (visitAt_disjoint hnm).mono (Set.inter_subset_left.trans Set.inter_subset_right)
        (Set.inter_subset_left.trans Set.inter_subset_right)
    · exact fun n => (hEm.inter (measurableSet_visitAt hX.measurable j r n)).inter
        (measurableSet_excursionIn (fun k => hX.measurable (k + n)) j 0 (W r))

/-- **Excursion factorisation for a chain started at `j`:** the first `r` excursions are
independent with common law `excursionProb P j`. -/
theorem IsMarkovChain.measure_excursions_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P)
    (W : ℕ → Set (List I)) (r : ℕ) :
    μ {ω | ∀ k < r, ω ∈ excursionIn X j k (W k)} =
      ∏ k ∈ Finset.range r, P.excursionProb j (W k) := by
  have h0 : visitAt X j 0 0 = {ω | X 0 ω = j} := by
    ext ω
    exact ⟨fun h => h.1, mem_visitAt_zero_zero⟩
  have := hX.measure_excursions j 0 W r
  rwa [h0, hX.measure_X0_inter_pure, hX.measure_X_zero_pure, one_mul] at this

/-- The excursion law, summed over all words, is the return probability. -/
theorem TransMatrix.excursionProb_univ (P : TransMatrix I) (j : I) :
    P.excursionProb j Set.univ = P.returnProb j := by
  have hX := isMarkovChain_pathMeasure (PMF.pure j) P
  rw [← hX.measure_excursionIn_zero_pure, ← hX.measure_exists_visitAt_one,
    ← hX.measure_X0_inter_pure, ← hX.measure_X0_inter_pure {ω | ∃ m, ω ∈ visitAt _ j 1 m}]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, excursionIn, Set.mem_univ, and_true]
  constructor
  · rintro ⟨h0, n, a, hn, ha⟩
    obtain rfl : n = 0 := visitAt_unique hn (mem_visitAt_zero_zero h0)
    exact ⟨h0, a, ha⟩
  · rintro ⟨h0, a, ha⟩
    exact ⟨h0, 0, a, mem_visitAt_zero_zero h0, ha⟩

/-- The excursion law of the words of length `a + 1` is `f^(a)_{jj}`. -/
theorem TransMatrix.excursionProb_length (P : TransMatrix I) (j : I) (a : ℕ) :
    P.excursionProb j {w | w.length = a + 1} = P.firstPassage j a j := by
  have hX := isMarkovChain_pathMeasure (PMF.pure j) P
  rw [← hX.measure_excursionIn_zero_pure, ← hX.measure_visitAt_one_pure,
    ← hX.measure_X0_inter_pure, ← hX.measure_X0_inter_pure (visitAt _ j 1 a)]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, excursionIn, pathWord, List.length_ofFn]
  constructor
  · rintro ⟨h0, n, b, hn, hb, hl⟩
    obtain rfl : n = 0 := visitAt_unique hn (mem_visitAt_zero_zero h0)
    obtain rfl : b = a := by omega
    exact ⟨h0, hb⟩
  · rintro ⟨h0, ha⟩
    exact ⟨h0, 0, a, mem_visitAt_zero_zero h0, ha, rfl⟩

/-! ### Chapman–Kolmogorov and the class property -/

namespace TransMatrix

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem stepLaw_add (P : TransMatrix I) (m n : ℕ) (i : I) :
    P.stepLaw (m + n) i = (P.stepLaw m i).bind (P.stepLaw n) := by
  induction n with
  | zero => exact (PMF.bind_pure _).symm
  | succ n ih =>
    show P.stepLaw (m + n + 1) i = _
    rw [stepLaw, ih, PMF.bind_bind]
    rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
/-- Chapman–Kolmogorov: `p^(m+n)_{ik} = ∑_l p^(m)_{il} p^(n)_{lk}`. -/
theorem step_add (P : TransMatrix I) (m n : ℕ) (i k : I) :
    P.step (m + n) i k = ∑' l, P.step m i l * P.step n l k := by
  rw [step, stepLaw_add, PMF.bind_apply]
  rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem step_mul_le (P : TransMatrix I) (a n b : ℕ) (i j : I) :
    P.step a j i * P.step n i i * P.step b i j ≤ P.step (a + n + b) j j := by
  calc P.step a j i * P.step n i i * P.step b i j
      ≤ P.step (a + n) j i * P.step b i j := by
        gcongr
        rw [step_add]
        exact le_tsum (fun l => P.step a j l * P.step n l i) i
    _ ≤ P.step (a + n + b) j j := by
        rw [P.step_add (a + n) b]
        exact le_tsum (fun l => P.step (a + n) j l * P.step b l j) i

/-- **Class property** (HLMS Proposition A.1): in an irreducible chain, if one state is
recurrent then every state is. -/
theorem isRecurrent_of_irreducible (hP : P.Irreducible) {i : I} (hi : P.IsRecurrent i)
    (j : I) : P.IsRecurrent j := by
  rw [isRecurrent_iff_tsum_step] at hi ⊢
  obtain ⟨a, ha⟩ := hP j i
  obtain ⟨b, hb⟩ := hP i j
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = P.step a j i * P.step b i j * ∑' n, P.step n i i := by
        rw [hi, ENNReal.mul_top (mul_ne_zero ha hb)]
    _ = ∑' n, P.step a j i * P.step b i j * P.step n i i := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, P.step (a + n + b) j j := tsum_le_tsum fun n => by
        calc P.step a j i * P.step b i j * P.step n i i
            = P.step a j i * P.step n i i * P.step b i j := by ring
          _ ≤ _ := P.step_mul_le a n b i j
    _ ≤ ∑' n, P.step n j j :=
        tsum_comp_le_tsum_of_injective (f := fun n : ℕ => a + n + b)
          (fun x y h => by have : a + x + b = a + y + b := h; omega) (fun n => P.step n j j)

end TransMatrix

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
/-- If `∑ p_k = 1`, all `h_k ≤ 1` and `∑ p_k h_k ≥ 1`, then `h_i = 1` whenever `p_i ≠ 0`. -/
theorem eq_one_of_one_le_tsum_mul {p h : I → ℝ≥0∞} (hp : ∑' k, p k = 1) (hh : ∀ k, h k ≤ 1)
    (hs : 1 ≤ ∑' k, p k * h k) {i : I} (hi : p i ≠ 0) : h i = 1 := by
  classical
  by_contra hne
  have hlt : h i < 1 := lt_of_le_of_ne (hh i) hne
  have hp' : p i + ∑' k, ite (k = i) 0 (p k) = 1 := by
    rw [← tsum_eq_add_tsum_ite i]; exact hp
  have hrest_top : ∑' k, ite (k = i) 0 (p k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hp' ▸ le_add_self)
  have hpi_top : p i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hp' ▸ le_self_add)
  have hrest : ∑' k, ite (k = i) 0 (p k * h k) ≤ ∑' k, ite (k = i) 0 (p k) :=
    tsum_le_tsum fun k => by
      split_ifs
      · exact le_rfl
      · calc p k * h k ≤ p k * 1 := by gcongr; exact hh k
          _ = p k := mul_one _
  have : ∑' k, p k * h k < 1 := by
    rw [tsum_eq_add_tsum_ite i, ← hp']
    refine ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hrest_top hrest) ?_ hrest
    calc p i * h i < p i * 1 := ENNReal.mul_lt_mul_right hi hpi_top hlt
      _ = p i := mul_one _
  exact absurd hs (not_le.2 this)

/-- In an irreducible recurrent chain, `h_{ij} = P_i(T_j < ∞) = 1` for all `i`. -/
theorem TransMatrix.hitProb_eq_one (hP : P.Irreducible) {j : I} (hj : P.IsRecurrent j)
    (i : I) : P.hitProb j i = 1 := by
  obtain ⟨m, hm⟩ := hP j i
  have hX := isMarkovChain_pathMeasure (PMF.pure j) P
  set μ₀ := pathMeasure (PMF.pure j) P
  set B : Set (ℕ → I) := {ω | ∃ n, 1 ≤ n ∧ ω (n + m) = j}
  have hB : MeasurableSet B := measurableSet_hit (X := fun n (ω : ℕ → I) => ω (n + m))
    (fun n => measurable_pi_apply _) j
  have hsub : {ω : ℕ → I | ∃ᶠ n in atTop, ω n = j} ⊆ B := by
    intro ω hω
    obtain ⟨b, hb, hbj⟩ := Filter.frequently_atTop.1 hω (m + 1)
    exact ⟨b - m, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hsum : μ₀ B = ∑' k, P.step m j k * P.hitProb j k := by
    rw [measure_eq_tsum_state hX.measurable m hB]
    congr 1
    funext k
    rw [Set.inter_comm, hX.measure_inter_restart (j := k) (fun ω ω' h hω => by
        simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← h m le_rfl]; exact hω) (fun ω hω => hω)
        (c := P.hitProb j k) fun μ' hμ' => hμ'.measure_hit_pure j, hX.measure_X,
      tsum_pure_mul j (fun i => P.step m i k)]
  have h1 : 1 ≤ ∑' k, P.step m j k * P.hitProb j k := by
    rw [← hsum, ← hX.measure_frequently_pure_of_recurrent hj]
    exact measure_mono hsub
  exact eq_one_of_one_le_tsum_mul (P.tsum_step m j) (P.hitProb_le_one j) h1 hm

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem exists_visitAt_zero_of_hit {j : I} {ω : Ω} (h : ∃ n, 1 ≤ n ∧ X n ω = j) :
    ∃ n, ω ∈ visitAt X j 0 n := by
  obtain ⟨n, -, hn⟩ := h
  exact (exists_visitAt_iff 0).2 ⟨n + 1, by rw [visits_succ_of_eq hn]; omega⟩

/-- **Norris, Theorem 1.5.7.** If `P` is irreducible and recurrent, then for every initial law,
`P(T_j < ∞) = 1` and `P(Xₙ = j for infinitely many n) = 1`. -/
theorem IsMarkovChain.measure_hit_eq_one_of_irreducible (hX : IsMarkovChain μ X ν P)
    (hP : P.Irreducible) {i : I} (hi : P.IsRecurrent i) (j : I) :
    μ {ω | ∃ n, 1 ≤ n ∧ X n ω = j} = 1 := by
  rw [hX.measure_hit]
  simp_rw [P.hitProb_eq_one hP (P.isRecurrent_of_irreducible hP hi j), mul_one]
  exact ν.tsum_coe

/-- **Norris, Theorem 1.5.7**, `τ₀` form: the chain hits `j` (at some time `≥ 0`) a.s. -/
theorem IsMarkovChain.measure_exists_eq_one_of_irreducible (hX : IsMarkovChain μ X ν P)
    (hP : P.Irreducible) {i : I} (hi : P.IsRecurrent i) (j : I) :
    μ {ω | ∃ n, X n ω = j} = 1 := by
  have := hX.isProbabilityMeasure
  refine le_antisymm prob_le_one ?_
  rw [← hX.measure_hit_eq_one_of_irreducible hP hi j]
  exact measure_mono fun ω ⟨n, _, hn⟩ => ⟨n, hn⟩

/-- **Norris, Theorem 1.5.7.** If `P` is irreducible and recurrent, then for every initial law
and every state `j`, `P(Xₙ = j for infinitely many n) = 1`. -/
theorem IsMarkovChain.measure_frequently_of_irreducible (hX : IsMarkovChain μ X ν P)
    (hP : P.Irreducible) {i : I} (hi : P.IsRecurrent i) (j : I) :
    μ {ω | ∃ᶠ n in atTop, X n ω = j} = 1 := by
  have := hX.isProbabilityMeasure
  refine hX.measure_frequently_of_recurrent (P.isRecurrent_of_irreducible hP hi j) ?_
  refine le_antisymm prob_le_one ?_
  rw [← hX.measure_hit_eq_one_of_irreducible hP hi j]
  exact measure_mono fun ω h => exists_visitAt_zero_of_hit h

/-! ### Chain-level forms of the mean return time and of irreducibility -/

/-- The first return time `T_j = inf {n ≥ 1 | Xₙ = j} ∈ [1, ∞]` (`∞` if there is none). -/
noncomputable def returnTime (X : ℕ → Ω → I) (j : I) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ X n ω = j), (n : ℝ≥0∞)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem returnTime_eq_of_mem {j : I} {n : ℕ} {ω : Ω} (h : ω ∈ hitsAt X j n) :
    returnTime X j ω = n := by
  refine le_antisymm (iInf₂_le n ⟨h.1, h.2.2⟩) (le_iInf₂ fun m hm => ?_)
  by_contra hlt
  have : m < n := by exact_mod_cast not_le.1 hlt
  exact h.2.1 m hm.1 this hm.2

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem returnTime_eq_top {j : I} {ω : Ω} (h : ¬ ∃ n, 1 ≤ n ∧ X n ω = j) :
    returnTime X j ω = ⊤ := by
  simp only [returnTime, iInf_eq_top]
  intro n hn
  exact absurd ⟨n, hn⟩ h

/-- **Mean return time** (HLMS Appendix A): for a chain started at `j`,
`E_j T_j = meanReturn P j`. -/
theorem IsMarkovChain.lintegral_returnTime {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P) :
    ∫⁻ ω, returnTime X j ω ∂μ = P.meanReturn j := by
  have := hX.isProbabilityMeasure
  set A := ⋃ n, hitsAt X j n with hAdef
  have hm : ∀ n, MeasurableSet (hitsAt X j n) := fun n =>
    (determined_hitsAt j n).measurableSet hX.measurable
  have hA : MeasurableSet A := .iUnion hm
  rw [← setLIntegral_univ, ← Set.union_compl_self A, lintegral_union hA.compl
      disjoint_compl_right, lintegral_iUnion hm fun n m h => hitsAt_disjoint j h]
  have h1 : ∀ n, ∫⁻ ω in hitsAt X j n, returnTime X j ω ∂μ =
      n * P.firstPassage j n j := by
    intro n
    rw [setLIntegral_congr_fun (hm n) (fun ω hω => returnTime_eq_of_mem hω), setLIntegral_const,
      hX.measure_hitsAt_pure]
  have h2 : ∫⁻ ω in Aᶜ, returnTime X j ω ∂μ = ∞ * (1 - P.returnProb j) := by
    rw [setLIntegral_congr_fun hA.compl (fun ω hω => returnTime_eq_top fun hex =>
        hω (by rw [hAdef, iUnion_hitsAt]; exact hex)), setLIntegral_const,
      prob_compl_eq_one_sub hA, hAdef,
      iUnion_hitsAt, hX.measure_return]
  simp_rw [h1, h2]
  rfl

/-- For a chain started at `i`: `j` is reachable from `i` (some `p^(n)_{ij} > 0`) iff
`P_i(Xₙ = j for some n) > 0`. -/
theorem IsMarkovChain.exists_step_ne_zero_iff {i j : I} (hX : IsMarkovChain μ X (PMF.pure i) P) :
    (∃ n, P.step n i j ≠ 0) ↔ 0 < μ {ω | ∃ n, X n ω = j} := by
  have hstep : ∀ n, μ {ω | X n ω = j} = P.step n i j := fun n => by
    rw [hX.measure_X, tsum_pure_mul i (fun k => P.step n k j)]
  have e : {ω | ∃ n, X n ω = j} = ⋃ n, {ω | X n ω = j} := by ext; simp
  rw [e, pos_iff_ne_zero]
  constructor
  · rintro ⟨n, hn⟩ h0
    rw [← hstep] at hn
    exact hn (measure_mono_null (Set.subset_iUnion (fun n => {ω | X n ω = j}) n) h0)
  · intro h
    by_contra hall
    push Not at hall
    exact h (measure_iUnion_null fun n => by rw [hstep]; exact hall n)

/-- **Irreducibility** (path form, HLMS Appendix A): `P` is irreducible iff every chain
started at any `i` hits any `j` with positive probability. -/
theorem TransMatrix.irreducible_iff_forall_chain {J : Type u} [MeasurableSpace J]
    [MeasurableSingletonClass J] [Countable J] (Q : TransMatrix J) :
    Q.Irreducible ↔ ∀ (i j : J) {Ω' : Type u} [MeasurableSpace Ω'] {μ' : Measure Ω'}
      {X' : ℕ → Ω' → J}, IsMarkovChain μ' X' (PMF.pure i) Q → 0 < μ' {ω | ∃ n, X' n ω = j} := by
  constructor
  · intro hQ i j Ω' _ μ' X' hX'
    exact hX'.exists_step_ne_zero_iff.1 (hQ i j)
  · intro h i j
    exact (isMarkovChain_pathMeasure (PMF.pure i) Q).exists_step_ne_zero_iff.2
      (h i j (isMarkovChain_pathMeasure (PMF.pure i) Q))

/-- **Irreducibility** via the canonical chains: `P` is irreducible iff
`P_i(Xₙ = j for some n) > 0` for all `i, j`, where `P_i = pathMeasure (δ_i) P`. -/
theorem TransMatrix.irreducible_iff_pathMeasure (P : TransMatrix I) :
    P.Irreducible ↔ ∀ i j, 0 < pathMeasure (PMF.pure i) P {ω | ∃ n, ω n = j} :=
  forall_congr' fun i => forall_congr' fun _ =>
    (isMarkovChain_pathMeasure (PMF.pure i) P).exists_step_ne_zero_iff

end Agafonov.Markov
