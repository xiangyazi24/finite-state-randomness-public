module
public import Agafonov.CountableMarkov.PathMeasure
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-!
# The Markov property at fixed times and first passage

For `Markov(ν, P)` chains on a countable state space (Norris, *Markov Chains*, §1.1–1.5):
* `cyl`, `Determined`: cylinders and events determined by `X₀, …, Xₙ`.
* `IsMarkovChain.measure_step`, `IsMarkovChain.measure_shift_cyl`: the Markov property at a
  fixed time `n` for events determined by `X₀, …, Xₙ`.
* `IsMarkovChain.restart`: conditioned on such an event inside `{Xₙ = j}`, the process
  `k ↦ X (k + n)` is `Markov(δ_j, P)`; `IsMarkovChain.measure_inter_restart` is the
  unnormalised form used in the later modules.
* `IsMarkovChain.measure_X` (law of `Xₙ`), `IsMarkovChain.measure_prefix_append` (cylinder
  formula in prefix-then-continuation form).
* `IsMarkovChain.measure_hitsAt`: `P(X₀ = i, T_j = n) = νᵢ f^(n)_{ij}`;
  `TransMatrix.hitProb`, `TransMatrix.returnProb_le_one`, `IsMarkovChain.measure_return`.
-/

namespace Agafonov.Markov

open MeasureTheory Filter
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → I} {ν : PMF I}
  {P : TransMatrix I}

/-! ### Cylinders and events determined by an initial segment -/

/-- The cylinder `{X₀ = x₀, …, Xₙ = xₙ}`. -/
def cyl (X : ℕ → Ω → I) (n : ℕ) (x : Fin (n + 1) → I) : Set Ω :=
  {ω | ∀ k : Fin (n + 1), X k ω = x k}

/-- The event `E` is determined by `X₀, …, Xₙ`. -/
def Determined (X : ℕ → Ω → I) (n : ℕ) (E : Set Ω) : Prop :=
  ∀ ω ω', (∀ k ≤ n, X k ω = X k ω') → ω ∈ E → ω' ∈ E

omit [Countable I] in
theorem measurableSet_cyl (hm : ∀ n, Measurable (X n)) (n : ℕ) (x : Fin (n + 1) → I) :
    MeasurableSet (cyl X n x) := by
  have : cyl X n x = ⋂ k : Fin (n + 1), X k ⁻¹' {x k} := by ext ω; simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun k => hm k (measurableSet_singleton _)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem mem_cyl_self (X : ℕ → Ω → I) (n : ℕ) (ω : Ω) : ω ∈ cyl X n (fun k => X k ω) :=
  fun _ => rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem cyl_disjoint {n : ℕ} {x y : Fin (n + 1) → I} (h : x ≠ y) :
    Disjoint (cyl X n x) (cyl X n y) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact h (funext fun k => (h1 k).symm.trans (h2 k))

theorem Determined.measurableSet (hm : ∀ n, Measurable (X n)) {n : ℕ} {E : Set Ω}
    (hE : Determined X n E) : MeasurableSet E := by
  have : E = ⋃ x ∈ {x : Fin (n + 1) → I | ∃ ω ∈ E, ω ∈ cyl X n x}, cyl X n x := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨ω, h, mem_cyl_self X n ω⟩, mem_cyl_self X n ω⟩
    · rintro ⟨x, ⟨ω', hω', hx⟩, hω⟩
      exact hE ω' ω (fun k hk => (hx ⟨k, by omega⟩).trans (hω ⟨k, by omega⟩).symm) hω'
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => measurableSet_cyl hm n x

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem Determined.mono {n m : ℕ} {E : Set Ω} (hE : Determined X n E) (h : n ≤ m) :
    Determined X m E :=
  fun ω ω' hω => hE ω ω' (fun k hk => hω k (hk.trans h))

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem Determined.inter {n : ℕ} {E F : Set Ω} (hE : Determined X n E) (hF : Determined X n F) :
    Determined X n (E ∩ F) :=
  fun ω ω' hω h => ⟨hE ω ω' hω h.1, hF ω ω' hω h.2⟩

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem determined_univ (n : ℕ) : Determined X n (Set.univ : Set Ω) :=
  fun _ _ _ _ => trivial

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem determined_X {k n : ℕ} (h : k ≤ n) (s : Set I) : Determined X n {ω | X k ω ∈ s} :=
  fun ω ω' hω hs => by simpa [Set.mem_ofPred_eq, ← hω k h] using hs

omit [Countable I] in
theorem measurableSet_X_eq (hm : ∀ n, Measurable (X n)) (n : ℕ) (a : I) :
    MeasurableSet {ω | X n ω = a} :=
  hm n (measurableSet_singleton a)

/-- Partition of an event according to the path up to time `n`. -/
theorem measure_eq_tsum_cyl (hm : ∀ n, Measurable (X n)) (n : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) : μ S = ∑' x : Fin (n + 1) → I, μ (S ∩ cyl X n x) := by
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, h, mem_cyl_self X n ω⟩, fun ⟨_, h, _⟩ => h⟩
  · intro x y hxy
    exact (cyl_disjoint hxy).mono Set.inter_subset_right Set.inter_subset_right
  · exact fun x => hS.inter (measurableSet_cyl hm n x)

/-- Partition of an event according to the state at time `n`. -/
theorem measure_eq_tsum_state (hm : ∀ n, Measurable (X n)) (n : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) : μ S = ∑' a : I, μ (S ∩ {ω | X n ω = a}) := by
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp
  · intro a b hab
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hab (h1.symm.trans h2)
  · exact fun a => hS.inter (hm n (measurableSet_singleton a))

omit [MeasurableSingletonClass I] [Countable I] in
theorem IsMarkovChain.measure_cyl (hX : IsMarkovChain μ X ν P) (n : ℕ) (x : Fin (n + 1) → I) :
    μ (cyl X n x) = ν (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ) :=
  hX.cylinder n x

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem mem_cyl_snoc {N : ℕ} (x : Fin (N + 1) → I) (b : I) (ω : Ω) :
    ω ∈ cyl X (N + 1) (Fin.snoc x b) ↔ ω ∈ cyl X N x ∧ X (N + 1) ω = b := by
  simp only [cyl, Set.mem_ofPred_eq, Fin.forall_fin_succ' (n := N + 1), Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

/-! ### The Markov property at a fixed time -/

/-- One step of the Markov property: for `F` determined by `X₀, …, X_N`,
`P(F, X_N = a, X_{N+1} = b) = P(F, X_N = a) p_{ab}`. -/
theorem IsMarkovChain.measure_step (hX : IsMarkovChain μ X ν P) {N : ℕ} {F : Set Ω}
    (hF : Determined X N F) (a b : I) :
    μ (F ∩ {ω | X N ω = a ∧ X (N + 1) ω = b}) = μ (F ∩ {ω | X N ω = a}) * P a b := by
  have hm := hX.measurable
  have hFm := hF.measurableSet hm
  have hA : MeasurableSet {ω | X N ω = a} := hm N (measurableSet_singleton a)
  have hAB : MeasurableSet {ω | X N ω = a ∧ X (N + 1) ω = b} :=
    hA.inter (hm (N + 1) (measurableSet_singleton b))
  rw [measure_eq_tsum_cyl hm N (hFm.inter hAB), measure_eq_tsum_cyl hm N (hFm.inter hA),
    ← ENNReal.tsum_mul_right]
  congr 1
  funext x
  by_cases hx : ∃ ω ∈ F, ω ∈ cyl X N x
  · obtain ⟨ω₀, hω₀F, hω₀⟩ := hx
    have hsub : cyl X N x ⊆ F := fun ω hω =>
      hF ω₀ ω (fun k hk => (hω₀ ⟨k, by omega⟩).trans (hω ⟨k, by omega⟩).symm) hω₀F
    have hXN : ∀ ω ∈ cyl X N x, X N ω = x (Fin.last N) := fun ω hω => by
      simpa using hω (Fin.last N)
    by_cases hxa : x (Fin.last N) = a
    · have e1 : F ∩ {ω | X N ω = a ∧ X (N + 1) ω = b} ∩ cyl X N x =
          cyl X (N + 1) (Fin.snoc x b) := by
        ext ω
        rw [mem_cyl_snoc]
        constructor
        · rintro ⟨⟨_, _, h⟩, hω⟩
          exact ⟨hω, h⟩
        · rintro ⟨hω, h⟩
          exact ⟨⟨hsub hω, (hXN ω hω).trans hxa, h⟩, hω⟩
      have e2 : F ∩ {ω | X N ω = a} ∩ cyl X N x = cyl X N x := by
        ext ω
        constructor
        · exact fun h => h.2
        · exact fun hω => ⟨⟨hsub hω, (hXN ω hω).trans hxa⟩, hω⟩
      rw [e1, e2, hX.measure_cyl, hX.measure_cyl, Fin.prod_univ_castSucc]
      simp [hxa, mul_assoc, Fin.succ_castSucc, -Fin.castSucc_succ]
    · have e1 : F ∩ {ω | X N ω = a ∧ X (N + 1) ω = b} ∩ cyl X N x = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h, _⟩, hω⟩
        exact hxa ((hXN ω hω).symm.trans h)
      have e2 : F ∩ {ω | X N ω = a} ∩ cyl X N x = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h⟩, hω⟩
        exact hxa ((hXN ω hω).symm.trans h)
      rw [e1, e2]
      simp
  · push Not at hx
    have e : ∀ T : Set Ω, F ∩ T ∩ cyl X N x = ∅ := fun T => by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h, _⟩, hω⟩
      exact hx ω h hω
    rw [e, e]
    simp

/-- The Markov property at time `n`: for `E` determined by `X₀, …, Xₙ`, the path
`Xₙ, …, X_{n+m}` has the transition probabilities of `P`. -/
theorem IsMarkovChain.measure_shift_cyl (hX : IsMarkovChain μ X ν P) {n : ℕ} {E : Set Ω}
    (hE : Determined X n E) : ∀ (m : ℕ) (y : Fin (m + 1) → I),
    μ (E ∩ {ω | ∀ k : Fin (m + 1), X (k + n) ω = y k}) =
      μ (E ∩ {ω | X n ω = y 0}) * ∏ k : Fin m, P (y k.castSucc) (y k.succ)
  | 0, y => by
    have : {ω | ∀ k : Fin (0 + 1), X (k + n) ω = y k} = {ω | X n ω = y 0} := by
      ext ω; simp [Fin.forall_fin_one]
    rw [this]; simp
  | m + 1, y => by
    have hF : Determined X (m + n)
        (E ∩ {ω | ∀ k : Fin (m + 1), X (k + n) ω = y k.castSucc}) :=
      (hE.mono (by omega)).inter fun ω ω' hω h k => by
        rw [← hω _ (by omega)]; exact h k
    have e : E ∩ {ω | ∀ k : Fin (m + 1 + 1), X (k + n) ω = y k} =
        (E ∩ {ω | ∀ k : Fin (m + 1), X (k + n) ω = y k.castSucc}) ∩
          {ω | X (m + n) ω = y (Fin.last m).castSucc ∧
            X (m + n + 1) ω = y (Fin.last (m + 1))} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ' (n := m + 1),
        Fin.val_castSucc, Fin.val_last]
      have h1 : m + 1 + n = m + n + 1 := by omega
      rw [h1]
      constructor
      · rintro ⟨hE, h, hl⟩
        exact ⟨⟨hE, h⟩, by simpa using h (Fin.last m), hl⟩
      · rintro ⟨⟨hE, h⟩, -, hl⟩
        exact ⟨hE, h, hl⟩
    have e2 : (E ∩ {ω | ∀ k : Fin (m + 1), X (k + n) ω = y k.castSucc}) ∩
        {ω | X (m + n) ω = y (Fin.last m).castSucc} =
        E ∩ {ω | ∀ k : Fin (m + 1), X (k + n) ω = y k.castSucc} := by
      refine Set.inter_eq_left.2 fun ω hω => ?_
      simpa using hω.2 (Fin.last m)
    rw [e, hX.measure_step hF, e2, hX.measure_shift_cyl hE m (fun k => y k.castSucc),
      Fin.prod_univ_castSucc (n := m), mul_assoc]
    simp [Fin.succ_castSucc, -Fin.castSucc_succ, Fin.succ_last]

/-- **Restarting.** If `E` is determined by `X₀, …, Xₙ`, lies in `{Xₙ = j}` and has positive
probability, then under `μ(· | E)` the process `k ↦ X (k + n)` is `Markov(δ_j, P)`. -/
theorem IsMarkovChain.restart (hX : IsMarkovChain μ X ν P) {n : ℕ} {E : Set Ω} {j : I}
    (hE : Determined X n E) (hEj : E ⊆ {ω | X n ω = j}) (h0 : μ E ≠ 0) :
    IsMarkovChain ((μ E)⁻¹ • μ.restrict E) (fun k => X (k + n)) (PMF.pure j) P where
  measurable k := hX.measurable (k + n)
  cylinder m y := by
    have := hX.isProbabilityMeasure
    show ((μ E)⁻¹ • μ.restrict E) {ω | ∀ k : Fin (m + 1), X (k + n) ω = y k} = _
    rw [smul_apply, Measure.restrict_apply' (hE.measurableSet hX.measurable),
      Set.inter_comm, smul_eq_mul, hX.measure_shift_cyl hE m y, PMF.pure_apply]
    by_cases hy : y 0 = j
    · have hEE : E ∩ {ω | X n ω = y 0} = E :=
        Set.inter_eq_left.2 fun ω hω => (hEj hω).trans hy.symm
      rw [hEE, ← mul_assoc,
        ENNReal.inv_mul_cancel h0 (measure_ne_top μ E), ite_eq_left hy]
    · have : E ∩ {ω | X n ω = y 0} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨h1, h2⟩ => hy (h2.symm.trans (hEj h1))
      rw [this, ite_eq_right hy]
      simp

/-- **Restarting, unnormalised form.** If every `Markov(δ_j, P)` law of the restarted process
`k ↦ X (k + n)` gives `S` the probability `c`, then `μ (E ∩ S) = μ E * c`. -/
theorem IsMarkovChain.measure_inter_restart (hX : IsMarkovChain μ X ν P) {n : ℕ} {E : Set Ω}
    {j : I} (hE : Determined X n E) (hEj : E ⊆ {ω | X n ω = j}) {S : Set Ω} {c : ℝ≥0∞}
    (hS : ∀ μ' : Measure Ω, IsMarkovChain μ' (fun k => X (k + n)) (PMF.pure j) P → μ' S = c) :
    μ (E ∩ S) = μ E * c := by
  have := hX.isProbabilityMeasure
  by_cases h0 : μ E = 0
  · rw [h0, zero_mul]
    exact measure_mono_null Set.inter_subset_left h0
  · have := hS _ (hX.restart hE hEj h0)
    rw [smul_apply, Measure.restrict_apply' (hE.measurableSet hX.measurable),
      smul_eq_mul] at this
    rw [← this, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
      Set.inter_comm]

/-! ### Finite-dimensional laws -/

omit [MeasurableSingletonClass I] [Countable I] in
theorem IsMarkovChain.measure_X_zero (hX : IsMarkovChain μ X ν P) (i : I) :
    μ {ω | X 0 ω = i} = ν i := by
  have e : {ω | X 0 ω = i} = cyl X 0 (fun _ => i) := by ext ω; simp [cyl]
  rw [e, hX.measure_cyl]
  simp

/-- `P(Xₙ = a, X_{n+1} = b) = P(Xₙ = a) p_{ab}`. -/
theorem IsMarkovChain.measure_two (hX : IsMarkovChain μ X ν P) (n : ℕ) (a b : I) :
    μ {ω | X n ω = a ∧ X (n + 1) ω = b} = μ {ω | X n ω = a} * P a b := by
  have := hX.measure_step (determined_univ (X := X) n) a b
  rwa [Set.univ_inter, Set.univ_inter] at this

/-- The law of `Xₙ`: `P(Xₙ = j) = ∑ᵢ νᵢ p^(n)_{ij}`. -/
theorem IsMarkovChain.measure_X (hX : IsMarkovChain μ X ν P) (n : ℕ) (j : I) :
    μ {ω | X n ω = j} = ∑' i, ν i * P.step n i j := by
  induction n generalizing j with
  | zero =>
    rw [hX.measure_X_zero, tsum_eq_single j]
    · classical
      simp [TransMatrix.step_zero]
    · intro i hi
      classical
      simp [TransMatrix.step_zero, Ne.symm hi]
  | succ n ih =>
    rw [measure_eq_tsum_state hX.measurable n (measurableSet_X_eq hX.measurable (n + 1) j)]
    have h : ∀ a, μ ({ω | X (n + 1) ω = j} ∩ {ω | X n ω = a}) =
        (∑' i, ν i * P.step n i a) * P a j := by
      intro a
      rw [← ih, ← hX.measure_two]
      congr 1
      ext ω
      simp [and_comm]
    simp_rw [h, TransMatrix.step_succ, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    congr 1
    funext i
    congr 1
    funext a
    ring

omit [MeasurableSingletonClass I] [Countable I] in
/-- A chain started at `j` is at `j` at time `0` almost surely. -/
theorem IsMarkovChain.measure_X_zero_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P) :
    μ {ω | X 0 ω = j} = 1 := by
  rw [hX.measure_X_zero, PMF.pure_apply, ite_eq_left rfl]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem tsum_pure_mul (a : I) (f : I → ℝ≥0∞) : ∑' i, PMF.pure a i * f i = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- The cylinder formula in "prefix, then continuation" form:
`P(X₀ = z₀, …, X_{n+m} = z_{n+m}) = P(X₀ = z₀, …, Xₙ = zₙ) ∏_{k<m} p_{z_{n+k} z_{n+k+1}}`. -/
theorem IsMarkovChain.measure_prefix_append (hX : IsMarkovChain μ X ν P) (n m : ℕ)
    (z : ℕ → I) :
    μ {ω | ∀ k ≤ n + m, X k ω = z k} =
      μ {ω | ∀ k ≤ n, X k ω = z k} *
        ∏ k ∈ Finset.range m, P (z (k + n)) (z (k + 1 + n)) := by
  have hE : Determined X n {ω | ∀ k ≤ n, X k ω = z k} := fun ω ω' h hω k hk => by
    rw [← h k hk]; exact hω k hk
  have h := hX.measure_shift_cyl hE m (fun l => z (l + n))
  have e1 : {ω | ∀ k ≤ n, X k ω = z k} ∩
      {ω | ∀ k : Fin (m + 1), X (k + n) ω = z (k + n)} = {ω | ∀ k ≤ n + m, X k ω = z k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_or_ge k n with hkn | hkn
      · exact h1 k hkn.le
      · have := h2 ⟨k - n, by omega⟩
        simp only at this
        rwa [Nat.sub_add_cancel hkn] at this
    · intro h
      exact ⟨fun k hk => h k (by omega), fun k => h _ (by omega)⟩
  have e2 : {ω | ∀ k ≤ n, X k ω = z k} ∩ {ω | X n ω = z ((0 : Fin (m + 1)) + n)} =
      {ω | ∀ k ≤ n, X k ω = z k} :=
    Set.inter_eq_left.2 fun ω hω => by simpa using hω n le_rfl
  rw [e1, e2] at h
  rw [h, ← Fin.prod_univ_eq_prod_range (fun k => P (z (k + n)) (z (k + 1 + n)))]
  simp [Fin.val_succ]

/-! ### First passage -/

/-- The event `T_j = n`, where `T_j = inf {n ≥ 1 | Xₙ = j}`. -/
def hitsAt (X : ℕ → Ω → I) (j : I) (n : ℕ) : Set Ω :=
  {ω | 1 ≤ n ∧ (∀ k, 1 ≤ k → k < n → X k ω ≠ j) ∧ X n ω = j}

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem determined_hitsAt (j : I) (n : ℕ) : Determined X n (hitsAt X j n) := by
  rintro ω ω' h ⟨h1, h2, h3⟩
  refine ⟨h1, fun k hk1 hk2 => ?_, ?_⟩
  · rw [← h k hk2.le]; exact h2 k hk1 hk2
  · rw [← h n le_rfl]; exact h3

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem hitsAt_disjoint (j : I) {n m : ℕ} (h : n ≠ m) :
    Disjoint (hitsAt X j n) (hitsAt X j m) := by
  rw [Set.disjoint_left]
  rintro ω ⟨hn1, hn2, hn3⟩ ⟨hm1, hm2, hm3⟩
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hm2 n hn1 h hn3
  · exact hn2 m hm1 h hm3

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace Ω] in
theorem iUnion_hitsAt (j : I) : ⋃ n, hitsAt X j n = {ω | ∃ n, 1 ≤ n ∧ X n ω = j} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hitsAt]
  constructor
  · rintro ⟨n, h1, -, h3⟩
    exact ⟨n, h1, h3⟩
  · intro h
    classical
    exact ⟨Nat.find h, (Nat.find_spec h).1,
      fun k hk1 hk2 hk => Nat.find_min h hk2 ⟨hk1, hk⟩, (Nat.find_spec h).2⟩

private theorem measure_hitsAt_aux (j : I) : ∀ (n : ℕ) (i : I) {μ : Measure Ω}
    {X : ℕ → Ω → I} {ν : PMF I}, IsMarkovChain μ X ν P →
    μ ({ω | X 0 ω = i} ∩ hitsAt X j n) = ν i * P.firstPassage j n i
  | 0, _, _, _, _, _ => by simp [hitsAt, TransMatrix.firstPassage]
  | 1, i, μ, X, ν, hX => by
    have : {ω | X 0 ω = i} ∩ hitsAt X j 1 = {ω | X 0 ω = i ∧ X (0 + 1) ω = j} := by
      ext ω
      simp only [hitsAt, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, -, -, h1⟩
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨h0, le_rfl, fun k hk1 hk2 => absurd hk2 (by omega), h1⟩
    rw [this, hX.measure_two, hX.measure_X_zero]
    rfl
  | n + 2, i, μ, X, ν, hX => by
    have hY : ∀ m, Measurable (X (m + 1)) := fun m => hX.measurable (m + 1)
    let E : {k // k ≠ j} → Set Ω := fun k => {ω | X 0 ω = i ∧ X (0 + 1) ω = k}
    let S : {k // k ≠ j} → Set Ω := fun k =>
      {ω | X (0 + 1) ω = k} ∩ hitsAt (fun m => X (m + 1)) j (n + 1)
    have e : {ω | X 0 ω = i} ∩ hitsAt X j (n + 2) = ⋃ k, E k ∩ S k := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, hitsAt, E, S]
      constructor
      · rintro ⟨h0, -, h2, h3⟩
        exact ⟨⟨X 1 ω, h2 1 le_rfl (by omega)⟩, ⟨h0, rfl⟩, rfl, by omega,
          fun m hm1 hm2 => h2 (m + 1) (by omega) (by omega), h3⟩
      · rintro ⟨k, ⟨h0, h1⟩, -, -, h2, h3⟩
        refine ⟨h0, by omega, fun m hm1 hm2 => ?_, h3⟩
        rcases Nat.lt_or_ge m 2 with hm | hm
        · obtain rfl : m = 1 := by omega
          rw [h1]
          exact k.2
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          exact h2 m' (by omega) (by omega)
    have hdisj : Pairwise (Function.onFun Disjoint fun k => E k ∩ S k) := by
      intro k k' hkk'
      refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h1'⟩
      exact hkk' (Subtype.ext (h1.symm.trans h1'))
    have hmeas : ∀ k, MeasurableSet (E k ∩ S k) := fun k =>
      ((hX.measurable 0 (measurableSet_singleton _)).inter
        (hX.measurable 1 (measurableSet_singleton _))).inter
        ((hY 0 (measurableSet_singleton _)).inter
          ((determined_hitsAt (X := fun m => X (m + 1)) j (n + 1)).measurableSet hY))
    rw [e, measure_iUnion hdisj hmeas]
    have hk : ∀ k : {k // k ≠ j},
        μ (E k ∩ S k) = ν i * P i k * P.firstPassage j (n + 1) k := by
      intro k
      have hEk : Determined X 1 (E k) := fun ω ω' h hω => by
        simp only [E, Set.mem_ofPred_eq] at hω ⊢
        rw [← h 0 (by omega), ← h 1 le_rfl]
        exact hω
      rw [hX.measure_inter_restart hEk (fun ω hω => hω.2) (c := P.firstPassage j (n + 1) k)]
      · rw [hX.measure_two, hX.measure_X_zero]
      · intro μ' hμ'
        have := measure_hitsAt_aux j (n + 1) k hμ'
        rw [PMF.pure_apply, ite_eq_left rfl, one_mul] at this
        exact this
    simp_rw [hk, mul_assoc, ENNReal.tsum_mul_left]
    rfl

/-- **First-passage bridge.** `P(X₀ = i, T_j = n) = νᵢ f^(n)_{ij}`. -/
theorem IsMarkovChain.measure_hitsAt (hX : IsMarkovChain μ X ν P) (i j : I) (n : ℕ) :
    μ ({ω | X 0 ω = i} ∩ hitsAt X j n) = ν i * P.firstPassage j n i :=
  measure_hitsAt_aux j n i hX

namespace TransMatrix

/-- `h_{ij} = P_i(T_j < ∞) = ∑ₙ f^(n)_{ij}`, the probability of hitting `j` at a positive time
from `i`. -/
noncomputable def hitProb (P : TransMatrix I) (j i : I) : ℝ≥0∞ := ∑' n, P.firstPassage j n i

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem returnProb_eq_hitProb (j : I) : P.returnProb j = P.hitProb j j := rfl

end TransMatrix

/-- `P(X₀ = i, T_j < ∞) = νᵢ h_{ij}`. -/
theorem IsMarkovChain.measure_X0_inter_hit (hX : IsMarkovChain μ X ν P) (i j : I) :
    μ ({ω | X 0 ω = i} ∩ {ω | ∃ n, 1 ≤ n ∧ X n ω = j}) = ν i * P.hitProb j i := by
  rw [← iUnion_hitsAt, Set.inter_iUnion, measure_iUnion]
  · simp_rw [hX.measure_hitsAt, ENNReal.tsum_mul_left]
    rfl
  · intro n m hnm
    exact (hitsAt_disjoint j hnm).mono Set.inter_subset_right Set.inter_subset_right
  · exact fun n => (hX.measurable 0 (measurableSet_singleton _)).inter
      ((determined_hitsAt j n).measurableSet hX.measurable)

theorem measurableSet_hit (hm : ∀ n, Measurable (X n)) (j : I) :
    MeasurableSet {ω | ∃ n, 1 ≤ n ∧ X n ω = j} := by
  rw [← iUnion_hitsAt]
  exact MeasurableSet.iUnion fun n => (determined_hitsAt j n).measurableSet hm

/-- `P(T_j < ∞) = ∑ᵢ νᵢ h_{ij}`. -/
theorem IsMarkovChain.measure_hit (hX : IsMarkovChain μ X ν P) (j : I) :
    μ {ω | ∃ n, 1 ≤ n ∧ X n ω = j} = ∑' i, ν i * P.hitProb j i := by
  rw [measure_eq_tsum_state hX.measurable 0 (measurableSet_hit hX.measurable j)]
  simp_rw [Set.inter_comm _ {ω | X 0 ω = _}, hX.measure_X0_inter_hit]

/-- For a chain started at `i`, `P_i(T_j < ∞) = h_{ij}`. -/
theorem IsMarkovChain.measure_hit_pure {i : I} (hX : IsMarkovChain μ X (PMF.pure i) P)
    (j : I) : μ {ω | ∃ n, 1 ≤ n ∧ X n ω = j} = P.hitProb j i := by
  rw [hX.measure_hit, tsum_pure_mul]

/-- For a chain started at `j`, `P_j(T_j < ∞) = f_j` (`returnProb`). -/
theorem IsMarkovChain.measure_return {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P) :
    μ {ω | ∃ n, 1 ≤ n ∧ X n ω = j} = P.returnProb j :=
  hX.measure_hit_pure j

/-- For a chain started at `j`, `P_j(T_j = n) = f^(n)_{jj}`. -/
theorem IsMarkovChain.measure_hitsAt_pure {i : I} (hX : IsMarkovChain μ X (PMF.pure i) P)
    (j : I) (n : ℕ) : μ (hitsAt X j n) = P.firstPassage j n i := by
  have := hX.isProbabilityMeasure
  have h0 : μ {ω | X 0 ω = i}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_X_eq hX.measurable 0 i),
      hX.measure_X_zero_pure, tsub_self]
  rw [← measure_inter_conull h0, Set.inter_comm, hX.measure_hitsAt, PMF.pure_apply, ite_eq_left rfl,
    one_mul]

namespace TransMatrix

theorem hitProb_le_one (j i : I) : P.hitProb j i ≤ 1 := by
  rw [← (isMarkovChain_pathMeasure (PMF.pure i) P).measure_hit_pure j]
  exact prob_le_one

theorem returnProb_le_one (j : I) : P.returnProb j ≤ 1 := P.hitProb_le_one j j

end TransMatrix

/-- For a chain started at `j`, intersecting with `{X₀ = j}` does not change probabilities. -/
theorem IsMarkovChain.measure_X0_inter_pure {j : I} (hX : IsMarkovChain μ X (PMF.pure j) P)
    (A : Set Ω) : μ ({ω | X 0 ω = j} ∩ A) = μ A := by
  have := hX.isProbabilityMeasure
  have h0 : μ {ω | X 0 ω = j}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_X_eq hX.measurable 0 j),
      hX.measure_X_zero_pure, tsub_self]
  rw [Set.inter_comm, measure_inter_conull h0]

end Agafonov.Markov
