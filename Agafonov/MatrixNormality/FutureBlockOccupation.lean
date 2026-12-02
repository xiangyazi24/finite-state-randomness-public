import Agafonov.WeightedOccupationAlmostSure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Occupation frequencies of state/future-window pairs

The finite lifted selector implements Proposition 22 of Bienvenu--Cifuentes--Gimbert,
*Characterizing normality via automata and random matrix products*.
A fresh letter enters the end of the queue, while the underlying automaton
consumes the oldest stored letter. No aperiodicity hypothesis is used.
-/

namespace Agafonov

open Filter Topology MeasureTheory
open scoped BigOperators Matrix ENNReal

noncomputable section

/-- Drop the oldest letter of a nonempty fixed-length window, then append a
fresh letter. This is the finite queue in Proposition 22. -/
def futureWindowShift {b ell : ℕ} (hell : 0 < ell)
    (u : Fin ell → Fin b) (a : Fin b) : Fin ell → Fin b := by
  cases ell with
  | zero => exact (Nat.not_lt_zero _ hell).elim
  | succ n => exact Fin.snoc (fun i : Fin n => u i.succ) a

/-- The queue transition is literally list-tail followed by list-append. -/
theorem futureWindowShift_ofFn {b ell : ℕ} (hell : 0 < ell)
    (u : Fin ell → Fin b) (a : Fin b) :
    List.ofFn (futureWindowShift hell u a) =
      (List.ofFn u).drop 1 ++ [a] := by
  cases ell with
  | zero => exact (Nat.not_lt_zero _ hell).elim
  | succ n =>
      change List.ofFn (Fin.snoc (fun i : Fin n => u i.succ) a) =
        (List.ofFn u).drop 1 ++ [a]
      rw [List.ofFn_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
      rw [List.ofFn_succ]
      simp

/-- Separate the last letter of a nonempty tuple from its preceding letters. -/
private def futureWindowSplit {b n : ℕ} :
    (Fin (n + 1) → Fin b) ≃ (Fin n → Fin b) × Fin b where
  toFun u := (fun i => u i.castSucc, u (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := by
    intro u
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv := by
    rintro ⟨u, a⟩
    apply Prod.ext
    · funext i
      simp
    · simp

/-- Relabel the state and the queued word by extracting its final letter. -/
private def futureStateSplit {b n : ℕ} {S : Type*} :
    (S × (Fin (n + 1) → Fin b)) ≃
      ((S × (Fin n → Fin b)) × Fin b) where
  toFun p := ((p.1, (futureWindowSplit (b := b) (n := n) p.2).1),
    (futureWindowSplit (b := b) (n := n) p.2).2)
  invFun q := (q.1.1,
    (futureWindowSplit (b := b) (n := n)).symm (q.1.2, q.2))
  left_inv := by
    rintro ⟨s, u⟩
    change (s, (futureWindowSplit (b := b) (n := n)).symm
      ((futureWindowSplit (b := b) (n := n)) u)) = (s, u)
    simp
  right_inv := by
    rintro ⟨⟨s, u⟩, a⟩
    change ((s, ((futureWindowSplit (b := b) (n := n))
        ((futureWindowSplit (b := b) (n := n)).symm (u, a))).1),
      ((futureWindowSplit (b := b) (n := n))
        ((futureWindowSplit (b := b) (n := n)).symm (u, a))).2) =
        ((s, u), a)
    simp

/-- Adjoin the current letter to the Markov state, and store the fresh letter. -/
private def futureLetterLift {b : ℕ} {Q : Type*}
    (M : Selector (Fin b) Q) (a₀ : Fin b) :
    Selector (Fin b) (Q × Fin b) where
  step qa a := (M.step qa.1 qa.2, a)
  keep _ := false
  start := (M.start, a₀)

/-- The recursive queue lift uses the finite state/current-letter extension. -/
noncomputable def futureLift {b ell : ℕ} {S : Type*}
    (M : Selector (Fin b) S) (defaultWindow : Fin ell → Fin b) :
    Selector (Fin b) (S × (Fin ell → Fin b)) :=
  match ell with
  | 0 =>
      { step := fun p a => (M.step p.1 a, p.2)
        keep := fun _ => false
        start := (M.start, defaultWindow) }
  | n + 1 =>
      let e := futureStateSplit (b := b) (S := S) (n := n)
      let prev := futureLift M (fun i : Fin n => defaultWindow i.castSucc)
      let L := futureLetterLift prev (defaultWindow (Fin.last n))
      { step := fun p a => e.symm (L.step (e p) a)
        keep := fun _ => false
        start := (M.start, defaultWindow) }

/-- At window length zero, a new letter is consumed directly by the automaton. -/
theorem futureLift_zero_step {b : ℕ} {S : Type*}
    (M : Selector (Fin b) S)
    (u₀ u : Fin 0 → Fin b) (s : S) (a : Fin b) :
    (futureLift M u₀).step (s, u) a = (M.step s a, u) := rfl

/-- Relabeling a selector commutes with running every finite word. -/
private theorem futureRun_conjugate {b : ℕ} {Q R : Type*}
    (M : Selector (Fin b) Q) (N : Selector (Fin b) R)
    (e : Q ≃ R) (he : ∀ q a, e (M.step q a) = N.step (e q) a)
    (q : Q) (w : List (Fin b)) :
    e (M.run q w) = N.run (e q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      change e (M.run (M.step q a) w) =
        N.run (N.step (e q) a) w
      rw [ih, he]

/-- A conjugacy transfers finite-word reachability in the reverse direction. -/
private theorem futureReaches_conjugate {b : ℕ} {Q R : Type*}
    (M : Selector (Fin b) Q) (N : Selector (Fin b) R)
    (e : Q ≃ R) (he : ∀ q a, e (M.step q a) = N.step (e q) a)
    (hR : ∀ q r, N.Reaches q r) :
    ∀ q r, M.Reaches q r := by
  intro q r
  obtain ⟨w, hw⟩ := hR (e q) (e r)
  refine ⟨w, e.injective ?_⟩
  rw [futureRun_conjugate M N e he]
  exact hw

/-- The state/current-letter selector reads its initial letter and then the
finite fresh word, leaving the final fresh letter in its one-letter buffer. -/
private theorem futureLetterLift_run {b : ℕ} {Q : Type*}
    (M : Selector (Fin b) Q) (a₀ : Fin b)
    (q : Q) (a : Fin b) (w : List (Fin b)) (d : Fin b) :
    (futureLetterLift M a₀).run (q, a) (w ++ [d]) =
      (M.run (M.step q a) w, d) := by
  induction w generalizing q a with
  | nil => rfl
  | cons c w ih =>
      change (futureLetterLift M a₀).run (M.step q a, c) (w ++ [d]) =
        (M.run (M.step (M.step q a) c) w, d)
      exact ih (M.step q a) c

/-- Strong connectivity survives adding one stored current letter. -/
private theorem futureLetterLift_reaches {b : ℕ} {Q : Type*}
    (M : Selector (Fin b) Q) (a₀ : Fin b)
    (hM : ∀ q r, M.Reaches q r) :
    ∀ p r, (futureLetterLift M a₀).Reaches p r := by
  intro p r
  obtain ⟨w, hw⟩ := hM (M.step p.1 p.2) r.1
  refine ⟨w ++ [r.2], ?_⟩
  rw [futureLetterLift_run, hw]

/-- The recursive step is conjugate to the previous queue and one more letter. -/
private theorem futureLift_step_split {b n : ℕ} {S : Type*}
    (M : Selector (Fin b) S)
    (u₀ : Fin (n + 1) → Fin b) (p : S × (Fin (n + 1) → Fin b))
    (a : Fin b) :
    (futureStateSplit (b := b) (n := n))
        ((futureLift M u₀).step p a) =
      (futureLetterLift
          (futureLift M (fun i : Fin n => u₀ i.castSucc))
          (u₀ (Fin.last n))).step
        ((futureStateSplit (b := b) (n := n)) p) a := by
  let e := futureStateSplit (b := b) (S := S) (n := n)
  change e (e.symm
      ((futureLetterLift
        (futureLift M (fun i : Fin n => u₀ i.castSucc))
        (u₀ (Fin.last n))).step (e p) a)) =
    (futureLetterLift
      (futureLift M (fun i : Fin n => u₀ i.castSucc))
      (u₀ (Fin.last n))).step (e p) a
  exact e.apply_symm_apply _

/-- Every pair of lifted states is connected by a finite fresh-letter word.
The proof is the recursive form of the explicit FIFO witness. -/
private theorem futureLift_reaches_all {b : ℕ} {S : Type*}
    (M : Selector (Fin b) S) (hM : ∀ s t, M.Reaches s t) :
    ∀ ell (u₀ : Fin ell → Fin b),
      ∀ p r, (futureLift M u₀).Reaches p r := by
  intro ell
  induction ell with
  | zero =>
      intro u₀ p r
      obtain ⟨w, hw⟩ := hM p.1 r.1
      refine ⟨w, ?_⟩
      have hrun : ∀ s (u : Fin 0 → Fin b) (w : List (Fin b)),
          (futureLift M u₀).run (s, u) w = (M.run s w, u) := by
        intro s u w
        induction w generalizing s u with
        | nil => rfl
        | cons a w ih => exact ih (M.step s a) u
      rw [hrun, hw]
      exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ n ih =>
      intro u₀
      let uPrev : Fin n → Fin b := fun i => u₀ i.castSucc
      let prev := futureLift M uPrev
      let L := futureLetterLift prev (u₀ (Fin.last n))
      have hL : ∀ p r, L.Reaches p r :=
        futureLetterLift_reaches prev (u₀ (Fin.last n)) (ih uPrev)
      exact futureReaches_conjugate (futureLift M u₀) L
        (futureStateSplit (b := b) (n := n))
        (futureLift_step_split M u₀) hL

/-- The lift is row-stochastic for any normalized letter distribution. -/
theorem futureLift_rowStochastic {b ell : ℕ} (hb : 0 < b)
    {S : Type*} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) (u₀ : Fin ell → Fin b) :
    (futureLift M u₀).transitionMatrix
      (LetterDistribution.uniform b hb) ∈
        Matrix.rowStochastic ℝ (S × (Fin ell → Fin b)) := by
  exact (futureLift M u₀).transitionMatrix_mem_rowStochastic
    (LetterDistribution.uniform b hb)

/-- Every lifted state reaches every other lifted state, including at length zero. -/
theorem futureLift_reaches {b ell : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S)
    (hreach : ∀ s t, M.Reaches s t)
    (u₀ : Fin ell → Fin b) :
    ∀ p r, (futureLift M u₀).Reaches p r := by
  exact futureLift_reaches_all M hreach ell u₀

/-- One-letter lifting realizes the existing state/letter transition matrix. -/
private theorem futureLetterLift_transition {b : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q]
    (M : Selector (Fin b) Q) (a₀ : Fin b)
    (α : LetterDistribution b) :
    (futureLetterLift M a₀).transitionMatrix α = M.stateLetterMatrix α := by
  funext qa rb
  rcases rb with ⟨r, c⟩
  change (∑ a : Fin b,
    if (M.step qa.1 qa.2, a) = (r, c) then α.prob a else 0) =
      if M.step qa.1 qa.2 = r then α.prob c else 0
  by_cases h : M.step qa.1 qa.2 = r
  · simp only [Prod.mk.injEq, h, true_and, ↓reduceIte,
      Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [Prod.mk.injEq, h, false_and, ↓reduceIte,
      Finset.sum_const_zero]

/-- Conjugating a selector transfers the entire stationary probability law. -/
private theorem futureStationary_conjugate {b : ℕ} {Q R : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (M : Selector (Fin b) Q) (N : Selector (Fin b) R)
    (e : Q ≃ R) (he : ∀ q a, e (M.step q a) = N.step (e q) a)
    (α : LetterDistribution b) {π : R → ℝ}
    (hπ : FiniteMarkov.IsStationary (N.transitionMatrix α) π) :
    FiniteMarkov.IsStationary (M.transitionMatrix α) (fun q => π (e q)) := by
  have hK (q r : Q) :
      M.transitionMatrix α q r =
        N.transitionMatrix α (e q) (e r) := by
    simp only [Selector.transitionMatrix]
    apply Finset.sum_congr rfl
    intro a _
    rw [← he]
    simp only [e.injective.eq_iff]
  refine ⟨⟨fun q => hπ.1.1 (e q), ?_⟩, ?_⟩
  · calc
      (∑ q : Q, π (e q)) = ∑ r : R, π r :=
        e.sum_comp π
      _ = 1 := hπ.1.2
  · funext r
    change (∑ q : Q,
      π (e q) * M.transitionMatrix α q r) = π (e r)
    calc
      (∑ q : Q, π (e q) * M.transitionMatrix α q r) =
          ∑ q : Q, π (e q) * N.transitionMatrix α (e q) (e r) := by
            apply Finset.sum_congr rfl
            intro q _
            rw [hK]
      _ = ∑ t : R, π t * N.transitionMatrix α t (e r) :=
        e.sum_comp (fun t => π t * N.transitionMatrix α t (e r))
      _ = π (e r) := by
        simpa only [Matrix.vecMul, dotProduct] using
          congrFun hπ.2 (e r)

/-- At zero window length the product state is canonically the base state. -/
private def futureZeroState {b : ℕ} {S : Type*} :
    (S × (Fin 0 → Fin b)) ≃ S where
  toFun p := p.1
  invFun s := (s, Fin.elim0)
  left_inv := by
    rintro ⟨s, u⟩
    apply Prod.ext
    · rfl
    · funext i
      exact i.elim0
  right_inv := by intro s; rfl

/-- The uniform stationary distribution extends inductively to every finite
future-letter queue. The successor case uses the existing state-letter lemma. -/
private theorem futureLift_stationary_all {b : ℕ} (hb : 0 < b)
    {S : Type*} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) {π : S → ℝ}
    (hπ : FiniteMarkov.IsStationary
      (M.transitionMatrix (LetterDistribution.uniform b hb)) π) :
    ∀ ell (u₀ : Fin ell → Fin b),
      FiniteMarkov.IsStationary
        ((futureLift M u₀).transitionMatrix (LetterDistribution.uniform b hb))
        (fun p => π p.1 / (b : ℝ) ^ ell) := by
  let α := LetterDistribution.uniform b hb
  intro ell
  induction ell with
  | zero =>
      intro u₀
      have hzero : FiniteMarkov.IsStationary
          ((futureLift M u₀).transitionMatrix α) (fun p => π p.1) :=
        futureStationary_conjugate (futureLift M u₀) M
          (futureZeroState (b := b) (S := S))
          (by intro p a; rfl) α hπ
      simpa only [pow_zero, div_one] using hzero
  | succ n ih =>
      intro u₀
      classical
      let uPrev : Fin n → Fin b := fun i => u₀ i.castSucc
      let prev := futureLift M uPrev
      let L := futureLetterLift prev (u₀ (Fin.last n))
      have hprev := ih uPrev
      have hletter : FiniteMarkov.IsStationary
          (L.transitionMatrix α)
          (fun q => (π q.1.1 / (b : ℝ) ^ n) * α.prob q.2) := by
        rw [futureLetterLift_transition]
        exact prev.stateLetterMatrix_stationary α hprev
      have hc := futureStationary_conjugate
        (futureLift M u₀) L
        (futureStateSplit (b := b) (n := n))
        (futureLift_step_split M u₀) α hletter
      have hnew : FiniteMarkov.IsStationary
          ((futureLift M u₀).transitionMatrix α)
          (fun p => (π p.1 / (b : ℝ) ^ n) * (b : ℝ)⁻¹) := by
        convert hc using 1
        funext p
        rfl
      convert hnew using 1
      funext p
      rw [pow_succ, div_eq_mul_inv, mul_inv_rev]
      ring

/-- The lifted uniform Markov chain has stationary law π(s)/b^ell. -/
theorem futureLift_stationary {b ell : ℕ} (hb : 0 < b)
    {S : Type*} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) (u₀ : Fin ell → Fin b)
    {π : S → ℝ}
    (hπ : FiniteMarkov.IsStationary
      (M.transitionMatrix (LetterDistribution.uniform b hb)) π) :
    FiniteMarkov.IsStationary
      ((futureLift M u₀).transitionMatrix
        (LetterDistribution.uniform b hb))
      (fun p => π p.1 / (b : ℝ) ^ ell) :=
  futureLift_stationary_all hb M hπ ell u₀

/-- The actual next-window coordinates commute with a single queue update. -/
private theorem futureLift_step_stream {b : ℕ} {S : Type*}
    (M : Selector (Fin b) S) :
    ∀ ell (u₀ : Fin ell → Fin b) (x : ℕ → Fin b) (s : S) (n : ℕ),
      (futureLift M u₀).step
          (s, fun j : Fin ell => x (n + j.val)) (x (ell + n)) =
        (M.step s (x n),
          fun j : Fin ell => x (n + 1 + j.val)) := by
  intro ell
  induction ell with
  | zero =>
      intro u₀ x s n
      rw [futureLift_zero_step]
      apply Prod.ext
      · simp only [Nat.zero_add]
      · funext j
        exact j.elim0
  | succ ell ih =>
      intro u₀ x s n
      let uPrev : Fin ell → Fin b := fun i => u₀ i.castSucc
      let w : Fin (ell + 1) → Fin b := fun j => x (n + j.val)
      let e := futureStateSplit (b := b) (S := S) (n := ell)
      change (futureLift M u₀).step (s, w) (x (ell + 1 + n)) =
        (M.step s (x n), fun j : Fin (ell + 1) => x (n + 1 + j.val))
      apply e.injective
      calc
        e ((futureLift M u₀).step (s, w) (x (ell + 1 + n))) =
            (futureLetterLift (futureLift M uPrev)
              (u₀ (Fin.last ell))).step
                (e (s, w)) (x (ell + 1 + n)) :=
          futureLift_step_split M u₀ (s, w) _
        _ = ((M.step s (x n), fun j : Fin ell => x (n + 1 + j.val)),
            x (ell + 1 + n)) := by
          have he :
              e (s, w) =
                ((s, fun j : Fin ell => x (n + j.val)), x (ell + n)) := by
            apply Prod.ext
            · apply Prod.ext
              · rfl
              · rfl
            · change x (n + ell) = x (ell + n)
              rw [Nat.add_comm]
          rw [he]
          change
            ((futureLift M uPrev).step
              (s, fun j : Fin ell => x (n + j.val)) (x (ell + n)),
              x (ell + 1 + n)) = _
          rw [ih uPrev x s n]
        _ = e (M.step s (x n),
              fun j : Fin (ell + 1) => x (n + 1 + j.val)) := by
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · rfl
          · change x (ell + 1 + n) = x (n + 1 + ell)
            congr 1
            omega

/-- The finite lifted run reads the actual initial future window and
thereafter the fresh Bernoulli tail, with no missing boundary letter. -/
theorem futureLift_run_conjugacy {b ell : ℕ} {S : Type*}
    (M : Selector (Fin b) S) (u₀ : Fin ell → Fin b)
    (x : ℕ → Fin b) (s : S) (n : ℕ) :
    (futureLift M u₀).run (s, fun j => x j.val)
      (prefixList (fun i => x (ell + i)) n) =
      (M.run s (prefixList x n),
        fun j : Fin ell => x (n + j.val)) := by
  induction n with
  | zero =>
      simp only [prefix_zero, Selector.run_nil, Nat.zero_add]
  | succ n ih =>
      have hfresh :
          prefixList (fun i => x (ell + i)) (n + 1) =
            prefixList (fun i => x (ell + i)) n ++ [x (ell + n)] := by
        rw [prefix_add]
        simp [prefixList]
      have hbase : prefixList x (n + 1) =
          prefixList x n ++ [x n] := by
        rw [prefix_add]
        simp [prefixList]
      rw [hfresh, Selector.run_append, ih]
      rw [hbase, Selector.run_append]
      change (futureLift M u₀).step
        (M.run s (prefixList x n),
          fun j : Fin ell => x (n + j.val)) (x (ell + n)) =
          (M.step (M.run s (prefixList x n)) (x n),
            fun j : Fin ell => x (n + 1 + j.val))
      exact futureLift_step_stream M ell u₀ x (M.run s (prefixList x n)) n

/-- The iid Bernoulli product measure is invariant under deleting any finite
initial segment, including the zero-length shift. -/
theorem uniformBernoulli_tailShift {b ell : ℕ} (hb : 0 < b) :
    Measure.map (fun x : ℕ → Fin b => fun i => x (ell + i))
        (LetterDistribution.uniform b hb).bernoulli =
      (LetterDistribution.uniform b hb).bernoulli := by
  let μ := (LetterDistribution.uniform b hb).toPMF.toMeasure
  have h : Function.Injective (fun i : ℕ => ell + i) := by
    intro i j hij
    exact Nat.add_left_cancel hij
  change (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun x i => x (ell + i)) = Measure.infinitePi (fun _ : ℕ => μ)
  simpa only using
    (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => μ) h)

/-- The a.e. state-occupation assertion remains valid after the deterministic
tail shift, with no independent random-start assumption. -/
private theorem futureLift_ae_shift {b ell : ℕ} (hb : 0 < b)
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L : Selector (Fin b) Q)
    (π : Q → ℝ)
    (hAE : ∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
      ∀ q r, Tendsto
        (fun N : ℕ => (L.stateCount x q r N : ℝ) / N)
        atTop (𝓝 (π r))) :
    ∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
      ∀ q r, Tendsto
        (fun N : ℕ =>
          (L.stateCount (fun i => x (ell + i)) q r N : ℝ) / N)
        atTop (𝓝 (π r)) := by
  let μ := (LetterDistribution.uniform b hb).bernoulli
  let σ : (ℕ → Fin b) → (ℕ → Fin b) := fun x i => x (ell + i)
  have hmeas : Measurable σ :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (ell + i))
  have heq : Measure.map σ μ = μ := uniformBernoulli_tailShift hb
  have hmap : ∀ᵐ y ∂(Measure.map σ μ),
      ∀ q r, Tendsto
        (fun N : ℕ => (L.stateCount y q r N : ℝ) / N)
        atTop (𝓝 (π r)) := by
    rw [heq]
    exact hAE
  exact (Measure.tendsto_ae_map (μ := μ) hmeas.aemeasurable).eventually hmap

/-- The stateCount observable is the paper's joint state/future-window count. -/
private theorem futureLift_stateCount_eq {b ell : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) (u₀ : Fin ell → Fin b)
    (x : ℕ → Fin b) (s : S) (u : Fin ell → Fin b)
    (N : ℕ) :
    ((futureLift M u₀).stateCount (fun i => x (ell + i))
      (M.start, fun j => x j.val) (s, u) N : ℝ) =
      ∑ n ∈ Finset.range N,
        if M.run M.start (prefixList x n) = s ∧
          (∀ j : Fin ell, x (n + j.val) = u j)
        then (1 : ℝ) else 0 := by
  classical
  simp only [Selector.stateCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [futureLift_run_conjugacy]
  simp only [Prod.mk.injEq, funext_iff]
  split_ifs <;> simp_all

/-- Proposition 22: almost every Bernoulli input has the correct joint
state/future-word frequencies, simultaneously for every target pair. -/
theorem futureBlock_occupation_ae {b ell : ℕ} (hb : 0 < b)
    {S : Type*} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S)
    (hreach : ∀ s t, M.Reaches s t) :
    ∃ π : S → ℝ,
      FiniteMarkov.IsStationary
        (M.transitionMatrix (LetterDistribution.uniform b hb)) π ∧
      (∀ s, 0 < π s) ∧
      (∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
        ∀ s (u : Fin ell → Fin b),
          Filter.Tendsto
            (fun N : ℕ =>
              (∑ n ∈ Finset.range N,
                if M.run M.start (prefixList x n) = s ∧
                  (∀ j : Fin ell, x (n + j.val) = u j)
                then (1 : ℝ) else 0) / (N : ℝ))
            Filter.atTop (𝓝 (π s / (b : ℝ) ^ ell))) := by
  classical
  let α := LetterDistribution.uniform b hb
  have hα : α.FullSupport := by
    intro a
    dsimp [α, LetterDistribution.uniform]
    positivity
  obtain ⟨π, hπ, hπpos, _hunique, _hCesaro, _hCesaroOne⟩ :=
    M.exists_stationary_cesaro α hα hreach
  let u₀ : Fin ell → Fin b := fun _ => ⟨0, hb⟩
  let L := futureLift M u₀
  have hreachL : ∀ q r, L.Reaches q r := futureLift_reaches M hreach u₀
  obtain ⟨ρ, hρ, _hρpos, hAE⟩ :=
    L.exists_ae_occupation_frequencies α hα hreachL
  have hstat : FiniteMarkov.IsStationary (L.transitionMatrix α)
      (fun q => π q.1 / (b : ℝ) ^ ell) :=
    futureLift_stationary hb M u₀ hπ
  have hirr : (L.transitionMatrix α).IsIrreducible :=
    (L.transitionMatrix_isIrreducible_iff α hα).mpr hreachL
  have heq : ρ = (fun q => π q.1 / (b : ℝ) ^ ell) :=
    hρ.unique hirr hstat
  have hpull : ∀ᵐ x ∂α.bernoulli,
      ∀ q r, Tendsto
        (fun N : ℕ =>
          (L.stateCount (fun i => x (ell + i)) q r N : ℝ) / N)
        atTop (𝓝 (ρ r)) :=
    futureLift_ae_shift hb L ρ
      (hAE.mono fun _ h => h.1)
  refine ⟨π, hπ, hπpos, ?_⟩
  filter_upwards [hpull] with x hx s u
  have hcount (N : ℕ) := futureLift_stateCount_eq M u₀ x s u N
  have hfreq := hx (M.start, fun j : Fin ell => x j.val) (s, u)
  rw [heq] at hfreq
  exact hfreq.congr fun N => congrArg (fun t : ℝ => t / (N : ℝ)) (hcount N)

end
end Agafonov

#print axioms Agafonov.futureWindowShift_ofFn
#print axioms Agafonov.futureLift_zero_step
#print axioms Agafonov.futureLift_rowStochastic
#print axioms Agafonov.futureLift_reaches
#print axioms Agafonov.futureLift_stationary
#print axioms Agafonov.futureLift_run_conjugacy
#print axioms Agafonov.uniformBernoulli_tailShift
#print axioms Agafonov.futureBlock_occupation_ae

