import Agafonov.MatrixNormality.FutureBlockOccupation
import Agafonov.MatrixNormality.SupportAutomaton
import Agafonov.WeightedNormalAlmostSure
import Agafonov.WeightedNormality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Restarting finite-state occupation after entrance into a closed component

Proposition 22 of Bienvenu--Cifuentes--Gimbert and its use after the
finite-time closed-component entrance. The almost-sure statement is
pulled back along every deterministic time shift simultaneously.
-/

namespace Agafonov

open Filter Topology MeasureTheory
open scoped BigOperators

/-- Every normal input contains a single word that takes every finite-state
selector into a closed recurrent component. -/
private theorem closedState_entrance_normal {b : ℕ}
    {S : Type} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) (x : ℕ → Fin b) (hx : IsNormal x) :
    ∀ p : S, ∃ t : ℕ, M.ClosedState (M.run p (prefixList x t)) := by
  obtain ⟨w, hw⟩ := M.exists_closed_word_of_finite
  obtain ⟨i, hi⟩ := hx.block_occurs w
  intro p
  refine ⟨i + w.length, ?_⟩
  rw [prefix_add x i w.length, hi, Selector.run_append]
  exact hw (M.run p (prefixList x i))

/-- Every initial state almost surely reaches a closed recurrent
component of a finite selector. -/
theorem closedState_entrance_ae {b : ℕ} (hb : 0 < b)
    {S : Type} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) :
    ∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
      ∀ p : S, ∃ t : ℕ, M.ClosedState (M.run p (prefixList x t)) := by
  filter_upwards [(LetterDistribution.uniform b hb).ae_isWeightedNormal] with x hx
  exact closedState_entrance_normal M x
    ((isWeightedNormal_uniform_iff hb x).mp hx)

/-- Finite states reachable from a fixed state. -/
private abbrev ReachState {b : ℕ} {S : Type}
    (M : Selector (Fin b) S) (e : S) : Type :=
  {s : S // M.Reaches e s}

/-- The restriction of a finite selector to states reachable from e.
This remains closed under reading letters even without assuming e closed. -/
private def reachSelector {b : ℕ} {S : Type}
    (M : Selector (Fin b) S) (e : S) :
    Selector (Fin b) (ReachState M e) where
  step q a :=
    ⟨M.step q.val a, q.property.trans ⟨[a], rfl⟩⟩
  keep q := M.keep q.val
  start := ⟨e, Selector.Reaches.refl M e⟩

/-- Runs of the reachable-state restriction are the original runs
with the subtype wrapper forgotten. -/
private theorem reachSelector_run {b : ℕ} {S : Type}
    (M : Selector (Fin b) S) (e : S)
    (q : ReachState M e) (w : List (Fin b)) :
    ((reachSelector M e).run q w).val = M.run q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      change ((reachSelector M e).run ((reachSelector M e).step q a) w).val =
        M.run (M.step q.val a) w
      exact ih ((reachSelector M e).step q a)

/-- If e is closed, all states reachable from e are mutually reachable. -/
private theorem reachSelector_irreducible {b : ℕ} {S : Type}
    (M : Selector (Fin b) S) (e : S) (he : M.ClosedState e) :
    ∀ q r : ReachState M e, (reachSelector M e).Reaches q r := by
  intro q r
  obtain ⟨w, hw⟩ := (he q.val q.property).trans r.property
  refine ⟨w, Subtype.ext ?_⟩
  exact (reachSelector_run M e q w).trans hw

/-- The restricted Proposition 22 yields a positive stationary
component law, expressed on original states and with the run starting
from the chosen closed state. -/
private theorem reachState_occupation_ae {b ell : ℕ} (hb : 0 < b)
    {S : Type} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) (e : S) (he : M.ClosedState e) :
    ∃ ρ : S → ℝ,
      (∀ s, M.Reaches e s → 0 < ρ s) ∧
      (∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
        ∀ s, M.Reaches e s → ∀ u : Fin ell → Fin b,
          Tendsto
            (fun N : ℕ =>
              (∑ n ∈ Finset.range N,
                if M.run e (prefixList x n) = s ∧
                    (∀ j : Fin ell, x (n + j.val) = u j)
                then (1 : ℝ) else 0) / (N : ℝ))
            atTop (𝓝 (ρ s / (b : ℝ) ^ ell))) := by
  classical
  let R := reachSelector M e
  have hreach : ∀ q r : ReachState M e, R.Reaches q r :=
    reachSelector_irreducible M e he
  obtain ⟨π, _hstationary, hpos, hAE⟩ :=
    futureBlock_occupation_ae hb R hreach
  let ρ : S → ℝ :=
    fun s => if hs : M.Reaches e s then π (⟨s, hs⟩ : ReachState M e) else 0
  refine ⟨ρ, ?_, ?_⟩
  · intro s hs
    change 0 < if hs' : M.Reaches e s then π ⟨s, hs'⟩ else 0
    rw [dif_pos hs]
    exact hpos ⟨s, hs⟩
  · filter_upwards [hAE] with x hx s hs u
    have hstate (n : ℕ) :
        (R.run R.start (prefixList x n) =
          (⟨s, hs⟩ : ReachState M e)) ↔
            M.run e (prefixList x n) = s := by
      have hval :
          (R.run R.start (prefixList x n)).val =
            M.run e (prefixList x n) := by
        change ((reachSelector M e).run
          (⟨e, Selector.Reaches.refl M e⟩ : ReachState M e)
          (prefixList x n)).val = M.run e (prefixList x n)
        exact reachSelector_run M e _ (prefixList x n)
      constructor
      · intro h
        calc
          M.run e (prefixList x n) =
              (R.run R.start (prefixList x n)).val := hval.symm
          _ = s := congrArg Subtype.val h
      · intro h
        apply Subtype.ext
        exact hval.trans h
    have hcount (N : ℕ) :
        (∑ n ∈ Finset.range N,
          if R.run R.start (prefixList x n) =
              (⟨s, hs⟩ : ReachState M e) ∧
              (∀ j : Fin ell, x (n + j.val) = u j)
          then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.range N,
          if M.run e (prefixList x n) = s ∧
              (∀ j : Fin ell, x (n + j.val) = u j)
          then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _
      have hiff :
          (R.run R.start (prefixList x n) =
              (⟨s, hs⟩ : ReachState M e) ∧
              (∀ j : Fin ell, x (n + j.val) = u j)) ↔
            (M.run e (prefixList x n) = s ∧
              (∀ j : Fin ell, x (n + j.val) = u j)) :=
        and_congr (hstate n) Iff.rfl
      exact if_congr hiff rfl rfl
    have hfreq := hx (⟨s, hs⟩ : ReachState M e) u
    have hfreq' := hfreq.congr
      (fun N : ℕ => congrArg (fun z : ℝ => z / (N : ℝ)) (hcount N))
    have hρ : ρ s = π (⟨s, hs⟩ : ReachState M e) :=
      dif_pos hs
    rw [hρ]
    exact hfreq'

/-- Pull a common full-measure event back along a deterministic
Bernoulli tail shift. The predicate need not refer to a fixed start. -/
private theorem ae_tailShift {b : ℕ} (hb : 0 < b) (t : ℕ)
    (P : (ℕ → Fin b) → Prop)
    (hP : ∀ᵐ y ∂(LetterDistribution.uniform b hb).bernoulli, P y) :
    ∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
      P (fun i => x (t + i)) := by
  let μ := (LetterDistribution.uniform b hb).bernoulli
  let σ : (ℕ → Fin b) → (ℕ → Fin b) :=
    fun x i => x (t + i)
  have hmeas : Measurable σ :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (t + i))
  have hmap : ∀ᵐ y ∂(Measure.map σ μ), P y := by
    change ∀ᵐ y ∂(Measure.map
      (fun x : ℕ → Fin b => fun i => x (t + i))
      (LetterDistribution.uniform b hb).bernoulli), P y
    rw [uniformBernoulli_tailShift hb]
    exact hP
  exact (Measure.tendsto_ae_map (μ := μ)
    hmeas.aemeasurable).eventually hmap

/-- Removing a fixed finite prefix leaves the limiting frequency
of a real-valued time series unchanged. No boundedness premise is needed. -/
private theorem prefixAverage_shift {f g : ℕ → ℝ} (t : ℕ) (L : ℝ)
    (hfg : ∀ k : ℕ, f (t + k) = g k)
    (hg : Tendsto
      (fun K : ℕ => (∑ k ∈ Finset.range K, g k) / (K : ℝ))
      atTop (𝓝 L)) :
    Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, f n) / (N : ℝ))
      atTop (𝓝 L) := by
  let C : ℝ := ∑ n ∈ Finset.range t, f n
  have hsum (k : ℕ) :
      (∑ n ∈ Finset.range (t + k), f n) =
        C + ∑ n ∈ Finset.range k, g n := by
    calc
      (∑ n ∈ Finset.range (t + k), f n) =
          (∑ n ∈ Finset.range t, f n) +
            ∑ n ∈ Finset.range k, f (t + n) :=
        Finset.sum_range_add f t k
      _ = C + ∑ n ∈ Finset.range k, g n := by
        rw [show (∑ n ∈ Finset.range k, f (t + n)) =
          (∑ n ∈ Finset.range k, g n) from
            Finset.sum_congr rfl (fun n _ => hfg n)]
  have hden : Tendsto
      (fun k : ℕ => (k : ℝ) + (t : ℝ)) atTop atTop :=
    Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hprefix : Tendsto
      (fun k : ℕ => C / ((k : ℝ) + (t : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hfactor : Tendsto
      (fun k : ℕ => (k : ℝ) / ((k : ℝ) + (t : ℝ)))
      atTop (𝓝 (1 : ℝ)) :=
    tendsto_natCast_div_add_atTop (t : ℝ)
  have hlimit :
      Tendsto
        (fun k : ℕ =>
          C / ((k : ℝ) + (t : ℝ)) +
            ((∑ n ∈ Finset.range k, g n) / (k : ℝ)) *
              ((k : ℝ) / ((k : ℝ) + (t : ℝ))))
        atTop (𝓝 L) := by
    have h := hprefix.add (hg.mul hfactor)
    simpa only [zero_add, mul_one] using h
  have heq :
      (fun k : ℕ =>
        (∑ n ∈ Finset.range (t + k), f n) / ((t + k : ℕ) : ℝ)) =ᶠ[atTop]
      (fun k : ℕ =>
        C / ((k : ℝ) + (t : ℝ)) +
          ((∑ n ∈ Finset.range k, g n) / (k : ℝ)) *
            ((k : ℝ) / ((k : ℝ) + (t : ℝ)))) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [hsum]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    have htpos : 0 < (k : ℝ) + (t : ℝ) :=
      add_pos_of_pos_of_nonneg hkpos (Nat.cast_nonneg t)
    have htne : (k : ℝ) + (t : ℝ) ≠ 0 := htpos.ne'
    rw [Nat.cast_add, add_comm (t : ℝ) (k : ℝ)]
    field_simp [hkne, htne]
  have hshift :
      Tendsto
        (fun k : ℕ =>
          (∑ n ∈ Finset.range (t + k), f n) / ((t + k : ℕ) : ℝ))
        atTop (𝓝 L) :=
    hlimit.congr' heq.symm
  have hshift' :
      Tendsto
        (fun k : ℕ =>
          (∑ n ∈ Finset.range (k + t), f n) / ((k + t : ℕ) : ℝ))
        atTop (𝓝 L) := by
    simpa only [Nat.add_comm] using hshift
  exact (tendsto_add_atTop_iff_nat t).mp hshift'

/-- Proposition 22 restarts from any closed state at any
deterministic time. Its assertion is valid simultaneously for
every time, so it can be specialized at a random entrance time. -/
theorem closedState_restart_occupation_ae {b ell : ℕ} (hb : 0 < b)
    {S : Type} [Fintype S] [DecidableEq S]
    (M : Selector (Fin b) S) :
    ∃ π : S → S → ℝ,
      (∀ e s, M.ClosedState e → M.Reaches e s → 0 < π e s) ∧
      ∀ᵐ x ∂(LetterDistribution.uniform b hb).bernoulli,
        ∀ (p : S) (t : ℕ),
          M.ClosedState (M.run p (prefixList x t)) →
          ∀ s, M.Reaches (M.run p (prefixList x t)) s →
          ∀ u : Fin ell → Fin b,
            Filter.Tendsto
              (fun N : ℕ =>
                (∑ n ∈ Finset.range N,
                  if M.run p (prefixList x n) = s ∧
                      (∀ j : Fin ell, x (n + j.val) = u j)
                  then (1 : ℝ) else 0) / (N : ℝ))
              Filter.atTop (nhds
                (π (M.run p (prefixList x t)) s / (b : ℝ) ^ ell)) := by
  classical
  let μ := (LetterDistribution.uniform b hb).bernoulli
  let π : S → S → ℝ :=
    fun e s => if he : M.ClosedState e then
      (reachState_occupation_ae (ell := ell) hb M e he).choose s
    else 0
  have hπpos (e s : S) (he : M.ClosedState e)
      (hs : M.Reaches e s) : 0 < π e s := by
    dsimp [π]
    rw [dif_pos he]
    exact (reachState_occupation_ae (ell := ell) hb M e he).choose_spec.1 s hs
  have hshift (e : S) (he : M.ClosedState e) (t : ℕ) :
      ∀ᵐ x ∂μ, ∀ s, M.Reaches e s → ∀ u : Fin ell → Fin b,
        Tendsto
          (fun K : ℕ =>
            (∑ k ∈ Finset.range K,
              if M.run e (prefixList (fun i => x (t + i)) k) = s ∧
                  (∀ j : Fin ell, x (t + (k + j.val)) = u j)
              then (1 : ℝ) else 0) / (K : ℝ))
          atTop (𝓝 (π e s / (b : ℝ) ^ ell)) := by
    have hbase := (reachState_occupation_ae (ell := ell) hb M e he).choose_spec.2
    have hs := ae_tailShift hb t
      (fun y => ∀ s, M.Reaches e s → ∀ u : Fin ell → Fin b,
        Tendsto
          (fun K : ℕ =>
            (∑ k ∈ Finset.range K,
              if M.run e (prefixList y k) = s ∧
                  (∀ j : Fin ell, y (k + j.val) = u j)
              then (1 : ℝ) else 0) / (K : ℝ))
          atTop
            (𝓝 ((reachState_occupation_ae (ell := ell) hb M e he).choose s /
              (b : ℝ) ^ ell)))
      hbase
    filter_upwards [hs] with x hx s hreach u
    simpa only [π, dif_pos he] using (hx s hreach u)
  have hAll :
      ∀ᵐ x ∂μ,
        ∀ (e : S) (t : ℕ), M.ClosedState e →
          ∀ s, M.Reaches e s → ∀ u : Fin ell → Fin b,
            Tendsto
              (fun K : ℕ =>
                (∑ k ∈ Finset.range K,
                  if M.run e (prefixList (fun i => x (t + i)) k) = s ∧
                      (∀ j : Fin ell, x (t + (k + j.val)) = u j)
                  then (1 : ℝ) else 0) / (K : ℝ))
              atTop (𝓝 (π e s / (b : ℝ) ^ ell)) := by
    apply ae_all_iff.mpr
    intro e
    apply ae_all_iff.mpr
    intro t
    by_cases he : M.ClosedState e
    · filter_upwards [hshift e he t] with x hx _ s hs u
      exact hx s hs u
    · exact Filter.Eventually.of_forall (fun _ he' => (he he').elim)
  refine ⟨π, hπpos, ?_⟩
  filter_upwards [hAll] with x hx p t ht s hs u
  let e : S := M.run p (prefixList x t)
  let y : ℕ → Fin b := fun i => x (t + i)
  have hrun (k : ℕ) :
      M.run p (prefixList x (t + k)) =
        M.run e (prefixList y k) := by
    calc
      M.run p (prefixList x (t + k)) =
          M.run p (prefixList x t ++ prefixList y k) := by
            rw [prefix_add]
      _ = M.run e (prefixList y k) :=
        Selector.run_append M p (prefixList x t) (prefixList y k)
  let f : ℕ → ℝ := fun n =>
    if M.run p (prefixList x n) = s ∧
        (∀ j : Fin ell, x (n + j.val) = u j)
    then 1 else 0
  let g : ℕ → ℝ := fun k =>
    if M.run e (prefixList y k) = s ∧
        (∀ j : Fin ell, y (k + j.val) = u j)
    then 1 else 0
  have hfg (k : ℕ) : f (t + k) = g k := by
    refine if_congr ?_ rfl rfl
    rw [hrun k]
    exact and_congr Iff.rfl (forall_congr' fun j => by
      simp only [y, Nat.add_assoc])
  have htail :
      Tendsto
        (fun K : ℕ => (∑ k ∈ Finset.range K, g k) / (K : ℝ))
        atTop (𝓝 (π e s / (b : ℝ) ^ ell)) := by
    exact hx e t ht s hs u
  have hfreq := prefixAverage_shift t
    (π e s / (b : ℝ) ^ ell) hfg htail
  exact hfreq

end Agafonov

#print axioms Agafonov.closedState_entrance_ae
#print axioms Agafonov.closedState_restart_occupation_ae
