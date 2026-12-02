import Agafonov.Kamae1973.InducedCappedLaw
import Agafonov.Kamae1973.ReturnSelectedCounts
import Agafonov.Kamae1973.CountableTotalVariation
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Identification of the induced capped-return profile

The exact selected-start counting identities identify empirical return-gap
cylinders with binary cylinders. Positive selector density converts the
physical clock to the selected clock. Finite support and countable
total-variation convergence then identify every capped-return cylinder.

These are the finite-partition steps of Kamae (1973), Lemma 4.2,
first clause, as formulated in P10 §§3.1–3.5 and §5.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- Sliding occurrences of a fixed finite word equal a finite
filtered cardinality; Kamae (1973), Lemma 4.2, §3.2. -/
private theorem profileCountP_filter
    (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun j => p j = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert,
          List.range_succ, ih, hp]

/-- A finite word count is the cardinality of the set of starts
whose length-m word is prescribed; Kamae (1973), §3.2. -/
private theorem profileWordCount_card
    {C : Type*} [DecidableEq C] (x : ℕ → C)
    {m : ℕ} (w : Fin m → C) (N : ℕ) :
    wordCount x (List.ofFn w) N =
      ((Finset.range N).filter (fun j => wordAt x j m = w)).card := by
  classical
  have hpred (j : ℕ) :
      (prefixList (fun t => x (j + t)) m = List.ofFn w) ↔
        wordAt x j m = w := by
    simp only [prefixList]
    exact List.ofFn_inj
  calc
    wordCount x (List.ofFn w) N =
        (List.range N).countP
          (fun j => decide (wordAt x j m = w)) := by
      unfold wordCount
      simp only [List.length_ofFn]
      congr 1
      funext j
      exact (decide_eq_decide).2 (hpred j)
    _ = ((Finset.range N).filter
        (fun j => wordAt x j m = w)).card := by
      rw [← profileCountP_filter
        (fun j => decide (wordAt x j m = w)) N]
      congr 1
      ext j
      simp

/-- Partition a finite set of selected starts by the exact tuple,
then retain just those tuple fibers satisfying a predicate.
This is the finite counting step of P10 §3.5. -/
private theorem profileFiniteFiberCard
    {D : Type*} [DecidableEq D]
    (s : Finset ℕ) (f : ℕ → D) (P : D → Prop) [DecidablePred P] :
    (∑ d ∈ s.image f,
      if P d then (s.filter (fun j => f j = d)).card else 0) =
      (s.filter (fun j => P (f j))).card := by
  classical
  let t : Finset ℕ := s.filter (fun j => P (f j))
  have himage : t.image f = (s.image f).filter P := by
    ext d
    simp only [t, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hjs, hjP⟩, hfd⟩
      refine ⟨⟨j, hjs, hfd⟩, ?_⟩
      rw [← hfd]
      exact hjP
    · rintro ⟨⟨j, hjs, hfd⟩, hdP⟩
      refine ⟨j, ⟨hjs, ?_⟩, hfd⟩
      rw [hfd]
      exact hdP
  have hmap :
      (t : Set ℕ).MapsTo f (t.image f : Set D) := by
    intro j hj
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hsum :
      (∑ d ∈ t.image f, (t.filter (fun j => f j = d)).card) =
        t.card :=
    (Finset.card_eq_sum_card_fiberwise hmap).symm
  calc
    (∑ d ∈ s.image f,
        if P d then (s.filter (fun j => f j = d)).card else 0) =
        ∑ d ∈ (s.image f).filter P,
          (s.filter (fun j => f j = d)).card := by
      rw [Finset.sum_filter]
    _ = ∑ d ∈ t.image f,
          (t.filter (fun j => f j = d)).card := by
      rw [← himage]
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨j, hjt, hfd⟩ := Finset.mem_image.mp hd
      have hdP : P d := by
        rw [← hfd]
        exact (Finset.mem_filter.mp hjt).2
      apply congrArg Finset.card
      ext k
      simp only [t, Finset.mem_filter]
      constructor
      · rintro ⟨hks, hkd⟩
        refine ⟨⟨hks, ?_⟩, hkd⟩
        rw [hkd]
        exact hdP
      · rintro ⟨⟨hks, _hkP⟩, hkd⟩
        exact ⟨hks, hkd⟩
    _ = t.card := hsum
    _ = (s.filter (fun j => P (f j))).card := rfl

/-- The finite fiber-partition identity after casting the counts to
real masses; P10 §3.5. -/
private theorem profileFiniteFiberCardReal
    {D : Type*} [DecidableEq D]
    (s : Finset ℕ) (f : ℕ → D) (P : D → Prop) [DecidablePred P] :
    (∑ d ∈ s.image f,
      if P d then
        ((s.filter (fun j => f j = d)).card : ℝ) else 0) =
      ((s.filter (fun j => P (f j))).card : ℝ) := by
  classical
  calc
    (∑ d ∈ s.image f,
        if P d then
          ((s.filter (fun j => f j = d)).card : ℝ) else 0) =
        ((∑ d ∈ s.image f,
          if P d then
            (s.filter (fun j => f j = d)).card else 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ = ((s.filter (fun j => P (f j))).card : ℝ) :=
      congrArg (fun k : ℕ => (k : ℝ))
        (profileFiniteFiberCard s f P)

/-- Every capped-word empirical mass is exactly the mass of its
fiber of exact return tuples, including zero cutoffs.
Kamae (1973), Lemma 4.2, P10 §§3.2,3.5. -/
theorem cappedEmpirical_eq_gapFiberMass
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (L N m : ℕ) (w : Fin m → Fin (L + 1)) :
    empiricalLaw (cappedGap τ L)
      (returnSelectedCount τ N) m w =
        countableSetMass
          (selectedGapEmpirical τ N)
          (returnGapCapFiber L w) := by
  classical
  let M := returnSelectedCount τ N
  let s : Finset ℕ := Finset.range M
  let f : ℕ → ReturnGapTuple m := fun j => selectorReturnTuple τ j m
  let E : Set (ReturnGapTuple m) := returnGapCapFiber L w
  let t : Finset (ReturnGapTuple m) := s.image f
  have hword :
      wordCount (cappedGap τ L) (List.ofFn w) M =
        (s.filter (fun j => f j ∈ E)).card := by
    rw [profileWordCount_card]
    apply congrArg Finset.card
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_range]
    apply and_congr_right
    intro _
    change wordAt (cappedGap τ L) j m = w ↔
      returnGapCapTuple L (selectorReturnTuple τ j m) = w
    rw [selectorReturnTuple_cap τ hτ L j m]
  have houtside :
      ∀ d ∉ t,
        (if d ∈ E then selectedGapEmpirical τ N d else 0) = 0 := by
    intro d hd
    have hz : selectedGapHitCount τ N d = 0 := by
      by_contra hn
      have hpos : 0 < selectedGapHitCount τ N d :=
        Nat.pos_of_ne_zero hn
      unfold selectedGapHitCount at hpos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      apply hd
      exact Finset.mem_image.mpr
        ⟨j, (Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2⟩
    simp [selectedGapEmpirical, hz]
  have hcard :
      (∑ d ∈ t,
        if d ∈ E then (selectedGapHitCount τ N d : ℝ) else 0) =
        ((s.filter (fun j => f j ∈ E)).card : ℝ) := by
    exact profileFiniteFiberCardReal s f (fun d => d ∈ E)
  have hmass :
      countableSetMass (selectedGapEmpirical τ N) E =
        ((s.filter (fun j => f j ∈ E)).card : ℝ) / (M : ℝ) := by
    have hcongr : countableSetMass (selectedGapEmpirical τ N) E =
        ∑' d : ReturnGapTuple m,
          (if d ∈ E then selectedGapEmpirical τ N d else 0) := by
      unfold countableSetMass
      exact tsum_congr (fun d => by by_cases hd : d ∈ E <;> simp [hd])
    rw [hcongr, tsum_eq_sum (s := t) houtside]
    calc
      (∑ d ∈ t,
          if d ∈ E then selectedGapEmpirical τ N d else 0) =
          (∑ d ∈ t,
            if d ∈ E then (selectedGapHitCount τ N d : ℝ) else 0) /
              (M : ℝ) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d ∈ E
        · simp [hd, selectedGapEmpirical, div_eq_mul_inv, M]
        · simp [hd]
      _ = ((s.filter (fun j => f j ∈ E)).card : ℝ) / (M : ℝ) := by
        rw [hcard]
  calc
    empiricalLaw (cappedGap τ L)
        (returnSelectedCount τ N) m w =
        ((s.filter (fun j => f j ∈ E)).card : ℝ) / (M : ℝ) := by
      unfold empiricalLaw
      rw [hword]
    _ = countableSetMass
        (selectedGapEmpirical τ N)
        (returnGapCapFiber L w) := hmass.symm

/-- The raw induced cap cylinder is exactly the probability of its
countable exact-return fiber; Kamae (1973), (4.23), P10 §2.3. -/
theorem inducedCappedRaw_eq_countableSetMass
    (μ : BlockFamily Bool)
    (hρ : 0 < returnGapOneMass μ)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    inducedCappedRaw μ L m w =
      countableSetMass
        (returnGapProbability μ)
        (returnGapCapFiber L w) := by
  rw [inducedCappedRaw_eq_probability_tsum μ hρ L m w]
  unfold countableSetMass
  exact tsum_congr (fun d => by
    by_cases hd : d ∈ returnGapCapFiber L w <;> simp [hd])

/-- If the cutoff map never exceeds the physical cutoff, convergence
through S transports to convergence through its image. No injectivity
is needed; Kamae (1973), Lemma 4.2, P10 §3.5. -/
theorem tendsto_on_below_id_image
    {α : Type*} [TopologicalSpace α]
    (f : ℕ → α) (κ : ℕ → ℕ)
    (hκ : ∀ N, κ N ≤ N)
    {S : Set ℕ} {a : α}
    (h : Tendsto (fun N => f (κ N))
      (atTop ⊓ Filter.principal S) (𝓝 a)) :
    Tendsto f (atTop ⊓ Filter.principal (κ '' S)) (𝓝 a) := by
  refine Filter.tendsto_def.2 ?_
  intro U hU
  have hUevent :
      ∀ᶠ N in atTop ⊓ Filter.principal S, f (κ N) ∈ U :=
    h.eventually hU
  rw [eventually_inf_principal] at hUevent
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hUevent
  apply (eventually_inf_principal).2
  apply Filter.eventually_atTop.2
  refine ⟨N0, ?_⟩
  intro K hK hKS
  obtain ⟨N, hNS, hNK⟩ := hKS
  subst K
  exact hN0 N (le_trans hK (hκ N)) hNS

/-- Density of selected positions is the one-cylinder coordinate
of the physical limit profile; Kamae (1973), Lemma 4.2, P10 §3.1. -/
theorem returnSelectedCount_density_tendsto
    (τ : ℕ → ℕ) {S : Set ℕ}
    (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ) :
    Tendsto
      (fun N : ℕ =>
        (returnSelectedCount τ N : ℝ) / (N : ℝ))
      (atTop ⊓ Filter.principal S)
      (𝓝 (returnGapOneMass μ)) := by
  have heq (N : ℕ) :
      empiricalLaw (rangeIndicator τ) N 1
          (fun _ : Fin 1 => true) =
        (returnSelectedCount τ N : ℝ) / (N : ℝ) := by
    unfold empiricalLaw
    have hw : List.ofFn (fun _ : Fin 1 => true) = [true] := by
      simp
    rw [hw, ← returnSelectedCount_eq_wordCount]
  have hfun :
      (fun N : ℕ => empiricalLaw (rangeIndicator τ) N 1
        (fun _ : Fin 1 => true)) =
      (fun N : ℕ =>
        (returnSelectedCount τ N : ℝ) / (N : ℝ)) :=
    funext heq
  rw [← hfun]
  exact hμ.2 1 (fun _ => true)

/-- Positive one-cylinder density forces the selected clock to be
positive eventually on the profile filter; P10 §3.1. -/
theorem returnSelectedCount_eventually_pos
    (τ : ℕ → ℕ) {S : Set ℕ}
    (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ)
    (hρ : 0 < returnGapOneMass μ) :
    ∀ᶠ N : ℕ in atTop ⊓ Filter.principal S,
      0 < returnSelectedCount τ N := by
  have hpos :=
    (returnSelectedCount_density_tendsto τ μ hμ).eventually
      (Ioi_mem_nhds hρ)
  filter_upwards [hpos] with N hN
  by_contra hn
  have hz : returnSelectedCount τ N = 0 := by omega
  simp [hz] at hN

/-- Positive selected density and the infinitude of the original
cutoff set give infinitely many selected cutoffs; P10 §3.1. -/
theorem returnSelectedCutoffs_infinite
    (τ : ℕ → ℕ) {S : Set ℕ}
    (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ)
    (hρ : 0 < returnGapOneMass μ) :
    (returnSelectedCutoffs τ S).Infinite := by
  let F : Filter ℕ := atTop ⊓ Filter.principal S
  have hd :
      Tendsto (fun N : ℕ =>
        (returnSelectedCount τ N : ℝ) / (N : ℝ))
        F (𝓝 (returnGapOneMass μ)) :=
    returnSelectedCount_density_tendsto τ μ hμ
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) F atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hprod :
      Tendsto
        (fun N : ℕ =>
          (N : ℝ) * ((returnSelectedCount τ N : ℝ) / (N : ℝ)))
        F atTop :=
    Filter.Tendsto.atTop_mul_pos hρ hN hd
  have hreal :
      Tendsto
        (fun N : ℕ => (returnSelectedCount τ N : ℝ))
        F atTop := by
    apply Tendsto.congr' _ hprod
    apply Filter.Eventually.of_forall
    intro N
    by_cases hz : N = 0
    · subst N
      have hzero : returnSelectedCount τ 0 = 0 := by
        have hle := returnSelectedCount_le τ 0
        omega
      simp [hzero]
    · have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
      calc
        (N : ℝ) * ((returnSelectedCount τ N : ℝ) / (N : ℝ)) =
            ((returnSelectedCount τ N : ℝ) / (N : ℝ)) * (N : ℝ) :=
          mul_comm _ _
        _ = (returnSelectedCount τ N : ℝ) :=
          div_mul_cancel₀ _ hn
  have hcount :
      Tendsto (returnSelectedCount τ) F atTop :=
    tendsto_natCast_atTop_iff.mp hreal
  change (returnSelectedCount τ '' S).Infinite
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  have hlarge :
      ∀ᶠ N in atTop ⊓ Filter.principal S,
        K < returnSelectedCount τ N :=
    hcount.eventually_gt_atTop K
  rw [eventually_inf_principal] at hlarge
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hlarge
  obtain ⟨N, hNS, hNgt⟩ := hμ.1.exists_gt N0
  refine ⟨returnSelectedCount τ N, ?_, ?_⟩
  · exact ⟨N, hNS, rfl⟩
  · exact hN0 N (le_of_lt hNgt) hNS

/-- Exact selected-gap cylinder frequencies converge to the normalized
return-word cylinder mass. The word-count identity and positive
selected density supply the change of clock; P10 §3.3. -/
theorem selectedGapEmpirical_tendsto
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ)
    (hρ : 0 < returnGapOneMass μ)
    (m : ℕ) (d : ReturnGapTuple m) :
    Tendsto
      (fun N => selectedGapEmpirical τ N d)
      (atTop ⊓ Filter.principal S)
      (𝓝 (returnGapProbability μ d)) := by
  let F : Filter ℕ := atTop ⊓ Filter.principal S
  have hword :
      Tendsto
        (fun N => empiricalLaw (rangeIndicator τ) N
          (returnGapWordLength d) (returnGapWord d))
        F (𝓝 (returnGapMass μ d)) :=
    hμ.2 (returnGapWordLength d) (returnGapWord d)
  have hdensity :
      Tendsto
        (fun N : ℕ =>
          (returnSelectedCount τ N : ℝ) / (N : ℝ))
        F (𝓝 (returnGapOneMass μ)) :=
    returnSelectedCount_density_tendsto τ μ hμ
  have hquot :
      Tendsto
        (fun N =>
          empiricalLaw (rangeIndicator τ) N
            (returnGapWordLength d) (returnGapWord d) /
            ((returnSelectedCount τ N : ℝ) / (N : ℝ)))
        F (𝓝 (returnGapProbability μ d)) := by
    change Tendsto
      (fun N =>
        empiricalLaw (rangeIndicator τ) N
          (returnGapWordLength d) (returnGapWord d) /
          ((returnSelectedCount τ N : ℝ) / (N : ℝ)))
      F (𝓝 (returnGapMass μ d / returnGapOneMass μ))
    exact hword.div hdensity (ne_of_gt hρ)
  have hN :
      ∀ᶠ N : ℕ in F, 0 < N :=
    (eventually_gt_atTop (0 : ℕ)).filter_mono inf_le_left
  have heq :
      (fun N =>
        empiricalLaw (rangeIndicator τ) N
          (returnGapWordLength d) (returnGapWord d) /
          ((returnSelectedCount τ N : ℝ) / (N : ℝ))) =ᶠ[F]
      (fun N => selectedGapEmpirical τ N d) := by
    filter_upwards [hN] with N hn
    have hnreal : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    calc
      empiricalLaw (rangeIndicator τ) N
          (returnGapWordLength d) (returnGapWord d) /
          ((returnSelectedCount τ N : ℝ) / (N : ℝ)) =
        ((wordCount (rangeIndicator τ)
          (List.ofFn (returnGapWord d)) N : ℝ) / (N : ℝ)) /
          ((returnSelectedCount τ N : ℝ) / (N : ℝ)) := rfl
      _ = (wordCount (rangeIndicator τ)
          (List.ofFn (returnGapWord d)) N : ℝ) /
            (returnSelectedCount τ N : ℝ) :=
        div_div_div_cancel_right₀ hnreal _ _
      _ = selectedGapEmpirical τ N d :=
        (selectedGapEmpirical_eq_binary_count τ hτ N d).symm
  exact Tendsto.congr' heq hquot

/-- Total-variation convergence transfers the pointwise exact-return
limit to any fixed capped-gap fiber; Kamae (1973), P10 §3.4–3.5. -/
theorem cappedEmpirical_tendsto_selectedCutoff
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ)
    (hρ : 0 < returnGapOneMass μ)
    (L m : ℕ) (w : Fin m → Fin (L + 1)) :
    Tendsto
      (fun N =>
        empiricalLaw (cappedGap τ L)
          (returnSelectedCount τ N) m w)
      (atTop ⊓ Filter.principal S)
      (𝓝 ((inducedCappedLaw μ L hρ).law m w)) := by
  let F : Filter ℕ := atTop ⊓ Filter.principal S
  let E : Set (ReturnGapTuple m) := returnGapCapFiber L w
  have hsum :
      ∀ᶠ N : ℕ in F,
        Summable (fun d : ReturnGapTuple m =>
          selectedGapEmpirical τ N d) :=
    Filter.Eventually.of_forall
      (fun N => selectedGapEmpirical_summable τ N m)
  have htotal :
      ∀ᶠ N : ℕ in F,
        (∑' d : ReturnGapTuple m,
          selectedGapEmpirical τ N d) = 1 := by
    filter_upwards
      [returnSelectedCount_eventually_pos τ μ hμ hρ] with N hN
    exact selectedGapEmpirical_total τ hN m
  have hsubset :
      Tendsto
        (fun N : ℕ =>
          countableSetMass (selectedGapEmpirical τ N) E)
        F (𝓝 (countableSetMass (returnGapProbability μ) E)) :=
    countableProbability_subset_tendsto
      (fun N d => selectedGapEmpirical τ N d)
      (fun d : ReturnGapTuple m => returnGapProbability μ d)
      (fun N d => selectedGapEmpirical_nonneg τ N d)
      (fun d => returnGapProbability_nonneg μ hρ d)
      hsum (returnGapProbability_summable μ hρ m)
      htotal (returnGapProbability_total μ hρ m)
      (fun d => selectedGapEmpirical_tendsto τ hτ μ hμ hρ m d) E
  have hfun :
      (fun N : ℕ =>
        empiricalLaw (cappedGap τ L)
          (returnSelectedCount τ N) m w) =
      (fun N : ℕ =>
        countableSetMass (selectedGapEmpirical τ N) E) := by
    funext N
    exact cappedEmpirical_eq_gapFiberMass τ hτ L N m w
  rw [← inducedCappedRaw_eq_countableSetMass μ hρ L m w] at hsubset
  rw [← inducedCappedLaw_law μ L hρ m w] at hsubset
  rw [hfun]
  exact hsubset

/-- The first clause of Kamae (1973), Lemma 4.2: any positive-density
stationary binary limit profile induces the corresponding capped-gap
finite-alphabet profile along selected cutoffs; P10 §5. -/
theorem cappedGap_induced_profile
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {S : Set ℕ} (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ)
    (hρ : 0 < returnGapOneMass μ)
    (L : ℕ) :
    IsLimitProfile (cappedGap τ L)
      (returnSelectedCutoffs τ S)
      (inducedCappedLaw μ L hρ) := by
  refine ⟨returnSelectedCutoffs_infinite τ μ hμ hρ, ?_⟩
  intro m w
  exact tendsto_on_below_id_image
    (fun K => empiricalLaw (cappedGap τ L) K m w)
    (returnSelectedCount τ)
    (returnSelectedCount_le τ)
    (cappedEmpirical_tendsto_selectedCutoff τ hτ μ hμ hρ L m w)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnSelectedCount_density_tendsto
#print axioms Agafonov.Kamae1973.returnSelectedCount_eventually_pos
#print axioms Agafonov.Kamae1973.returnSelectedCutoffs_infinite
#print axioms Agafonov.Kamae1973.selectedGapEmpirical_tendsto
#print axioms Agafonov.Kamae1973.cappedEmpirical_eq_gapFiberMass
#print axioms Agafonov.Kamae1973.inducedCappedRaw_eq_countableSetMass
#print axioms Agafonov.Kamae1973.cappedEmpirical_tendsto_selectedCutoff
#print axioms Agafonov.Kamae1973.tendsto_on_below_id_image
#print axioms Agafonov.Kamae1973.cappedGap_induced_profile
