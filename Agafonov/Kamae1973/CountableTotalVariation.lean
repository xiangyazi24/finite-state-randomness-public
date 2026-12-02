import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Countable probability limits in total variation

Pointwise convergence of probability mass functions to a normalized,
summable limit implies convergence of their total variation and of their
mass on every subset. The finite-tail argument is the countable step
in Kamae (1973), Lemma 4.2, pp. 143–144, (4.25)–(4.26).
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The mass assigned by a real-valued series to a subset of its alphabet.
For probability laws the series is summable and nonnegative. -/
noncomputable def countableSetMass {α : Type*}
    (p : α → ℝ) (E : Set α) : ℝ := by
  classical
  exact ∑' x : α, if x ∈ E then p x else 0

private theorem min_summable_of_summable
    {α : Type*} (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hs : Summable q) :
    Summable (fun x => min (p x) (q x)) := by
  exact Summable.of_nonneg_of_le
    (fun x => le_min (hp x) (hq x))
    (fun x => min_le_right _ _) hs

/-- The overlap of the moving and limiting masses tends to the
total limiting mass. This uses finite sets, not a uniform dominator
for the moving probability laws. -/
private theorem minimum_mass_tendsto
    {α ι : Type*} {F : Filter ι}
    (p : ι → α → ℝ) (q : α → ℝ)
    (hp : ∀ i x, 0 ≤ p i x)
    (hq : ∀ x, 0 ≤ q x)
    (hs : Summable q)
    (htotal : (∑' x : α, q x) = 1)
    (hpoint : ∀ x, Tendsto (fun i => p i x) F (𝓝 (q x))) :
    Tendsto (fun i => ∑' x : α, min (p i x) (q x))
      F (𝓝 1) := by
  classical
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hsum : HasSum q (1 : ℝ) := by
      rw [← htotal]
      exact hs.hasSum
    have hfin :
        Tendsto (fun s : Finset α => ∑ x ∈ s, q x)
          atTop (𝓝 (1 : ℝ)) := hsum
    obtain ⟨s, hspos⟩ :
        ∃ s : Finset α, b < ∑ x ∈ s, q x :=
      (hfin.eventually (Ioi_mem_nhds hb)).exists
    have hpartial :
        Tendsto
          (fun i : ι => ∑ x ∈ s, min (p i x) (q x))
          F (𝓝 (∑ x ∈ s, q x)) := by
      apply tendsto_finsetSum
      intro x _
      simpa only [min_self] using
        (hpoint x).min
          (tendsto_const_nhds :
            Tendsto (fun _ : ι => q x) F (𝓝 (q x)))
    have hevent :
        ∀ᶠ i in F, b < ∑ x ∈ s, min (p i x) (q x) :=
      hpartial.eventually (Ioi_mem_nhds hspos)
    filter_upwards [hevent] with i hi
    have hmin :
        Summable (fun x : α => min (p i x) (q x)) :=
      min_summable_of_summable (p i) q (hp i) hq hs
    exact lt_of_lt_of_le hi
      (sum_le_hasSum s
        (fun x _ => le_min (hp i x) (hq x))
        hmin.hasSum)
  · intro b hb
    refine Filter.Eventually.of_forall ?_
    intro i
    have hmin :
        Summable (fun x : α => min (p i x) (q x)) :=
      min_summable_of_summable (p i) q (hp i) hq hs
    have hle : (∑' x : α, min (p i x) (q x)) ≤ 1 := by
      calc
        (∑' x : α, min (p i x) (q x)) ≤
            ∑' x : α, q x :=
          hmin.tsum_le_tsum (fun x => min_le_right _ _) hs
        _ = 1 := htotal
    exact lt_of_le_of_lt hle hb

private theorem abs_sub_eq_sub_min (a b : ℝ) :
    |a - b| = (a + b) - (min a b + min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem absolute_difference_tsum
    {α : Type*} (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hps : Summable p) (hqs : Summable q)
    (hpone : (∑' x : α, p x) = 1)
    (hqone : (∑' x : α, q x) = 1) :
    (∑' x : α, |p x - q x|) =
      (2 : ℝ) -
        ((∑' x : α, min (p x) (q x)) +
          (∑' x : α, min (p x) (q x))) := by
  have hm : Summable (fun x : α => min (p x) (q x)) :=
    min_summable_of_summable p q hp hq hqs
  calc
    (∑' x : α, |p x - q x|) =
        ∑' x : α, ((p x + q x) -
          (min (p x) (q x) + min (p x) (q x))) := by
      apply tsum_congr
      intro x
      exact abs_sub_eq_sub_min (p x) (q x)
    _ = (∑' x : α, (p x + q x)) -
          (∑' x : α, (min (p x) (q x) + min (p x) (q x))) :=
      (hps.add hqs).tsum_sub (hm.add hm)
    _ = (2 : ℝ) -
          ((∑' x : α, min (p x) (q x)) +
            (∑' x : α, min (p x) (q x))) := by
      rw [hps.tsum_add hqs, hm.tsum_add hm, hpone, hqone]
      ring

/-- Discrete Scheffé theorem: pointwise convergence of normalized
countable probabilities gives convergence in total variation.
This is the countable interchange in Kamae (1973), Lemma 4.2,
pp. 143–144, (4.25)–(4.26). -/
theorem countableProbability_totalVariation_tendsto
    {α ι : Type*} [Countable α] {F : Filter ι}
    (p : ι → α → ℝ) (q : α → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_summable : ∀ᶠ i in F, Summable (p i))
    (hq_summable : Summable q)
    (hp_total : ∀ᶠ i in F, (∑' x : α, p i x) = 1)
    (hq_total : (∑' x : α, q x) = 1)
    (hpoint : ∀ x, Tendsto (fun i => p i x) F (𝓝 (q x))) :
    Tendsto
      (fun i => ∑' x : α, |p i x - q x|)
      F (𝓝 0) := by
  have hminimum :
      Tendsto (fun i => ∑' x : α, min (p i x) (q x))
        F (𝓝 (1 : ℝ)) :=
    minimum_mass_tendsto p q hp_nonneg hq_nonneg
      hq_summable hq_total hpoint
  have htwo :
      Tendsto (fun _ : ι => (2 : ℝ)) F (𝓝 (2 : ℝ)) :=
    tendsto_const_nhds
  have hlimit :
      Tendsto
        (fun i : ι => (2 : ℝ) -
          ((∑' x : α, min (p i x) (q x)) +
            (∑' x : α, min (p i x) (q x))))
        F (𝓝 0) := by
    have h := htwo.sub (hminimum.add hminimum)
    have heq : (2 : ℝ) - (1 + 1) = 0 := by norm_num
    rw [heq] at h
    exact h
  have heq :
      (fun i : ι => (2 : ℝ) -
        ((∑' x : α, min (p i x) (q x)) +
          (∑' x : α, min (p i x) (q x)))) =ᶠ[F]
      (fun i : ι => ∑' x : α, |p i x - q x|) := by
    filter_upwards [hp_summable, hp_total] with i hs hnorm
    exact (absolute_difference_tsum (p i) q
      (hp_nonneg i) hq_nonneg hs hq_summable
      hnorm hq_total).symm
  exact Tendsto.congr' heq hlimit

open Classical in
private theorem restricted_mass_summable
    {α : Type*} (p : α → ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hs : Summable p) (E : Set α) :
    Summable (fun x : α => if x ∈ E then p x else 0) := by
  classical
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro x
    by_cases hx : x ∈ E
    · simpa only [if_pos hx] using hp x
    · simp only [if_neg hx, le_refl]
  · intro x
    by_cases hx : x ∈ E
    · simp only [if_pos hx, le_refl]
    · simpa only [if_neg hx] using hp x

private theorem restricted_mass_abs_sub_le
    {α : Type*} (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hps : Summable p) (hqs : Summable q)
    (E : Set α) :
    |countableSetMass p E - countableSetMass q E| ≤
      ∑' x : α, |p x - q x| := by
  classical
  have hpE :
      Summable (fun x : α => if x ∈ E then p x else 0) :=
    restricted_mass_summable p hp hps E
  have hqE :
      Summable (fun x : α => if x ∈ E then q x else 0) :=
    restricted_mass_summable q hq hqs E
  have hdiff :
      Summable (fun x : α => if x ∈ E then p x - q x else 0) := by
    have heq :
        (fun x : α =>
          (if x ∈ E then p x else 0) -
            (if x ∈ E then q x else 0)) =
        (fun x : α => if x ∈ E then p x - q x else 0) := by
      funext x
      by_cases hx : x ∈ E
      · simp only [if_pos hx]
      · simp only [if_neg hx, sub_self]
    rw [← heq]
    exact hpE.sub hqE
  have habs : Summable (fun x : α => |p x - q x|) :=
    (hps.sub hqs).abs
  have hsumdiff :
      (∑' x : α, if x ∈ E then p x - q x else 0) =
        countableSetMass p E - countableSetMass q E := by
    unfold countableSetMass
    rw [← hpE.tsum_sub hqE]
    apply tsum_congr
    intro x
    by_cases hx : x ∈ E <;> simp [hx]
  have hupper :
      (∑' x : α, if x ∈ E then p x - q x else 0) ≤
        (∑' x : α, |p x - q x|) := by
    refine hdiff.tsum_le_tsum ?_ habs
    intro x
    by_cases hx : x ∈ E
    · simpa only [if_pos hx] using le_abs_self (p x - q x)
    · simpa only [if_neg hx] using abs_nonneg (p x - q x)
  have hlower :
      -(∑' x : α, |p x - q x|) ≤
        (∑' x : α, if x ∈ E then p x - q x else 0) := by
    have hle :
        (∑' x : α, -|p x - q x|) ≤
          (∑' x : α, if x ∈ E then p x - q x else 0) := by
      refine habs.neg.tsum_le_tsum ?_ hdiff
      intro x
      by_cases hx : x ∈ E
      · simpa only [if_pos hx] using neg_abs_le (p x - q x)
      · simpa only [if_neg hx] using
          (neg_nonpos.mpr (abs_nonneg (p x - q x)))
    simpa only [tsum_neg] using hle
  rw [hsumdiff] at hupper hlower
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Convergence of the probability of every subset follows from
total-variation convergence. This is the countable-fiber limit
in Kamae (1973), Lemma 4.2, pp. 143–144, (4.25)–(4.26). -/
theorem countableProbability_subset_tendsto
    {α ι : Type*} [Countable α] {F : Filter ι}
    (p : ι → α → ℝ) (q : α → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_summable : ∀ᶠ i in F, Summable (p i))
    (hq_summable : Summable q)
    (hp_total : ∀ᶠ i in F, (∑' x : α, p i x) = 1)
    (hq_total : (∑' x : α, q x) = 1)
    (hpoint : ∀ x, Tendsto (fun i => p i x) F (𝓝 (q x)))
    (E : Set α) :
    Tendsto
      (fun i => countableSetMass (p i) E)
      F (𝓝 (countableSetMass q E)) := by
  have htotal :=
    countableProbability_totalVariation_tendsto p q hp_nonneg
      hq_nonneg hp_summable hq_summable hp_total hq_total hpoint
  rw [Metric.tendsto_nhds] at htotal ⊢
  intro ε hε
  filter_upwards [htotal ε hε, hp_summable] with i hi hs
  have hnonneg : (0 : ℝ) ≤
      (∑' x : α, |p i x - q x|) :=
    tsum_nonneg (fun x => abs_nonneg (p i x - q x))
  have hsmall : (∑' x : α, |p i x - q x|) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hi
  have hbound :=
    restricted_mass_abs_sub_le (p i) q
      (hp_nonneg i) hq_nonneg hs hq_summable E
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hbound hsmall

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.countableProbability_totalVariation_tendsto
#print axioms Agafonov.Kamae1973.countableProbability_subset_tendsto
