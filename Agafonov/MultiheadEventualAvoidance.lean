import Mathlib.Probability.UniformOn
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.NormNum

/-!
# Eventual avoidance of summable Boolean-prefix events

Theorem 5.1 of *Multi-Head Finite-State Dimension*
(arXiv:2509.22912v2), and its finite-family hierarchy argument:
a summable family of bad Boolean prefix sets can be avoided
eventually by one infinite Boolean stream, simultaneously for
countably many families.

The single-family proof uses fair-coin product measure, its finite
cylinder evaluations, and the countable union bound. It does not
invoke a Borel-Cantelli theorem or assume independence of the bad
events. A quantitative selection of summable tails handles
countably many families.
-/

namespace Agafonov.MultiheadEventualAvoidance

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

/-- The length-n prefix of a Boolean stream. -/
def pfx (x : ℕ → Bool) (n : ℕ) : Fin n → Bool :=
  fun k => x k.val

/-- The fraction of finite Boolean words belonging to a finite set. -/
noncomputable def fraction (n : ℕ) (S : Finset (Fin n → Bool)) : ℝ :=
  (S.card : ℝ) / (2 : ℝ) ^ n

private theorem fraction_nonneg (n : ℕ) (S : Finset (Fin n → Bool)) :
    0 ≤ fraction n S := by
  unfold fraction
  positivity

/-- Streams whose length-n prefix is among the forbidden words. -/
def event (n : ℕ) (S : Finset (Fin n → Bool)) :
    Set (ℕ → Bool) :=
  {x | pfx x n ∈ S}

private noncomputable def bitLaw : Measure Bool :=
  uniformOn (Set.univ : Set Bool)

private instance : IsProbabilityMeasure bitLaw := by
  unfold bitLaw
  infer_instance

private noncomputable def fairLaw : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => bitLaw)

private instance : IsProbabilityMeasure fairLaw := by
  unfold fairLaw
  infer_instance

private theorem bitLaw_singleton (b : Bool) :
    bitLaw {b} = (2 : ℝ≥0∞)⁻¹ := by
  change uniformOn (Set.univ : Set Bool) {b} = _
  rw [uniformOn_univ]
  have hb : Fintype.card Bool = 2 := by decide
  rw [hb]
  simp

private def cylinder {n : ℕ} (w : Fin n → Bool) :
    Set (ℕ → Bool) := {x | ∀ k : Fin n, x k.val = w k}

private theorem cylinder_eq_pi {n : ℕ} (w : Fin n → Bool) :
    cylinder w =
      Set.pi (Finset.range n)
        (fun j : ℕ =>
          if h : j < n then ({w ⟨j, h⟩} : Set Bool) else Set.univ) := by
  ext x
  constructor
  · intro hx j hj
    have hj' : j < n := Finset.mem_range.mp hj
    change x j ∈
      (if h : j < n then ({w ⟨j, h⟩} : Set Bool) else Set.univ)
    rw [dif_pos hj']
    exact hx ⟨j, hj'⟩
  · intro hx j
    have h := hx j.val (Finset.mem_range.mpr j.isLt)
    simpa [j.isLt] using h

/-- A fully prescribed finite pfx has mass exactly 2^-n. -/
private theorem cylinder_mass {n : ℕ} (w : Fin n → Bool) :
    fairLaw (cylinder w) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  classical
  let B : ℕ → Set Bool :=
    fun j => if h : j < n then {w ⟨j, h⟩} else Set.univ
  have hbox : cylinder w = Set.pi (Finset.range n) B :=
    cylinder_eq_pi w
  calc
    fairLaw (cylinder w) =
        ∏ j ∈ Finset.range n, bitLaw (B j) := by
      rw [hbox]
      change (Measure.infinitePi (fun _ : ℕ => bitLaw))
        (Set.pi (Finset.range n) B) = _
      apply MeasureTheory.Measure.infinitePi_pi
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      change MeasurableSet
        (if h : j < n then ({w ⟨j, h⟩} : Set Bool) else Set.univ)
      rw [dif_pos hj']
      exact measurableSet_singleton _
    _ = ∏ _j ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      change bitLaw
        (if h : j < n then ({w ⟨j, h⟩} : Set Bool) else Set.univ) =
        (2 : ℝ≥0∞)⁻¹
      rw [dif_pos hj']
      exact bitLaw_singleton _
    _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by simp

private theorem event_eq_union (n : ℕ) (S : Finset (Fin n → Bool)) :
    event n S = ⋃ w ∈ S, cylinder w := by
  ext x
  simp only [event, Set.mem_setOf_eq, Set.mem_iUnion, cylinder]
  constructor
  · intro hx
    exact ⟨pfx x n, hx, fun _ => rfl⟩
  · rintro ⟨w, hw, heq⟩
    have h : pfx x n = w := funext heq
    simpa [h] using hw

/-- The mass of a forbidden pfx set is at most its finite
cardinality fraction. -/
private theorem event_mass_le (n : ℕ) (S : Finset (Fin n → Bool)) :
    fairLaw (event n S) ≤ ENNReal.ofReal (fraction n S) := by
  classical
  calc
    fairLaw (event n S) =
        fairLaw (⋃ w ∈ S, cylinder w) :=
      congrArg fairLaw (event_eq_union n S)
    _ ≤ ∑ w ∈ S, fairLaw (cylinder w) :=
      measure_biUnion_finset_le S (fun w => cylinder w)
    _ = (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ n := by
      simp [cylinder_mass, nsmul_eq_mul]
    _ = ENNReal.ofReal (fraction n S) := by
      unfold fraction
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv, ENNReal.inv_pow]

/-- A measurable set of mass below one cannot cover all streams. -/
private theorem exists_outside (A : Set (ℕ → Bool))
    (hA : fairLaw A < 1) : ∃ x : ℕ → Bool, x ∉ A := by
  classical
  by_contra hn
  have hall : A = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      by_contra hx
      exact hn ⟨x, hx⟩
  have huniv : fairLaw Set.univ = 1 := measure_univ
  rw [hall, huniv] at hA
  exact (lt_irrefl _) hA

/-- If the sum of the forbidden fractions is below one, some
stream avoids all the events, even at the earliest indices. -/
theorem avoidAll_of_tsum_lt_one
    (N : ℕ → ℕ)
    (Bad : (n : ℕ) → Finset (Fin (N n) → Bool))
    (hsum : Summable (fun n => fraction (N n) (Bad n)))
    (hlt : (∑' n, fraction (N n) (Bad n)) < 1) :
    ∃ x : ℕ → Bool, ∀ n, pfx x (N n) ∉ Bad n := by
  let E : ℕ → Set (ℕ → Bool) := fun n => event (N n) (Bad n)
  have hmass :
      fairLaw (⋃ n, E n) ≤
        ENNReal.ofReal (∑' n, fraction (N n) (Bad n)) := by
    calc
      fairLaw (⋃ n, E n) ≤ ∑' n, fairLaw (E n) :=
        measure_iUnion_le E
      _ ≤ ∑' n, ENNReal.ofReal (fraction (N n) (Bad n)) :=
        ENNReal.tsum_le_tsum (fun n => event_mass_le (N n) (Bad n))
      _ = ENNReal.ofReal (∑' n, fraction (N n) (Bad n)) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n => fraction_nonneg (N n) (Bad n)) hsum).symm
  have hreal :
      ENNReal.ofReal (∑' n, fraction (N n) (Bad n)) < 1 := by
    simpa using
      (ENNReal.ofReal_lt_ofReal_iff
        (by norm_num : (0 : ℝ) < 1)).2 hlt
  obtain ⟨x, hx⟩ := exists_outside (⋃ n, E n) (hmass.trans_lt hreal)
  refine ⟨x, ?_⟩
  intro n hbad
  apply hx
  exact Set.mem_iUnion.mpr ⟨n, hbad⟩

/-- A geometric budget that sums to one half over all families. -/
private noncomputable def quota (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ (i + 2)

private theorem quota_eq (i : ℕ) :
    quota i = (1 / 2 : ℝ) / 2 / (2 : ℝ) ^ i := by
  dsimp [quota]
  rw [pow_add]
  field_simp

private theorem quota_nonneg (i : ℕ) : 0 ≤ quota i := by
  unfold quota
  positivity

private theorem quota_pos (i : ℕ) : 0 < quota i := by
  unfold quota
  positivity

private theorem quota_summable : Summable quota := by
  have heq : quota =
      (fun i : ℕ => (1 / 2 : ℝ) / 2 / (2 : ℝ) ^ i) :=
    funext quota_eq
  rw [heq]
  exact summable_geometric_two' (1 / 2)

private theorem quota_tsum : (∑' i, quota i) = (1 / 2 : ℝ) := by
  simp_rw [quota_eq]
  exact tsum_geometric_two' (1 / 2)

/-- For any prescribed tail cutoffs with budgets 2^(-i-2),
one stream avoids every event beyond every cutoff. -/
theorem avoidBeyondCutoffs
    (N : ℕ → ℕ → ℕ)
    (Bad : (i n : ℕ) → Finset (Fin (N i n) → Bool))
    (hsum : ∀ i, Summable (fun n => fraction (N i n) (Bad i n)))
    (cutoff : ℕ → ℕ)
    (htail : ∀ i,
      (∑' n, fraction (N i (n + cutoff i)) (Bad i (n + cutoff i))) ≤
        1 / (2 : ℝ) ^ (i + 2)) :
    ∃ x : ℕ → Bool, ∀ i n, cutoff i ≤ n →
      pfx x (N i n) ∉ Bad i n := by
  let E : ℕ → Set (ℕ → Bool) :=
    fun i => ⋃ n : ℕ, event (N i (n + cutoff i)) (Bad i (n + cutoff i))
  have hmass (i : ℕ) :
      fairLaw (E i) ≤ ENNReal.ofReal (quota i) := by
    have hshift : Summable
        (fun n => fraction (N i (n + cutoff i)) (Bad i (n + cutoff i))) :=
      (summable_nat_add_iff (cutoff i)).2 (hsum i)
    calc
      fairLaw (E i) ≤
          ∑' n, fairLaw
            (event (N i (n + cutoff i)) (Bad i (n + cutoff i))) :=
        measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal
          (fraction (N i (n + cutoff i)) (Bad i (n + cutoff i))) :=
        ENNReal.tsum_le_tsum (fun n =>
          event_mass_le (N i (n + cutoff i)) (Bad i (n + cutoff i)))
      _ = ENNReal.ofReal
          (∑' n, fraction (N i (n + cutoff i)) (Bad i (n + cutoff i))) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n => fraction_nonneg _ _) hshift).symm
      _ ≤ ENNReal.ofReal (quota i) := by
        apply ENNReal.ofReal_mono
        simpa only [quota] using htail i
  have htotal :
      fairLaw (⋃ i, E i) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    calc
      fairLaw (⋃ i, E i) ≤ ∑' i, fairLaw (E i) :=
        measure_iUnion_le E
      _ ≤ ∑' i, ENNReal.ofReal (quota i) :=
        ENNReal.tsum_le_tsum hmass
      _ = ENNReal.ofReal (∑' i, quota i) :=
        (ENNReal.ofReal_tsum_of_nonneg quota_nonneg quota_summable).symm
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by rw [quota_tsum]
  have hstrict : fairLaw (⋃ i, E i) < 1 := by
    exact lt_of_le_of_lt htotal (by norm_num)
  obtain ⟨x, hx⟩ := exists_outside (⋃ i, E i) hstrict
  refine ⟨x, ?_⟩
  intro i n hn hbad
  obtain ⟨t, rfl⟩ : ∃ t, n = t + cutoff i :=
    ⟨n - cutoff i, (Nat.sub_add_cancel hn).symm⟩
  apply hx
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  apply Set.mem_iUnion.mpr
  refine ⟨t, ?_⟩
  exact hbad

/-- Summability gives suitable cutoffs for every family and
therefore one stream that eventually avoids them all. -/
theorem avoidEventually
    (N : ℕ → ℕ → ℕ)
    (Bad : (i n : ℕ) → Finset (Fin (N i n) → Bool))
    (hsum : ∀ i, Summable (fun n => fraction (N i n) (Bad i n))) :
    ∃ x : ℕ → Bool, ∀ i, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      pfx x (N i n) ∉ Bad i n := by
  have hcut (i : ℕ) :
      ∃ n₀ : ℕ,
        (∑' n, fraction (N i (n + n₀)) (Bad i (n + n₀))) ≤
          1 / (2 : ℝ) ^ (i + 2) := by
    have ht :
        Tendsto
          (fun n₀ => ∑' n, fraction (N i (n + n₀)) (Bad i (n + n₀)))
          atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n => fraction (N i n) (Bad i n))
    obtain ⟨n₀, hn₀⟩ :=
      ((tendsto_order.1 ht).2 (quota i) (quota_pos i)).exists
    refine ⟨n₀, ?_⟩
    simpa only [quota] using hn₀.le
  choose cutoff htail using hcut
  obtain ⟨x, hx⟩ := avoidBeyondCutoffs N Bad hsum cutoff htail
  exact ⟨x, fun i => ⟨cutoff i, fun n hn => hx i n hn⟩⟩

end Agafonov.MultiheadEventualAvoidance

#print axioms Agafonov.MultiheadEventualAvoidance.avoidAll_of_tsum_lt_one
#print axioms Agafonov.MultiheadEventualAvoidance.avoidBeyondCutoffs
#print axioms Agafonov.MultiheadEventualAvoidance.avoidEventually
