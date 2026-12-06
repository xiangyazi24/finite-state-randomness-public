module
public import Agafonov.Algthermo.ParityLikelihoodContraction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Separation of initial parity phases

The square-root overlap of the two word laws decays geometrically.
This gives an almost-sure odds limit and a generic template.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

def parityLikelihoodOdds (p q : ℝ) (w : ParityLikelihoodWord) : ℝ :=
  parityWeight p q 1 w / parityWeight p q 0 w

def parityLikelihoodAffinity (p q : ℝ) : ℝ :=
  Real.sqrt ((1-p)*(1-q)) + Real.sqrt (p*q)

/-- Positivity proved directly from the recursive weight, so the
discrimination argument need not depend on the measure-construction leaf. -/
private theorem parityDisc_weight_pos
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (i : Fin 2) (w : ParityLikelihoodWord) :
    0 < parityWeight p q i w := by
  induction w generalizing i with
  | nil => exact zero_lt_one
  | cons a w ih =>
      change 0 < if a = 0 then _ else _
      split
      · apply mul_pos _ (ih _)
        split
        · exact sub_pos.mpr hp.2
        · exact sub_pos.mpr hq.2
      · apply mul_pos _ (ih _)
        split
        · exact hp.1
        · exact hq.1

theorem parityLikelihood_odds_pos
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (w : ParityLikelihoodWord) :
    0 < parityLikelihoodOdds p q w := by
  unfold parityLikelihoodOdds
  exact div_pos (parityDisc_weight_pos p q hp hq 1 w)
    (parityDisc_weight_pos p q hp hq 0 w)

-- The two square-root Bernoulli vectors have norm one.
-- Their squared distance is positive when p ≠ q.
theorem parityLikelihood_affinity_strict
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hne : p ≠ q) :
    0 ≤ parityLikelihoodAffinity p q ∧ parityLikelihoodAffinity p q < 1 := by
  have hp0 : 0 ≤ p := hp.1.le
  have hq0 : 0 ≤ q := hq.1.le
  have hp1 : 0 ≤ 1-p := sub_nonneg.mpr hp.2.le
  have hq1 : 0 ≤ 1-q := sub_nonneg.mpr hq.2.le
  have hdiff : Real.sqrt p ≠ Real.sqrt q := by
    intro he
    apply hne
    calc
      p = (Real.sqrt p)^2 := (Real.sq_sqrt hp0).symm
      _ = (Real.sqrt q)^2 := congrArg (fun x : ℝ => x^2) he
      _ = q := Real.sq_sqrt hq0
  have hdist : 0 < (Real.sqrt p - Real.sqrt q)^2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  unfold parityLikelihoodAffinity
  rw [Real.sqrt_mul hp1, Real.sqrt_mul hp0]
  nlinarith only [hdist,
    sq_nonneg (Real.sqrt (1-p) - Real.sqrt (1-q)),
    Real.sq_sqrt hp0, Real.sq_sqrt hq0,
    Real.sq_sqrt hp1, Real.sq_sqrt hq1]

-- The continuation phases stay opposite, also after a flip.
theorem parityLikelihood_affinity_cons
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (a : Fin 2) (w : ParityLikelihoodWord) :
    Real.sqrt (parityWeight p q 0 (a::w) * parityWeight p q 1 (a::w)) =
      (if a = 0 then Real.sqrt ((1-p)*(1-q)) else Real.sqrt (p*q)) *
      Real.sqrt (parityWeight p q 0 w * parityWeight p q 1 w) := by
  by_cases ha : a = 0
  · have he :
        parityWeight p q 0 (a::w) * parityWeight p q 1 (a::w) =
          ((1-p)*(1-q)) * (parityWeight p q 0 w * parityWeight p q 1 w) := by
      simp [parityWeight,ha]
      ring
    rw [ite_eq_left ha,he,Real.sqrt_mul
      (mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr hq.2.le))]
  · have he :
        parityWeight p q 0 (a::w) * parityWeight p q 1 (a::w) =
          (p*q) * (parityWeight p q 0 w * parityWeight p q 1 w) := by
      simp [parityWeight,ha]
      ring
    rw [ite_eq_right ha,he,Real.sqrt_mul (mul_nonneg hp.1.le hq.1.le)]

theorem parityLikelihood_affinity_sum
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (n : ℕ) :
    (∑ w : Fin n → Fin 2,
      Real.sqrt (parityWeight p q 0 (List.ofFn w) *
        parityWeight p q 1 (List.ofFn w))) =
      parityLikelihoodAffinity p q ^ n := by
  classical
  induction n with
  | zero => simp [parityWeight]
  | succ n ih =>
      let F : ParityLikelihoodWord → ℝ := fun w =>
        Real.sqrt (parityWeight p q 0 w * parityWeight p q 1 w)
      let c : Fin 2 → ℝ := fun a =>
        if a = 0 then Real.sqrt ((1-p)*(1-q)) else Real.sqrt (p*q)
      have htail : (∑ v : Fin n → Fin 2, F (List.ofFn v)) =
          parityLikelihoodAffinity p q ^ n := ih
      have hcons (a : Fin 2) (v : Fin n → Fin 2) :
          F (List.ofFn (Fin.cons a v)) = c a * F (List.ofFn v) := by
        dsimp only [F, c]
        rw [List.ofFn_cons, parityLikelihood_affinity_cons p q hp hq]
      have hc : (∑ a : Fin 2, c a) = parityLikelihoodAffinity p q :=
        (Fin.sum_univ_two c).trans (by simp [c, parityLikelihoodAffinity])
      calc
        (∑ w : Fin (n+1) → Fin 2, F (List.ofFn w)) =
            ∑ z : Fin 2 × (Fin n → Fin 2),
              F (List.ofFn (Fin.cons z.1 z.2)) :=
          ((Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp
            (fun w => F (List.ofFn w))).symm
        _ = ∑ a : Fin 2, ∑ v : Fin n → Fin 2, F (List.ofFn (Fin.cons a v)) :=
          Fintype.sum_prod_type
            (fun z : Fin 2 × (Fin n → Fin 2) => F (List.ofFn (Fin.cons z.1 z.2)))
        _ = ∑ a : Fin 2, c a * parityLikelihoodAffinity p q ^ n := by
          apply Finset.sum_congr rfl
          intro a _
          calc
            (∑ v : Fin n → Fin 2, F (List.ofFn (Fin.cons a v))) =
                ∑ v : Fin n → Fin 2, c a * F (List.ofFn v) :=
              Finset.sum_congr rfl (fun v _ => hcons a v)
            _ = c a * (∑ v : Fin n → Fin 2, F (List.ofFn v)) :=
              (Finset.mul_sum Finset.univ
                (fun v : Fin n → Fin 2 => F (List.ofFn v)) (c a)).symm
            _ = _ := congrArg (fun t : ℝ => c a * t) htail
        _ = (∑ a : Fin 2, c a) * parityLikelihoodAffinity p q ^ n :=
          (Finset.sum_mul Finset.univ c (parityLikelihoodAffinity p q ^ n)).symm
        _ = parityLikelihoodAffinity p q * parityLikelihoodAffinity p q ^ n :=
          congrArg (fun t : ℝ => t * parityLikelihoodAffinity p q ^ n) hc
        _ = _ := (pow_succ' _ _).symm

theorem parityLikelihood_odds_point_bound
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (w : ParityLikelihoodWord) (ε : ℝ) (hε : 0 < ε)
    (h : ε ≤ parityLikelihoodOdds p q w) :
    parityWeight p q 0 w ≤
      Real.sqrt (parityWeight p q 0 w * parityWeight p q 1 w) /
        Real.sqrt ε := by
  let A := parityWeight p q 0 w
  let B := parityWeight p q 1 w
  have hA : 0 < A := parityDisc_weight_pos p q hp hq 0 w
  have hB : ε * A ≤ B := (le_div_iff₀ hA).mp h
  have hmul : A*A*ε ≤ A*B := by
    calc
      A*A*ε = A*(ε*A) := by ring
      _ ≤ A*B := mul_le_mul_of_nonneg_left hB hA.le
  have hroot := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (mul_nonneg hA.le hA.le), Real.sqrt_mul_self hA.le] at hroot
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hε)).mpr hroot

-- Sum the pointwise bound over disjoint length-n cylinders.
theorem parityLikelihood_odds_tail
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (ν : Measure ParityLikelihoodTape) [IsProbabilityMeasure ν]
    (hν : ParityLikelihoodPhaseLaw p q 0 ν)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ν {x | ε ≤ parityLikelihoodOdds p q (prefixList x n)} ≤
      ENNReal.ofReal (parityLikelihoodAffinity p q ^ n / Real.sqrt ε) := by
  classical
  let S : Finset (Fin n → Fin 2) := Finset.univ.filter
    (fun f => ε ≤ parityLikelihoodOdds p q (List.ofFn f))
  have hE : {x : ParityLikelihoodTape | ε ≤ parityLikelihoodOdds p q (prefixList x n)} =
      ⋃ f ∈ S, parityCylinder (List.ofFn f) := by
    ext x
    constructor
    · intro hx
      let f : Fin n → Fin 2 := fun i => x i.val
      have hf : List.ofFn f = prefixList x n := rfl
      have hm : f ∈ S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [hf]
        exact hx
      have hc : x ∈ parityCylinder (List.ofFn f) := by
        change prefixList x (List.ofFn f).length = List.ofFn f
        rw [List.length_ofFn]
        exact hf.symm
      exact Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hm,hc⟩⟩
    · intro hx
      obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hm,hc⟩ := Set.mem_iUnion.mp hf
      have he : prefixList x n = List.ofFn f := by
        change prefixList x (List.ofFn f).length = List.ofFn f at hc
        simpa only [List.length_ofFn] using hc
      change ε ≤ parityLikelihoodOdds p q (prefixList x n)
      rw [he]
      exact (Finset.mem_filter.mp hm).2
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin n → Fin 2))
      (fun f => parityCylinder (List.ofFn f)) := by
    intro f _ g _ hfg
    apply Set.disjoint_left.mpr
    intro x hf hg
    change prefixList x (List.ofFn f).length = List.ofFn f at hf
    change prefixList x (List.ofFn g).length = List.ofFn g at hg
    rw [List.length_ofFn] at hf hg
    exact hfg (List.ofFn_injective (hf.symm.trans hg))
  have hmass (f : Fin n → Fin 2) :
      ν (parityCylinder (List.ofFn f)) =
        ENNReal.ofReal (parityWeight p q 0 (List.ofFn f)) := by
    have he := hν (List.ofFn f)
    change (ν (parityCylinder (List.ofFn f))).toReal = _ at he
    rw [← he,ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hnonneg (f : Fin n → Fin 2) :
      0 ≤ Real.sqrt (parityWeight p q 0 (List.ofFn f) *
        parityWeight p q 1 (List.ofFn f)) / Real.sqrt ε :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hE,measure_biUnion_finset hdisj
    (fun f _ => measurableSet_parityCylinder (List.ofFn f))]
  calc
    _ = ENNReal.ofReal (∑ f ∈ S, parityWeight p q 0 (List.ofFn f)) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun f _ => (parityDisc_weight_pos p q hp hq 0 (List.ofFn f)).le)]
      exact Finset.sum_congr rfl (fun f _ => hmass f)
    _ ≤ ENNReal.ofReal (∑ f ∈ S, Real.sqrt (parityWeight p q 0 (List.ofFn f) *
          parityWeight p q 1 (List.ofFn f)) / Real.sqrt ε) := by
      apply ENNReal.ofReal_le_ofReal
      apply Finset.sum_le_sum
      intro f hf
      exact parityLikelihood_odds_point_bound p q hp hq (List.ofFn f) ε hε
        (Finset.mem_filter.mp hf).2
    _ ≤ ENNReal.ofReal (∑ f : Fin n → Fin 2,
        Real.sqrt (parityWeight p q 0 (List.ofFn f) *
          parityWeight p q 1 (List.ofFn f)) / Real.sqrt ε) := by
      apply ENNReal.ofReal_le_ofReal
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun f _ _ => hnonneg f)
    _ = _ := by rw [← Finset.sum_div,parityLikelihood_affinity_sum p q hp hq n]

-- Use summability of geometric tails, ae_eventually_notMem,
-- and the countable thresholds 1/(j+1).
theorem parityLikelihood_odds_zero_ae
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hne : p ≠ q) (ν : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure ν] (hν : ParityLikelihoodPhaseLaw p q 0 ν) :
    ∀ᵐ x ∂ν, Tendsto (fun n => parityLikelihoodOdds p q (prefixList x n))
      atTop (𝓝 0) := by
  have hρ := parityLikelihood_affinity_strict p q hp hq hne
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ x ∂ν, ∀ᶠ n in atTop,
        parityLikelihoodOdds p q (prefixList x n) < ε := by
    have hs : Summable (fun n : ℕ =>
        parityLikelihoodAffinity p q ^ n / Real.sqrt ε) := by
      simpa only [div_eq_mul_inv] using
        (summable_geometric_of_lt_one hρ.1 hρ.2).mul_right (Real.sqrt ε)⁻¹
    have hsum :
        (∑' n : ℕ, ν {x | ε ≤ parityLikelihoodOdds p q (prefixList x n)}) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
        (tsum_le_tsum (fun n => parityLikelihood_odds_tail p q hp hq ν hν n ε hε))
    simpa only [Set.mem_ofPred_eq,not_le] using ae_eventually_notMem hsum
  let e (j : ℕ) : ℝ := 1/((j : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep (j : ℕ) : 0 < e j := by
    dsimp [e]
    positivity
  filter_upwards [ae_all_iff.mpr (fun j => htail (e j) (hep j))] with x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n =>
      ha.trans (parityLikelihood_odds_pos p q hp hq (prefixList x n)))
  · intro a ha
    obtain ⟨j,hj⟩ := (he.eventually (gt_mem_nhds ha)).exists
    exact (hx j).mono (fun _ hn => hn.trans hj)

-- A null set for the stationary mixture is null for its positive
-- phase-zero component. No equivalence of the pure-phase laws.
theorem parityLikelihood_mixture_ae_left
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (νA νB : Measure ParityLikelihoodTape) (P : ParityLikelihoodTape → Prop)
    (h : ∀ᵐ x ∂(parityLikelihoodMixture p q νA νB), P x) :
    ∀ᵐ x ∂νA, P x := by
  have hc : ENNReal.ofReal (q/(p+q)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hq.1 (add_pos hp.1 hq.1))).ne'
  have hac : νA ≪ parityLikelihoodMixture p q νA νB := by
    intro s hs
    change ENNReal.ofReal (q/(p+q)) * νA s +
      ENNReal.ofReal (p/(p+q)) * νB s = 0 at hs
    have hleft : ENNReal.ofReal (q/(p+q)) * νA s = 0 :=
      (add_eq_zero.mp hs).1
    exact (mul_eq_zero.mp hleft).resolve_left hc
  exact hac.ae_le h

theorem parityLikelihood_template_exists
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hne : p ≠ q) (νA νB : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure νA]
    (hA : ParityLikelihoodPhaseLaw p q 0 νA)
    (hgeneric : ∀ᵐ x ∂(parityLikelihoodMixture p q νA νB),
      CylinderGeneric (parityLikelihoodMixture p q νA νB) x) :
    ∃ y : ParityLikelihoodTape,
      CylinderGeneric (parityLikelihoodMixture p q νA νB) y ∧
      Tendsto (fun n => parityLikelihoodOdds p q (prefixList y n))
        atTop (𝓝 0) := by
  have hgen := parityLikelihood_mixture_ae_left p q hp hq νA νB
    (CylinderGeneric (parityLikelihoodMixture p q νA νB)) hgeneric
  have hz := parityLikelihood_odds_zero_ae p q hp hq hne νA hA
  exact (hgen.and hz).exists

end

end Agafonov.Algthermo
