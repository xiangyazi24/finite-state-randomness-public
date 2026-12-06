module
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
@[expose] public section

/-!
# Capital bounds on eligible old views

The non-contact estimate of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) conditions on old flags in addition to the old trailing
windows. Only eligible views have a fair leader law. Their total
probability is at most one, which is enough for the usual finite
replay Markov bound.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- A fixed starting configuration has a Markov bound on the
eligible event if each eligible old view gives a uniform leader
word. The old view can contain extra coordinates used by the test. -/
theorem blockTrace_tail_of_eligible_view {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → ℕ → Fin 2)
    (X : Ω → A) (hX : Measurable X) (eligible : A → Prop)
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (s : Fin q)
    (p : Fin k → ℕ) (N L : ℕ) (T : ℝ) (hT : 0 < T)
    (view : A → ↥(oldReadWindow N L p) → Fin 2)
    (hview : ∀ ω i, view (X ω) i = x ω i.val)
    (hfair : ∀ v, eligible v → ∀ w : Fin L → Fin 2,
      μ {ω | X ω = v ∧ (fun i : Fin L => x ω (N+i.val)) = w} =
        μ {ω | X ω = v} * ((2 : ℝ≥0∞)⁻¹)^L) :
    μ {ω | eligible (X ω) ∧ T ≤ (blockTrace G (prefixList (x ω) N) s p
      (prefixList (fun i => x ω (N+i)) L)).factors.prod} ≤ ENNReal.ofReal (1/T) := by
  let Y (ω : Ω) (i : Fin L) := x ω (N+i.val)
  let pad (v : A) (t : ℕ) : Fin 2 := if ht : t ∈ oldReadWindow N L p then view v ⟨t,ht⟩ else 0
  let bad (v : A) := (Finset.univ : Finset (Fin L → Fin 2)).filter (fun w =>
    T ≤ (blockTrace G (prefixList (pad v) N) s p (List.ofFn w)).factors.prod)
  let row (v : A) : Set Ω := {ω | X ω = v}
  let E (v : A) (w : Fin L → Fin 2) : Set Ω := {ω | X ω = v ∧ Y ω = w}
  have hrows (ω : Ω) :
      (blockTrace G (prefixList (x ω) N) s p (List.ofFn (Y ω))).factors =
        (blockTrace G (prefixList (pad (X ω)) N) s p (List.ofFn (Y ω))).factors := by
    apply (blockTrace_local G (prefixList (x ω) N) (prefixList (pad (X ω)) N)
      (by simp) s p (List.ofFn (Y ω)) ?_).2.2
    intro i t ht hleft hright
    have hmem : t ∈ oldReadWindow N L p := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by simpa using ht), i, hleft, ?_⟩
      simpa using hright
    simp [prefixList,pad,hmem,hview]
  have he : {ω | eligible (X ω) ∧ T ≤ (blockTrace G (prefixList (x ω) N) s p
      (prefixList (fun i => x ω (N+i)) L)).factors.prod} =
      ⋃ v ∈ Finset.univ.filter eligible, ⋃ w ∈ bad v, E v w := by
    ext ω
    simp only [E,Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
    change (eligible (X ω) ∧ T ≤ (blockTrace G (prefixList (x ω) N) s p
      (List.ofFn (Y ω))).factors.prod) ↔ _
    rw [hrows]
    constructor
    · rintro ⟨hel,hT'⟩
      exact ⟨X ω,hel,Y ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT'⟩,rfl,rfl⟩
    · rintro ⟨v,hel,w,hw,hv,hy⟩
      rw [hv,hy]
      exact ⟨hel,(Finset.mem_filter.mp hw).2⟩
  have hunion : (⋃ v ∈ (Finset.univ : Finset A), row v) = Set.univ := by
    ext ω
    simp [row]
  have hdis : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint row := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun ω ha hb => hab (ha.symm.trans hb))
  have hmass : (∑ v, μ (row v)) = 1 := by
    rw [← measure_biUnion_finset hdis (fun v _ => hX (measurableSet_singleton v)),hunion,measure_univ]
  have hrow (v : A) (hel : eligible v) : μ (⋃ w ∈ bad v, E v w) ≤ μ (row v) * ENNReal.ofReal (1/T) := by
    calc
      _ ≤ ∑ w ∈ bad v, μ (E v w) := measure_biUnion_finset_le _ _
      _ = μ (row v) * ((bad v).card * ((2 : ℝ≥0∞)⁻¹)^L) := by
        simp only [E,row,Y,hfair v hel,Finset.sum_const,nsmul_eq_mul]
        ac_rfl
      _ ≤ _ := mul_le_mul_right
        (blockTrace_bad_fraction G (prefixList (pad v) N) s p L T hT) _
  rw [he]
  calc
    _ ≤ ∑ v ∈ Finset.univ.filter eligible, μ (⋃ w ∈ bad v, E v w) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ Finset.univ.filter eligible, μ (row v)*ENNReal.ofReal (1/T) :=
      Finset.sum_le_sum (fun v hv => hrow v (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v, μ (row v)*ENNReal.ofReal (1/T) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by rw [← Finset.sum_mul,hmass,one_mul]

end
end Agafonov.Algthermo.Heads
