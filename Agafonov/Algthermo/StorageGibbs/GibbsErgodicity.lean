module
public import Agafonov.Algthermo.StorageGibbs.CylinderEvents
public import Mathlib.Dynamics.Ergodic.Ergodic
@[expose] public section

/-!
# Lower mixing and ergodicity of the Gibbs reference law

The lower cylinder product inequality in *Gibbs-generic likelihood
ratios*, §2, implies a uniform lower bound for two successive
finite-coordinate events. Approximation in measure gives ergodicity.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory Filter
open scoped BigOperators

private theorem prefixTuple_add {b n m : ℕ} (x : ℕ → Fin b) :
    prefixTuple (n+m) x = Fin.append (prefixTuple n x) (prefixTuple m (tapeShift n x)) := by
  apply List.ofFn_injective
  rw [List.ofFn_fin_append]
  exact prefix_add x n m

/-- A restriction of successive finite tuples is their concatenation event. -/
theorem tupleEvent_inter_preimage {b n m : ℕ}
    (S : Finset (Fin n → Fin b)) (T : Finset (Fin m → Fin b)) :
    tupleEvent S ∩ tapeShift n ⁻¹' tupleEvent T =
      tupleEvent ((S.product T).map (Fin.appendEquiv (α := Fin b) n m).toEmbedding) := by
  classical
  rw [Finset.product_eq_sprod]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, tupleEvent, Set.mem_ofPred_eq, Finset.mem_map,
    Finset.mem_product]
  rw [prefixTuple_add x]
  constructor
  · intro h
    exact ⟨(prefixTuple n x,prefixTuple m (tapeShift n x)),h,rfl⟩
  · rintro ⟨⟨u,v⟩,huv,he⟩
    change (Fin.appendEquiv (α := Fin b) n m) (u,v) =
      (Fin.appendEquiv (α := Fin b) n m) (prefixTuple n x,prefixTuple m (tapeShift n x)) at he
    obtain ⟨hu,hv⟩ := Prod.mk.inj (Equiv.injective _ he)
    simpa only [hu,hv] using huv

/-- A lower cylinder product bound extends to consecutive finite-coordinate events. -/
theorem tupleEvent_lower_product {b n m : ℕ} (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (D : ℝ) (hP : ∀ u v, cylinderProbability μ u * cylinderProbability μ v / D ≤
      cylinderProbability μ (u ++ v))
    (S : Finset (Fin n → Fin b)) (T : Finset (Fin m → Fin b)) :
    (μ (tupleEvent S)).toReal * (μ (tupleEvent T)).toReal / D ≤
      (μ (tupleEvent S ∩ tapeShift n ⁻¹' tupleEvent T)).toReal := by
  rw [tupleEvent_inter_preimage, measureReal_tupleEvent, measureReal_tupleEvent, measureReal_tupleEvent,
    Finset.sum_map, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro v _
  change _ ≤ cylinderProbability μ (List.ofFn (Fin.append u v))
  rw [List.ofFn_fin_append]
  exact hP _ _

/-- Shifting repeatedly by one gives the coordinate shift by that many places. -/
theorem shift_iterate_one {b : ℕ} (n : ℕ) :
    (tapeShift (b := b) 1)^[n] = tapeShift n := by
  induction n with
  | zero => funext x i; simp [tapeShift]
  | succ n ih =>
      funext x i
      rw [Function.iterate_succ_apply, ih]
      simp only [tapeShift]
      congr 1
      omega

/-- Positivity of a common lower cylinder product constant forces every
strictly invariant measurable event to have probability zero or one. -/
theorem ergodic_of_cylinder_lower_product {b : ℕ} (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hs : MeasurePreserving (tapeShift 1) μ μ) (D : ℝ) (hD : 0 < D)
    (hP : ∀ u v, cylinderProbability μ u * cylinderProbability μ v / D ≤
      cylinderProbability μ (u ++ v)) :
    Ergodic (tapeShift 1) μ := by
  apply Ergodic.of_preimage_eq hs
  intro E hE hInv
  rw [eventuallyEmptyOrUniv_iff']
  by_contra h
  push Not at h
  have hE₀ : (μ E).toReal ≠ 0 := by
    intro hz
    have hnull : μ E = 0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E)
      (by simp : (0 : ENNReal) ≠ ⊤)).mp (by simpa using hz)
    exact h.1 (ae_eq_empty.mpr hnull)
  have hF₀ : (μ Eᶜ).toReal ≠ 0 := by
    intro hz
    have hnull : μ Eᶜ = 0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ Eᶜ)
      (by simp : (0 : ENNReal) ≠ ⊤)).mp (by simpa using hz)
    exact h.2 (ae_eq_univ.mpr hnull)
  let a := (μ E).toReal
  let f := (μ Eᶜ).toReal
  have ha : 0 < a := lt_of_le_of_ne ENNReal.toReal_nonneg hE₀.symm
  have hf : 0 < f := lt_of_le_of_ne ENNReal.toReal_nonneg hF₀.symm
  let ε := min (min a f / 2) (a*f/(16*D))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεa : ε ≤ a/2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hεf : ε ≤ f/2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨n,S,hS⟩ := tupleEvent_approx μ E hE ε hε
  obtain ⟨m,T,hT⟩ := tupleEvent_approx μ Eᶜ hE.compl ε hε
  let W := tupleEvent S
  let Z := tupleEvent T
  have hmW := measurableSet_tupleEvent S
  have hMeasZ := measurableSet_tupleEvent T
  have hShift : MeasurePreserving (tapeShift n) μ μ := by
    rw [← shift_iterate_one]
    exact hs.iterate n
  have hInv' : tapeShift n ⁻¹' E = E := by
    rw [← shift_iterate_one]
    exact Function.IsFixedPt.preimage_iterate hInv n
  have hInv'' : tapeShift n ⁻¹' Eᶜ = Eᶜ := by
    rw [Set.preimage_compl, hInv']
  have hS₁ : (μ (E \ W)).toReal ≤ ε :=
    (measureReal_mono Set.subset_union_left).trans hS.le
  have hS₂ : (μ (W \ E)).toReal ≤ ε :=
    (measureReal_mono Set.subset_union_right).trans hS.le
  have hT₁ : (μ (Eᶜ \ Z)).toReal ≤ ε :=
    (measureReal_mono Set.subset_union_left).trans hT.le
  have hT₂ : (μ (Z \ Eᶜ)).toReal ≤ ε :=
    (measureReal_mono Set.subset_union_right).trans hT.le
  have hsubcover {U V : Set (ℕ → Fin b)} : U ⊆ V ∪ (U \ V) := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    · exact Or.inr ⟨hx,hv⟩
  have hw : a/2 ≤ (μ W).toReal := by
    have hu : a ≤ (μ W).toReal + (μ (E \ W)).toReal :=
      (measureReal_mono hsubcover).trans (measureReal_union_le W (E \ W))
    linarith only [hu,hS₁,hεa]
  have hz : f/2 ≤ (μ Z).toReal := by
    have hu : f ≤ (μ Z).toReal + (μ (Eᶜ \ Z)).toReal :=
      (measureReal_mono hsubcover).trans (measureReal_union_le Z (Eᶜ \ Z))
    linarith only [hu,hT₁,hεf]
  have hlow := (div_le_div_of_nonneg_right
    (mul_le_mul hw hz (by positivity) ENNReal.toReal_nonneg) hD.le).trans
    (tupleEvent_lower_product μ D hP S T)
  have hsub : W ∩ tapeShift n ⁻¹' Z ⊆ (W \ E) ∪ tapeShift n ⁻¹' (Z \ Eᶜ) := by
    intro x hx
    by_cases he : x ∈ E
    · right
      refine ⟨hx.2, ?_⟩
      change x ∉ tapeShift n ⁻¹' Eᶜ
      rw [hInv'']
      simpa using he
    · exact Or.inl ⟨hx.1, he⟩
  have hhigh :
      (μ (W ∩ tapeShift n ⁻¹' Z)).toReal ≤ 2*ε := by
    apply (measureReal_mono hsub).trans
    calc
      _ ≤ (μ (W \ E)).toReal + (μ (tapeShift n ⁻¹' (Z \ Eᶜ))).toReal := measureReal_union_le _ _
      _ = _ + (μ (Z \ Eᶜ)).toReal := by
        rw [hShift.measure_preimage (hMeasZ.diff hE.compl).nullMeasurableSet]
      _ ≤ _ := by linarith only [hS₂,hT₂]
  have hab := hlow.trans (hhigh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)))
  have hpos := mul_pos ha hf
  apply not_le_of_gt _ hab
  field_simp [hD.ne']
  nlinarith only [hpos]

end Agafonov.Algthermo.StorageGibbs
