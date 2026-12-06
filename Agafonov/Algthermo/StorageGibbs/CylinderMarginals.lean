module
public import Agafonov.Algthermo.StorageGibbs.GibbsErgodicity
@[expose] public section

/-!
# Prefix and suffix cylinder marginals

The exponential tilt for nonmatching classes in
*Gibbs-generic likelihood ratios*, §3, evaluates block scores using
both finite marginals of the stationary reference law.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators

/-- The total mass of extensions of a fixed prefix is its cylinder probability. -/
theorem cylinderProbability_sum_suffix {b n m : ℕ}
    (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ] (u : Fin n → Fin b) :
    (∑ v : Fin m → Fin b, cylinderProbability μ (List.ofFn u ++ List.ofFn v)) =
      cylinderProbability μ (List.ofFn u) := by
  classical
  have h := tupleEvent_inter_preimage ({u} : Finset (Fin n → Fin b)) (Finset.univ : Finset (Fin m → Fin b))
  rw [show tupleEvent (Finset.univ : Finset (Fin m → Fin b)) = Set.univ by ext z; simp [tupleEvent],
    Set.preimage_univ, Set.inter_univ, ← wordCylinder_ofFn] at h
  have hμ := congrArg (fun E => (μ E).toReal) h
  rw [measureReal_tupleEvent, Finset.sum_map, Finset.product_eq_sprod,
    Finset.sum_product, Finset.sum_singleton] at hμ
  change _ = ∑ v : Fin m → Fin b, cylinderProbability μ (List.ofFn (Fin.append u v)) at hμ
  simp only [List.ofFn_fin_append] at hμ
  exact hμ.symm

/-- Under stationarity, summing over possible prepended words gives the
probability of the retained suffix cylinder. -/
theorem cylinderProbability_sum_prefix {b n m : ℕ}
    (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (tapeShift 1) μ μ) (v : Fin m → Fin b) :
    (∑ u : Fin n → Fin b, cylinderProbability μ (List.ofFn u ++ List.ofFn v)) =
      cylinderProbability μ (List.ofFn v) := by
  classical
  have h := tupleEvent_inter_preimage (Finset.univ : Finset (Fin n → Fin b)) ({v} : Finset (Fin m → Fin b))
  rw [show tupleEvent (Finset.univ : Finset (Fin n → Fin b)) = Set.univ by ext z; simp [tupleEvent],
    Set.univ_inter, ← wordCylinder_ofFn] at h
  have hs : MeasurePreserving (tapeShift n) μ μ := by
    rw [← shift_iterate_one]
    exact hμ.iterate n
  have hμ' := congrArg (fun E => (μ E).toReal) h
  rw [hs.measure_preimage (measurableSet_wordCylinder _).nullMeasurableSet,
    measureReal_tupleEvent, Finset.sum_map, Finset.product_eq_sprod, Finset.sum_product] at hμ'
  simp only [Finset.sum_singleton] at hμ'
  change _ = ∑ u : Fin n → Fin b, cylinderProbability μ (List.ofFn (Fin.append u v)) at hμ'
  simp only [List.ofFn_fin_append] at hμ'
  exact hμ'.symm

end Agafonov.Algthermo.StorageGibbs
