module
public import Agafonov.Algthermo.StorageGibbs.CylinderEvents
@[expose] public section

/-!
# Identification and domination by word cylinders

Cylinder comparison in *Gibbs-generic likelihood ratios*, §2,
extends to absolute continuity by finite-event approximation.
Word cylinders also determine every finite measure on the shift.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped ENNReal

private theorem prefixList_agree_restrict {b m n : ℕ} (hmn : m ≤ n) {x y : ℕ → Fin b}
    (h : prefixList x n = prefixList y n) :
    prefixList x m = prefixList y m := by
  apply congrArg List.ofFn
  funext i
  exact congrFun (List.ofFn_injective h) (Fin.castLE hmn i)

private theorem wordCylinder_subset {b : ℕ} {u v : List (Fin b)} {z : ℕ → Fin b}
    (hu : z ∈ wordCylinder u) (hv : z ∈ wordCylinder v)
    (hlen : u.length ≤ v.length) : wordCylinder v ⊆ wordCylinder u := by
  intro x hx
  exact (prefixList_agree_restrict hlen (hx.trans hv.symm)).trans hu

/-- Agreement on all word cylinder masses implies equality of finite measures. -/
theorem wordCylinder_measure_ext {b : ℕ} (μ ν : Measure (ℕ → Fin b))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w, cylinderProbability μ w = cylinderProbability ν w) : μ = ν := by
  apply MeasureTheory.ext_of_generate_finite (Set.range (wordCylinder (b := b)))
    wordCylinders_generate
  · rintro E ⟨u,rfl⟩ F ⟨v,rfl⟩ hne
    obtain ⟨z,hu,hv⟩ := hne
    rcases le_total u.length v.length with hle | hle
    · exact ⟨v, (Set.inter_eq_right.mpr (wordCylinder_subset hu hv hle)).symm⟩
    · exact ⟨u, (Set.inter_eq_left.mpr (wordCylinder_subset hv hu hle)).symm⟩
  · rintro E ⟨w,rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp (h w)
  · have he : wordCylinder ([] : List (Fin b)) = Set.univ := by
      ext x
      simp [wordCylinder]
    have hh := h []
    change (μ (wordCylinder [])).toReal = (ν (wordCylinder [])).toReal at hh
    rw [he] at hh
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hh

/-- A fixed upper bound on all cylinder likelihood ratios implies
absolute continuity on the full measurable space. -/
theorem absolutelyContinuous_of_cylinder_le {b : ℕ} (μ ν : Measure (ℕ → Fin b))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ w, cylinderProbability ν w ≤ C * cylinderProbability μ w) : ν ≪ μ := by
  intro E hE
  let A := toMeasurable μ E
  have hm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA : μ A = 0 := (measure_toMeasurable (μ := μ) E).trans hE
  suffices hν : ν A = 0 from measure_mono_null (subset_toMeasurable _ _) hν
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν A) (by simp : (0 : ℝ≥0∞) ≠ ⊤)).mp
  rw [ENNReal.toReal_zero]
  apply le_antisymm _ ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(C+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨n,S,hS⟩ := tupleEvent_approx (μ+ν) A hm ε hε
  let W := tupleEvent S
  have hμ : μ ≤ μ+ν := le_add_of_nonneg_right bot_le
  have hν : ν ≤ μ+ν := le_add_of_nonneg_left bot_le
  have hM (α : Measure (ℕ → Fin b)) (ha : α ≤ μ+ν) {B : Set (ℕ → Fin b)}
      (hB : B ⊆ (A \ W) ∪ (W \ A)) : (α B).toReal ≤ ε :=
    (ENNReal.toReal_mono (measure_ne_top (μ+ν) _) ((ha B).trans (measure_mono hB))).trans hS.le
  have hCover {B F : Set (ℕ → Fin b)} : B ⊆ F ∪ (B \ F) := by
    intro x hx
    by_cases he : x ∈ F
    · exact Or.inl he
    · exact Or.inr ⟨hx,he⟩
  have hWμ : (μ W).toReal ≤ ε := by
    have hu : (μ W).toReal ≤ (μ A).toReal + (μ (W \ A)).toReal :=
      (measureReal_mono hCover).trans (measureReal_union_le A (W \ A))
    rw [hA, ENNReal.toReal_zero, zero_add] at hu
    exact hu.trans (hM μ hμ Set.subset_union_right)
  have hWν : (ν W).toReal ≤ C * (μ W).toReal := by
    simp only [W, measureReal_tupleEvent, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => h _
  have hUpper : (ν A).toReal ≤ C*ε + ε := by
    refine ((measureReal_mono hCover).trans (measureReal_union_le W (A \ W))).trans ?_
    exact add_le_add (hWν.trans (mul_le_mul_of_nonneg_left hWμ hC))
      (hM ν hν Set.subset_union_left)
  have hl : C*ε+ε = δ := by
    calc
      _ = (C+1)*ε := by ring
      _ = _ := by
        change (C+1)*(δ/(C+1)) = δ
        exact mul_div_cancel₀ _ (by positivity)
  rw [zero_add]
  exact hUpper.trans_eq hl

end Agafonov.Algthermo.StorageGibbs
