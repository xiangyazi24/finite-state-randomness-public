module
public import Agafonov.Algthermo.Heads.FairRootFiber
@[expose] public section

/-!
# Stopped replay through a finite interface

In *Selection-based multi-head Kamae–Weiss* (§§3.9.2–3), a stopped
prefix reveals a finite interface and may depend on the observed
source vector. For each interface, the joint mass of the vector
and the stopped prefixes is bounded by the vector's fair mass.
This permits averaging the suffix test without conditioning the
observed vector on the interface.
-/

namespace Agafonov.Algthermo.Heads

open Function MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Fraction of finite binary vectors accepting the given test. -/
def rootTestFraction {n : ℕ} (test : (Fin n → Fin 2) → Prop) : ℝ≥0∞ :=
  ((Finset.univ.filter test).card : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^n

/-- Disjoint stopped events contained in one initial event can be
replayed through a finite interface. Each tested continuation uses
an injective fresh vector of addresses, which can vary with the
stopped word. The observed vector is fair on the initial event. -/
theorem stoppedReplay_event_le {I U E : Type*} [DecidableEq I] [Countable U] [Fintype E]
    (base : Set (I → Fin 2)) (baseReads : Finset I)
    (hbase : ∀ x y : I → Fin 2, (∀ i ∈ baseReads, x i = y i) → (x ∈ base ↔ y ∈ base))
    (stopped : U → Set (I → Fin 2)) (queries : U → Finset I)
    (hstop : ∀ u x y, (∀ i ∈ queries u, x i = y i) → (x ∈ stopped u ↔ y ∈ stopped u))
    (hle : ∀ u, stopped u ⊆ base) (hdisj : Pairwise (Disjoint on stopped))
    (interface : U → E) {d n : ℕ} (a : Fin d → I)
    (ha : Function.Injective a) (haBase : ∀ i, a i ∉ baseReads)
    (fresh : U → Fin n → I) (hfresh : ∀ u, Function.Injective (fresh u))
    (hfs : ∀ u j, fresh u j ∉ queries u)
    (hfa : ∀ u j i, fresh u j ≠ a i)
    (test : E → (Fin d → Fin 2) → (Fin n → Fin 2) → Prop) :
    fairRootLaw I {x | ∃ u, x ∈ stopped u ∧
      test (interface u) (fun i => x (a i)) (fun j => x (fresh u j))} ≤
      fairRootLaw I base*((2 : ℝ≥0∞)⁻¹)^d*
        (∑ e : E, ∑ v : Fin d → Fin 2, rootTestFraction (test e v)) := by
  let μ := fairRootLaw I
  let V (v : Fin d → Fin 2) : Set (I → Fin 2) := {x | ∀ i, x (a i) = v i}
  let Row (u : U) (v : Fin d → Fin 2) :=
    stopped u ∩ V v ∩ {x | test (interface u) v (fun j => x (fresh u j))}
  let Ue (e : E) := {u : U // interface u = e}
  let Event (e : E) (v : Fin d → Fin 2) : Set (I → Fin 2) := ⋃ u : Ue e, Row u.val v
  have hEq : {x | ∃ u, x ∈ stopped u ∧
      test (interface u) (fun i => x (a i)) (fun j => x (fresh u j))} =
      ⋃ e : E, ⋃ v : Fin d → Fin 2, Event e v := by
    ext x
    simp only [Event,Row,V,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨u,hu,ht⟩
      exact ⟨interface u,fun i => x (a i),⟨u,rfl⟩,⟨hu,fun _ => rfl⟩,ht⟩
    · rintro ⟨e,v,u,⟨hu,hv⟩,ht⟩
      exact ⟨u.val,hu,(funext hv).symm ▸ ht⟩
  have hfinite (u : U) (v : Fin d → Fin 2) (x y : I → Fin 2)
      (hxy : ∀ i ∈ queries u ∪ Finset.univ.image a, x i = y i) :
      x ∈ stopped u ∩ V v ↔ y ∈ stopped u ∩ V v := by
    refine and_congr (hstop u x y (fun i hi => hxy i (Finset.mem_union_left _ hi))) ?_
    have hread (i : Fin d) : x (a i) = y (a i) :=
      hxy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [V,Set.mem_ofPred_eq,hread]
  have hrow (u : U) (v : Fin d → Fin 2) :
      μ (Row u v) = μ (stopped u ∩ V v)*rootTestFraction (test (interface u) v) := by
    apply fairRoot_finiteEvent_test (queries u ∪ Finset.univ.image a) _ (hfinite u v) (fresh u) (hfresh u)
    intro j h
    rcases Finset.mem_union.mp h with h | h
    · exact hfs u j h
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
      exact hfa u j i he.symm
  have hone (e : E) (v : Fin d → Fin 2) :
      μ (Event e v) ≤ μ base*((2 : ℝ≥0∞)⁻¹)^d * rootTestFraction (test e v) := by
    have hd : Pairwise (Disjoint on fun u : Ue e => stopped u.val ∩ V v) := by
      intro u w h
      exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        (hdisj (fun he => h (Subtype.ext he)))
    have hm (u : Ue e) : MeasurableSet (stopped u.val ∩ V v) :=
      measurableSet_of_finite_root_read _ _ (hfinite u.val v)
    have hsum : (∑' u : Ue e, μ (stopped u.val ∩ V v)) ≤ μ (base ∩ V v) := by
      rw [← measure_iUnion hd hm]
      exact measure_mono (Set.iUnion_subset (fun u x hx => ⟨hle u.val hx.1,hx.2⟩))
    calc
      _ ≤ ∑' u : Ue e, μ (Row u.val v) := measure_iUnion_le _
      _ = (∑' u : Ue e, μ (stopped u.val ∩ V v))*rootTestFraction (test e v) := by
        simp_rw [hrow]
        have he (u : Ue e) : interface u.val = e := u.property
        simp_rw [he,ENNReal.tsum_mul_right]
      _ ≤ μ (base ∩ V v)*rootTestFraction (test e v) :=
        by gcongr
      _ = _ := by
        rw [show μ (base ∩ V v) = μ base*((2 : ℝ≥0∞)⁻¹)^d from
          fairRoot_finiteEvent_word baseReads base hbase a v ha haBase]
  rw [hEq]
  calc
    _ ≤ ∑ e : E, ∑ v : Fin d → Fin 2, μ (Event e v) := by
      exact (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum (fun e _ => measure_iUnion_fintype_le _ _))
    _ ≤ ∑ e : E, ∑ v : Fin d → Fin 2,
        μ base*((2 : ℝ≥0∞)⁻¹)^d*rootTestFraction (test e v) :=
      Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun v _ => hone e v))
    _ = _ := by simp_rw [← Finset.mul_sum]; rfl

end
end Agafonov.Algthermo.Heads
