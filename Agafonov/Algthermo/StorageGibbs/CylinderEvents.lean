module
public import Agafonov.Algthermo.StorageGibbs.SuppressionEnergy
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
@[expose] public section

/-!
# Finite cylinder events in the full shift

Finite-coordinate probability estimates and approximation by cylinder
events are used for lower mixing in *Gibbs-generic likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators

/-- The event determined by a word at the beginning of a tape. -/
def wordCylinder {b : ℕ} (w : List (Fin b)) : Set (ℕ → Fin b) :=
  {x | prefixList x w.length = w}

/-- The initial finite tuple of coordinates of a tape. -/
def prefixTuple {b : ℕ} (n : ℕ) (x : ℕ → Fin b) : Fin n → Fin b :=
  fun i => x i

/-- A finite-coordinate event is specified by its allowed initial tuples. -/
def tupleEvent {b : ℕ} {n : ℕ} (S : Finset (Fin n → Fin b)) : Set (ℕ → Fin b) :=
  {x | prefixTuple n x ∈ S}

/-- A word cylinder is the fiber of the tuple with the same coordinates. -/
theorem wordCylinder_ofFn {b n : ℕ} (w : Fin n → Fin b) :
    wordCylinder (List.ofFn w) = tupleEvent {w} := by
  ext x
  simp only [wordCylinder, tupleEvent, Set.mem_ofPred_eq, Finset.mem_singleton,
    List.length_ofFn, prefixList, List.ofFn_inj]
  rfl

/-- Restricting a tuple to a shorter level preserves its initial coordinates. -/
theorem prefixTuple_castLE {b : ℕ} {n m : ℕ} (h : n ≤ m) (x : ℕ → Fin b) :
    (fun i : Fin n => prefixTuple m x (Fin.castLE h i)) = prefixTuple n x := rfl

/-- The first-coordinate tuple map is measurable. -/
theorem measurable_prefixTuple {b : ℕ} (n : ℕ) : Measurable (prefixTuple (b := b) n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

/-- A finite-coordinate event is Borel measurable. -/
theorem measurableSet_tupleEvent {b n : ℕ} (S : Finset (Fin n → Fin b)) :
    MeasurableSet (tupleEvent S) := by
  exact measurable_prefixTuple n S.finite_toSet.measurableSet

/-- Every word cylinder is Borel measurable. -/
theorem measurableSet_wordCylinder {b : ℕ} (w : List (Fin b)) : MeasurableSet (wordCylinder w) := by
  rw [← List.ofFn_get w, wordCylinder_ofFn]
  exact measurableSet_tupleEvent _

/-- Partitioning a finite-coordinate event into its disjoint word cylinders
gives the sum of their probabilities. -/
theorem measureReal_tupleEvent {b n : ℕ} (μ : Measure (ℕ → Fin b)) [IsFiniteMeasure μ]
    (S : Finset (Fin n → Fin b)) :
    (μ (tupleEvent S)).toReal = ∑ w ∈ S, cylinderProbability μ (List.ofFn w) := by
  have he : tupleEvent S = ⋃ w ∈ S, wordCylinder (List.ofFn w) := by
    ext x
    simp only [tupleEvent, wordCylinder_ofFn, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hw, he⟩ => he ▸ hw⟩
  rw [he]
  apply measureReal_biUnion_finset
  · intro u _ v _ h
    change Disjoint (wordCylinder (List.ofFn u)) (wordCylinder (List.ofFn v))
    rw [wordCylinder_ofFn, wordCylinder_ofFn]
    exact Set.disjoint_left.mpr (fun x hu hv =>
      h ((Finset.mem_singleton.mp hu).symm.trans (Finset.mem_singleton.mp hv)))
  · exact fun u _ => measurableSet_wordCylinder _
  · exact fun _ _ => measure_ne_top μ _

/-- The word cylinders generate the measurable space of a one-sided full shift. -/
theorem wordCylinders_generate {b : ℕ} :
    (inferInstance : MeasurableSpace (ℕ → Fin b)) =
      MeasurableSpace.generateFrom (Set.range (wordCylinder (b := b))) := by
  classical
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro E ⟨i, A, _, rfl⟩
    let S : Finset (Fin (i+1) → Fin b) :=
      Finset.univ.filter (fun w => w ⟨i, Nat.lt_succ_self i⟩ ∈ A)
    have h : (fun x : ℕ → Fin b => x i) ⁻¹' A =
        ⋃ w ∈ S, wordCylinder (List.ofFn w) := by
      ext x
      simp only [wordCylinder_ofFn, tupleEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_singleton, Set.mem_preimage]
      constructor
      · intro hx
        exact ⟨prefixTuple (i+1) x, by simpa [S, prefixTuple], rfl⟩
      · rintro ⟨w, hw, rfl⟩
        simpa [S, prefixTuple] using hw
    rw [h]
    exact MeasurableSet.iUnion (fun w => MeasurableSet.iUnion (fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨List.ofFn w, rfl⟩))
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨w, rfl⟩
    exact measurableSet_wordCylinder w

/-- Every event at one level is also a finite-coordinate event at each higher level. -/
theorem tupleEvent_refine {b n m : ℕ} (h : n ≤ m) (S : Finset (Fin n → Fin b)) :
    ∃ T : Finset (Fin m → Fin b), tupleEvent T = tupleEvent S := by
  classical
  refine ⟨Finset.univ.filter fun w => (fun i => w (Fin.castLE h i)) ∈ S, ?_⟩
  ext x
  simp [tupleEvent, prefixTuple_castLE]

/-- Finite-coordinate events approximate every measurable event in probability. -/
theorem tupleEvent_approx {b : ℕ} (μ : Measure (ℕ → Fin b)) [IsFiniteMeasure μ]
    (E : Set (ℕ → Fin b)) (hE : MeasurableSet E) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Finset (Fin n → Fin b)), (μ ((E \ tupleEvent S) ∪ (tupleEvent S \ E))).toReal < ε := by
  classical
  let A : Set (Set (ℕ → Fin b)) := {E | ∃ (n : ℕ) (S : Finset (Fin n → Fin b)), E = tupleEvent S}
  have hA : IsSetAlgebra A := by
    constructor
    · exact ⟨0, ∅, by ext x; simp [tupleEvent]⟩
    · rintro E ⟨n,S,rfl⟩
      exact ⟨n, Finset.univ \ S, by ext x; simp [tupleEvent]⟩
    · rintro E F ⟨n,S,rfl⟩ ⟨m,T,rfl⟩
      obtain ⟨S', hS⟩ := tupleEvent_refine (le_max_left n m) S
      obtain ⟨T', hT⟩ := tupleEvent_refine (le_max_right n m) T
      refine ⟨max n m, S' ∪ T', ?_⟩
      rw [← hS, ← hT]
      ext x
      simp [tupleEvent]
  have hsub : Set.range (wordCylinder (b := b)) ⊆ A := by
    rintro _ ⟨w,rfl⟩
    exact ⟨w.length, {w.get}, by rw [← wordCylinder_ofFn, List.ofFn_get]⟩
  have hgen : (inferInstance : MeasurableSpace (ℕ → Fin b)) = MeasurableSpace.generateFrom A := by
    apply le_antisymm
    · rw [wordCylinders_generate]
      exact MeasurableSpace.generateFrom_mono hsub
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨n,S,rfl⟩
      exact measurableSet_tupleEvent S
  obtain ⟨F,hF,herr⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hA hgen).approx
      E hE (measure_ne_top μ E) ε hε
  obtain ⟨n,S,rfl⟩ := hF
  exact ⟨n,S,ENNReal.toReal_lt_of_lt_ofReal herr⟩

end Agafonov.Algthermo.StorageGibbs
