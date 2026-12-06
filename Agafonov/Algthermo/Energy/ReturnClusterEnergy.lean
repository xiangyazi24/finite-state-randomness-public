module
public import Agafonov.Algthermo.Energy.ReturnOrbitKernel
public import Agafonov.Algthermo.Energy.ReturnOrbitCuts
public import Agafonov.Algthermo.Energy.ChannelLengthBound
@[expose] public section

/-!
# Energy from a starting return cluster

The channel cocycle in §4 of *Partition functions of finite-state energies
and loss of normality* starts in a specified column cluster. Its energy
across a cut uses the permuted cluster for the continuation. The
empty-return value is normalized to zero.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

/-- Return-concatenation size from a prescribed starting cluster. -/
noncomputable def returnClusterEnergy {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (J D : Finset (Fin d)) {v : List (Fin b)}
    (Y : List (ReturnLetter v)) : ℝ :=
  let w := (Y.map Subtype.val).flatten
  if w = [] then 0 else M.runSize mode w (fun x => x 0 ∈ D ∧ ∀ t, x t ∈ J)

private theorem returnClusterEnergy_nil {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (J D : Finset (Fin d)) {v : List (Fin b)} :
    returnClusterEnergy M mode J D ([] : List (ReturnLetter v)) = 0 := by
  simp [returnClusterEnergy]

private theorem returnWordConcat_ne_nil {b : ℕ} {v : List (Fin b)}
    (hv : v ≠ []) {Y : List (ReturnLetter v)} (hY : Y ≠ []) :
    (Y.map Subtype.val).flatten ≠ [] := by
  cases Y with
  | nil => exact (hY rfl).elim
  | cons y ys =>
      intro h
      exact firstReturnWord_ne_nil hv y.property (List.append_eq_nil_iff.mp h).1

/-- The cut loss is uniform for individual cluster energies, with the
destination of the first word used as the start of the second. -/
theorem exists_returnClusterEnergy_cut {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ↥(M.columnClusters J v)) (U V : List (ReturnLetter v))
      (D : ↥(M.returnOrbit J v C.val)),
      let a := returnClusterEnergy M mode J D.val U
      let b := returnClusterEnergy M mode J (returnOrbitWordAction M hJ hv C U D).val V
      let c := returnClusterEnergy M mode J D.val (U ++ V)
      c ≤ a + b ∧ a + b ≤ c + K := by
  obtain ⟨K, hK, hc⟩ := exists_returnRunSize_cut M mode hJ hv
  refine ⟨K, hK, ?_⟩
  intro C U V D
  by_cases hu : U = []
  · subst U
    simp only [returnClusterEnergy_nil, List.nil_append, returnOrbitWordAction_nil,
      Equiv.refl_apply, zero_add, le_refl, true_and]
    exact le_add_of_nonneg_right hK
  by_cases hv' : V = []
  · subst V
    simp only [returnClusterEnergy_nil, List.append_nil, add_zero, le_refl, true_and]
    exact le_add_of_nonneg_right hK
  let X := U.map Subtype.val
  let Y := V.map Subtype.val
  have hx : ∀ u ∈ X, FirstReturnWord v u := by
    intro u hu'
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu'
    exact x.property
  have hxn : X ≠ [] := fun h => hu (List.map_eq_nil_iff.mp h)
  obtain ⟨u, huf⟩ := returnFlatten_exists_markerSuffix X hxn hx
  have hσ := returnWordClusterAction_spec M hJ hv U
  have hτ := returnWordClusterAction_spec M hJ hv V
  let D' : ↥(M.columnClusters J v) := ⟨D.val, (Finset.mem_filter.mp D.property).1⟩
  have h := hc u Y.flatten _ _ (huf ▸ hσ) hτ D'
  have hdst : (returnWordClusterAction M hJ hv U D').val =
      (returnOrbitWordAction M hJ hv C U D).val := rfl
  have hU0 := returnWordConcat_ne_nil hv.1 hu
  have hV0 := returnWordConcat_ne_nil hv.1 hv'
  have hUV0 := returnWordConcat_ne_nil (Y := U ++ V) hv.1
    (fun h => hu (List.append_eq_nil_iff.mp h).1)
  rw [List.map_append, List.flatten_append] at hUV0
  simp only [returnClusterEnergy, List.map_append, List.flatten_append,
    ite_eq_right hU0, ite_eq_right hV0, ite_eq_right hUV0]
  let run (S : Finset (Fin d)) (w : List (Fin b)) :=
    M.runSize mode w (fun q => q 0 ∈ S ∧ ∀ t, q t ∈ J)
  let E := (returnOrbitWordAction M hJ hv C U D).val
  change run D.val (((U ++ V).map Subtype.val).flatten) ≤
    run D.val X.flatten + run E Y.flatten ∧
    run D.val X.flatten + run E Y.flatten ≤
      run D.val (((U ++ V).map Subtype.val).flatten) + K
  have hword : ((U ++ V).map Subtype.val).flatten = X.flatten ++ Y.flatten := by
    simp only [List.map_append, List.flatten_append, X, Y]
  rw [congrArg (run D.val) hword]
  rw [← huf, hdst] at h
  exact h

/-- The orbit energy is the uniform mean of its individual cluster
energies. -/
theorem orbitEnergy_eq_mean_returnClusterEnergy {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (J : Finset (Fin d)) (O : Finset (Finset (Fin d)))
    {v : List (Fin b)} (hv : v ≠ []) (Y : List (ReturnLetter v)) :
    M.orbitEnergy mode J O (Y.map Subtype.val).flatten =
      (∑ D : ↥O, returnClusterEnergy M mode J D.val Y) / (O.card : ℝ) := by
  by_cases hY : Y = []
  · subst Y
    simp [WeightedEdges.orbitEnergy, returnClusterEnergy]
  have hw := returnWordConcat_ne_nil hv hY
  have hempty : ((Y.map Subtype.val).flatten).isEmpty = false := List.isEmpty_eq_false_iff.mpr hw
  simp only [WeightedEdges.orbitEnergy, returnClusterEnergy, hempty, Bool.false_eq_true,
    ite_false, ite_eq_right hw, Finset.univ_eq_attach]
  congr 1
  exact (Finset.sum_attach O (fun D => M.runSize mode (Y.map Subtype.val).flatten
    (fun q => q 0 ∈ D ∧ ∀ t, q t ∈ J))).symm

end Agafonov.Algthermo.Energy
