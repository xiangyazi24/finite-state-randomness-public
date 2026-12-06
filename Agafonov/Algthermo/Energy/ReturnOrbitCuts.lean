module
public import Agafonov.Algthermo.Energy.MatrixChannelCut
public import Agafonov.Algthermo.Energy.TropicalChannelCut
public import Agafonov.Algthermo.Energy.OrbitEnergy
public import Agafonov.Algthermo.Energy.ReturnOrbitAction
@[expose] public section

/-!
# Quasi-additivity of return-orbit energies

The bounded channel cuts in §4 of *Partition functions of finite-state
energies and loss of normality* pass to the average over each return
orbit. The first word permutes the orbit, so the average of the
continuation energies has the original orbit indexing.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped Classical

/-- A nonempty concatenation of first-return words ends in the marker. -/
theorem returnFlatten_exists_markerSuffix {b : ℕ} {v : List (Fin b)}
    (Y : List (List (Fin b))) (hne : Y ≠ []) (hY : ∀ y ∈ Y, FirstReturnWord v y) :
    ∃ u, Y.flatten = u ++ v := by
  induction Y with
  | nil => exact (hne rfl).elim
  | cons y Y ih =>
    by_cases hy : Y = []
    · subst Y
      obtain ⟨u, hu⟩ := (hY y List.mem_cons_self).1
      exact ⟨u, by simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hu⟩
    · obtain ⟨u, hu⟩ := ih hy (fun z hz => hY z (List.mem_cons_of_mem _ hz))
      refine ⟨y ++ u, ?_⟩
      change y ++ Y.flatten = (y ++ u) ++ v
      rw [hu, List.append_assoc]

/-- Either aggregation mode has a uniform bound on the return cut loss. -/
theorem exists_returnRunSize_cut {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u w : List (Fin b))
      (σ τ : Equiv.Perm ↥(M.columnClusters J v)),
      IsReturnPermutation M J v (u ++ v) σ → IsReturnPermutation M J v w τ →
      ∀ C : ↥(M.columnClusters J v),
        let a := M.runSize mode (u ++ v) (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J)
        let b := M.runSize mode w (fun q => q 0 ∈ (σ C).val ∧ ∀ t, q t ∈ J)
        let c := M.runSize mode ((u ++ v) ++ w) (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J)
        c ≤ a + b ∧ a + b ≤ c + K := by
  cases mode with
  | matrixProduct => exact exists_matrixRunSize_cut M hJ hv
  | tropical => exact exists_tropicalRunSize_cut M hJ hv

/-- On return concatenations, each orbit energy is subadditive, with a
bounded loss in the reverse inequality. The bound is uniform over the
orbits of the specified component. -/
theorem exists_returnOrbitEnergy_cut {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ↥(M.columnClusters J v)) (U V : List (List (Fin b))),
      (∀ y ∈ U, FirstReturnWord v y) → (∀ y ∈ V, FirstReturnWord v y) →
      let O := M.returnOrbit J v C.val
      let a := M.orbitEnergy mode J O U.flatten
      let b := M.orbitEnergy mode J O V.flatten
      let c := M.orbitEnergy mode J O (U ++ V).flatten
      c ≤ a + b ∧ a + b ≤ c + K := by
  obtain ⟨K, hK, hcut⟩ := exists_returnRunSize_cut M mode hJ hv
  refine ⟨K, hK, ?_⟩
  intro C U V hU hV
  let O := M.returnOrbit J v C.val
  have hO : O.Nonempty := ⟨C.val, returnOrbit_self_mem M hJ hv C⟩
  by_cases hu : U = []
  · subst U
    change M.orbitEnergy mode J O V.flatten ≤ 0 + M.orbitEnergy mode J O V.flatten ∧
      0 + M.orbitEnergy mode J O V.flatten ≤ M.orbitEnergy mode J O V.flatten + K
    simpa only [zero_add] using And.intro
      (le_refl (M.orbitEnergy mode J O V.flatten)) (le_add_of_nonneg_right hK)
  by_cases hw : V = []
  · subst V
    simp only [List.append_nil]
    change M.orbitEnergy mode J O U.flatten ≤ M.orbitEnergy mode J O U.flatten + 0 ∧
      M.orbitEnergy mode J O U.flatten + 0 ≤ M.orbitEnergy mode J O U.flatten + K
    simpa only [add_zero] using And.intro
      (le_refl (M.orbitEnergy mode J O U.flatten)) (le_add_of_nonneg_right hK)
  obtain ⟨u, huf⟩ := returnFlatten_exists_markerSuffix U hu hU
  obtain ⟨w, hwf⟩ := returnFlatten_exists_markerSuffix V hw hV
  have huf0 : U.flatten ≠ [] := by
    rw [huf]
    exact fun h => hv.1 (List.append_eq_nil_iff.mp h).2
  have hwf0 : V.flatten ≠ [] := by
    rw [hwf]
    exact fun h => hv.1 (List.append_eq_nil_iff.mp h).2
  obtain ⟨σ, hσ⟩ := exists_returnConcatenationPermutation M hJ hv U hU
  obtain ⟨τ, hτ⟩ := exists_returnConcatenationPermutation M hJ hv V hV
  let σO := returnOrbitPermutation M hJ hv C U hU σ hσ
  have hσ' : IsReturnPermutation M J v (u ++ v) σ := huf ▸ hσ
  change M.orbitEnergy mode J O (U ++ V).flatten ≤
      M.orbitEnergy mode J O U.flatten + M.orbitEnergy mode J O V.flatten ∧
    M.orbitEnergy mode J O U.flatten + M.orbitEnergy mode J O V.flatten ≤
      M.orbitEnergy mode J O (U ++ V).flatten + K
  rw [List.flatten_append]
  apply orbitEnergy_cut_of_runSize M mode J O hO U.flatten V.flatten huf0 hwf0 σO K
  intro D
  let D' : ↥(M.columnClusters J v) := ⟨D.val, (Finset.mem_filter.mp D.property).1⟩
  have h := hcut u V.flatten σ τ hσ' hτ D'
  rw [← huf] at h
  exact h

end Agafonov.Algthermo.Energy
