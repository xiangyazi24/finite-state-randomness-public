module
public import Agafonov.Algthermo.Energy.ExpectedChannelRates
public import Agafonov.Algthermo.Energy.ChannelLengthBound
public import Agafonov.Algthermo.Energy.ReturnLengthMoments
public import Agafonov.Algthermo.Energy.ReturnPlantingLaw
public import Agafonov.Algthermo.Energy.ReturnOrbitCuts
@[expose] public section

/-!
# Expected orbit rates under the return law

The expected orbit energies in §4 of *Partition functions of finite-state
energies and loss of normality* approach linear functions with bounded
error at every positive return count.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology

/-- Every genuine return orbit has a limiting expected rate per return,
and the same cut loss bounds its finite-length error. -/
theorem returnOrbit_expectedRate {b d : ℕ} (M : WeightedEdges b d)
    (hb : 2 ≤ b) (hM : M.Complete) (mode : EnergyAggregation) {J : Finset (Fin d)}
    {v : List (Fin b)} (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (C : ↥(M.columnClusters J v)) :
    let u := fun n => returnExpectation v n (M.orbitEnergy mode J (M.returnOrbit J v C.val))
    ∃ a K : ℝ, 0 ≤ K ∧ Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a) ∧
      ∀ n : ℕ, (n : ℝ) * a ≤ u n ∧ u n ≤ (n : ℝ) * a + K := by
  let R := {y : List (Fin b) // FirstReturnWord v y}
  let O := M.returnOrbit J v C.val
  let F (Y : List R) := M.orbitEnergy mode J O (Y.map Subtype.val).flatten
  have hF : PlantingLengthBound (fun x : R => (x.val.length : ℝ)) F := by
    simpa only [F, O, zero_mul, sub_zero] using
      centeredReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv C 0
  have hzero : F [] = 0 := rfl
  obtain ⟨K, hK, hcut⟩ := exists_returnOrbitEnergy_cut M mode hJ hv
  have hconcat (U V : List R) :
      F (U ++ V) ≤ F U + F V ∧ F U + F V ≤ F (U ++ V) + K := by
    have ht (Y : List R) (y : List (Fin b)) (hy : y ∈ Y.map Subtype.val) :
        FirstReturnWord v y := by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact x.property
    simpa only [F, O, List.map_append] using
      hcut C (U.map Subtype.val) (V.map Subtype.val) (ht U) (ht V)
  let hL := firstReturnWeight_length_summable hb hv.1
  obtain ⟨a, ha, hbound⟩ := expectedChannelRate_bounds
    (returnPlantingLaw hb hv.1 hL) F hF hzero K hconcat
  have he (n : ℕ) : plantingWeightedExpect (List.replicate n (returnPlantingLaw hb hv.1 hL)) F =
      returnExpectation v n (M.orbitEnergy mode J O) :=
    (returnExpectation_eq_plantingWeightedExpect hb hv.1 hL n (M.orbitEnergy mode J O) hF).symm
  exact ⟨a,K,hK,by simpa only [he] using ha,fun n => by simpa only [he] using hbound n⟩

end Agafonov.Algthermo.Energy
