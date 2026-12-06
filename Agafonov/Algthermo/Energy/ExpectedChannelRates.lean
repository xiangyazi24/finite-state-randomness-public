module
public import Agafonov.Algthermo.Energy.WeightedExpectation
public import Agafonov.Algthermo.Energy.QuasiadditiveRates
@[expose] public section

/-!
# Expected return-channel rates

The expected channel energy in §4 of *Partition functions of finite-state
energies and loss of normality* has the same cut loss as the pathwise
observable. Its linear approximation is uniform in the return count.
-/

namespace Agafonov.Algthermo.Energy

open Filter Topology

/-- A uniform cut loss persists under expectation over independent
blocks, giving a limiting rate and finite-length bounds. -/
theorem expectedChannelRate_bounds {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F)
    (hzero : F [] = 0) (K : ℝ)
    (hcut : ∀ u v, F (u ++ v) ≤ F u + F v ∧ F u + F v ≤ F (u ++ v) + K) :
    let u := fun n : ℕ => plantingWeightedExpect (List.replicate n p) F
    ∃ a : ℝ, Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a) ∧
      ∀ n : ℕ, (n : ℝ) * a ≤ u n ∧ u n ≤ (n : ℝ) * a + K := by
  let u := fun n : ℕ => plantingWeightedExpect (List.replicate n p) F
  let G := fun xs => -F xs + K
  have hneg : PlantingLengthBound ℓ (fun xs => -F xs) := by
    obtain ⟨C, D, h⟩ := hF
    exact ⟨C, D, fun xs => by simpa only [abs_neg] using h xs⟩
  have hG : PlantingLengthBound ℓ G := by
    obtain ⟨C, D, h⟩ := hF
    refine ⟨C + |K|, D, fun xs => ?_⟩
    calc
      |G xs| ≤ |F xs| + |K| := by
        simpa only [G, abs_neg] using abs_add_le (-F xs) K
      _ ≤ C + D * (xs.map ℓ).sum + |K| := add_le_add_left (h xs) _
      _ = _ := by ring
  have hEG (xs : List (PlantingLaw Ω ℓ)) :
      plantingWeightedExpect xs G = -(plantingWeightedExpect xs F) + K := by
    simp only [G, plantingWeightedExpect_add_const xs _ hneg,
      plantingWeightedExpect_neg]
  have hsub (n m : ℕ) : u (n + m) ≤ u n + u m := by
    change plantingWeightedExpect (List.replicate (n + m) p) F ≤ u n + u m
    rw [List.replicate_add]
    exact plantingWeightedExpect_cut F hF (fun x y => (hcut x y).1) _ _
  have hsuper (n m : ℕ) : u n + u m - K ≤ u (n + m) := by
    have hgCut (x y : List Ω) : G (x ++ y) ≤ G x + G y := by
      dsimp only [G]
      linarith only [(hcut x y).2]
    have hh := plantingWeightedExpect_cut G hG hgCut (List.replicate n p) (List.replicate m p)
    rw [← List.replicate_add, hEG, hEG, hEG] at hh
    change -(u (n+m)) + K ≤ -u n + K + (-u m + K) at hh
    linarith only [hh]
  exact quasiadditiveRate u hzero K hsub hsuper

end Agafonov.Algthermo.Energy
