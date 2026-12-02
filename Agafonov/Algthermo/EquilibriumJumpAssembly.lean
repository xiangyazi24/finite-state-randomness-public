import Agafonov.Algthermo.GibbsBlockApproximation
import Agafonov.Algthermo.FiniteStateDimensionJump
import Agafonov.Algthermo.MatrixRunEnergy
import Agafonov.Algthermo.TropicalRunEnergy

/-!
# Equilibrium dimension at a pressure corner

The equilibrium existence assertion is independent of the endpoint
classification. For the dimension corollary only the strict positive
endpoint corner is needed from the finite-state pressure theorem.
-/

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- Completeness provides the word-energy assumptions in either
aggregation mode. -/
theorem completeAutomaton_wordEnergy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation) : IsWordEnergy (M.energy mode) := by
  cases mode with
  | matrixProduct => exact matrixWordEnergy M hM
  | tropical => exact WeightedEdges.tropical_isWordEnergy M hM

/-- Positive-temperature stationary equilibrium existence in both
finite-state energy models. -/
theorem completeAutomaton_equilibrium {b d : ℕ} (hb : 2 ≤ b)
    (M : WeightedEdges b d) (hM : M.Complete) (mode : EnergyAggregation)
    (β : ℝ) (hβ : 0 ≤ β) :
    ∃ μ, IsEnergyEquilibrium (M.energy mode) β μ :=
  positiveWordEnergy_equilibrium hb (M.energy mode) (completeAutomaton_wordEnergy M hM mode) β hβ

/-- Every nonnegative-temperature stationary equilibrium constructed
above has a realization by an actual equilibrium tape. -/
theorem completeAutomaton_equilibriumTape {b d : ℕ} (hb : 2 ≤ b)
    (M : WeightedEdges b d) (hM : M.Complete) (mode : EnergyAggregation)
    (β : ℝ) (hβ : 0 ≤ β) :
    ∃ x, IsEquilibriumSequence (M.energy mode) β x := by
  obtain ⟨μ, hμ⟩ := completeAutomaton_equilibrium hb M hM mode β hβ
  exact equilibriumLaw_realized (M.energy mode) β μ hμ

/-- The dimension corollary requires only a strict right pressure
derivative at finite positive normal endpoints. -/
theorem finiteStateDimensionJump_of_corner
    (hcorner : ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
      ∀ mode (c : ℝ), 0 < c → IsGreatest (normalTemperatures (M.energy mode)) c →
        ∃ r : ℝ, uniformMeanEnergy (M.energy mode) < r ∧
          HasDerivWithinAt (wordPressure (M.energy mode)) r (Set.Ici c) c) :
    FiniteStateDimensionJumpStatement := by
  intro b d hb M hM mode
  let A := M.energy mode
  have hA : IsWordEnergy A := completeAutomaton_wordEnergy M hM mode
  have hLaw (β : ℝ) (hβ : 0 < β) : ∃ μ, IsEnergyEquilibrium A β μ :=
    completeAutomaton_equilibrium hb M hM mode β hβ.le
  have hTape (β : ℝ) (hβ : 0 < β) : ∃ x, IsEquilibriumSequence A β x :=
    completeAutomaton_equilibriumTape hb M hM mode β hβ.le
  refine ⟨hTape, ?_⟩
  intro c hc hgreat
  obtain ⟨r, hr, hd⟩ := hcorner b d hb M hM mode c hc hgreat
  have hdEq : derivWithin (wordPressure A) (Set.Ici c) c = r :=
    hd.derivWithin (uniqueDiffWithinAt_Ici c)
  have hlog : 0 < logBits b := by
    have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    exact div_pos (Real.log_pos hbR) (Real.log_pos (by norm_num))
  let δ := c * (r - uniformMeanEnergy A)
  have hδ : 0 < δ := mul_pos hc (sub_pos.mpr hr)
  have hline : wordPressure A c = logBits b + c * uniformMeanEnergy A := hgreat.1
  have hnum : wordPressure A c - c * r = logBits b - δ := by
    rw [hline]
    dsimp only [δ]
    ring
  have hratio : (wordPressure A c - c * r)/logBits b = 1-δ/logBits b := by
    rw [hnum, sub_div, div_self hlog.ne']
  dsimp only
  rw [hdEq]
  change 0 < δ ∧ _
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro β hβ x hx
    have h := equilibriumDimension_endpoint_bound hb A hA c r hc hd β hβ x hx
    dsimp only at h
    rw [hratio] at h
    exact h
  · have h := equilibriumDimension_endpoint_limit hb A hA c r hc hd hTape
    dsimp only at h
    rw [hratio] at h
    exact h
  · obtain ⟨μ, hμ, hμent⟩ := equilibriumLaw_endpoint_entropy hb A hA c r hc hd hLaw
    exact ⟨μ, hμ, hμent.trans hnum⟩

/-- The two pressure classifications imply the dimension corollary
without a separate stationary existence or approximation premise. -/
theorem finiteStateDimensionJump_of_transitions
    (hmatrix : MatrixPressureTransitionsStatement)
    (htropical : TropicalPressureTransitionsStatement) :
    FiniteStateDimensionJumpStatement := by
  apply finiteStateDimensionJump_of_equilibriumExistence hmatrix htropical
  intro b d hb M hM mode β hβ
  exact completeAutomaton_equilibrium hb M hM mode β hβ.le

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.completeAutomaton_wordEnergy
#print axioms Agafonov.Algthermo.completeAutomaton_equilibrium
#print axioms Agafonov.Algthermo.completeAutomaton_equilibriumTape
#print axioms Agafonov.Algthermo.finiteStateDimensionJump_of_corner
#print axioms Agafonov.Algthermo.finiteStateDimensionJump_of_transitions
