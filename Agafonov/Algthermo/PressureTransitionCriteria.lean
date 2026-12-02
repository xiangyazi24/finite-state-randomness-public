import Agafonov.Algthermo.NormalPressureEquilibria
import Agafonov.Algthermo.PressureWordDeficits
import Agafonov.Algthermo.AutomatonEnergy

/-!
# Reduction of the finite-state pressure classification

For a linearly bounded subadditive word energy, all the generic
parts of the classification follow from two intrinsic conditions:
nonuniform coexistence at a positive endpoint, and a word lower
bound whenever a negative normal temperature exists.
-/

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- The exact transition contract reduces to coexistence at a positive
endpoint and the implication from one negative normal temperature
to the intrinsic wordwise lower bound. -/
theorem finiteStateTransitions_iff_endpoint_wordBound {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    FiniteStateTransitions A ↔
      (∀ c : ℝ, 0<c → IsGreatest (normalTemperatures A) c →
        ∃ μ, IsEnergyEquilibrium A c μ ∧ ¬IsUniformCylinderLaw μ) ∧
      ((∃ t : ℝ, t<0 ∧ t∈normalTemperatures A) →
        ∀ w : List (Fin b),uniformMeanEnergy A*(w.length : ℝ)≤A w) := by
  simp only [FiniteStateTransitions]
  constructor
  · rintro ⟨_,_,_,hcorner,_,hword,_⟩
    refine ⟨?_,hword.mp⟩
    intro c hc hgreat
    obtain ⟨_,_,μ,hμ,hnu,_⟩ := hcorner c hc hgreat
    exact ⟨μ,hμ,hnu⟩
  · rintro ⟨hpos,hneg⟩
    have he := allNegativeNormal_iff_wordBound hb A hA
    refine ⟨hA,normalTemperatures_positive_shape hb A hA,
      normalTemperatures_positive_unique hb A hA,?_,?_,?_,?_⟩
    · intro c hc hgreat
      obtain ⟨μ,hμ,hnu⟩ := hpos c hc hgreat
      exact normalEndpoint_of_nonuniformEquilibrium hb A hA c hc hgreat μ hμ hnu
    · constructor
      · intro h
        exact he.mpr (hneg h)
      · intro h
        exact ⟨-1,by norm_num,h (-1) (by norm_num)⟩
    · constructor
      · exact hneg
      · intro h
        exact ⟨-1,by norm_num,he.mpr h (-1) (by norm_num)⟩
    · intro h t ht
      exact negativeUnique_of_wordBound hb A hA (hneg h) t ht

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finiteStateTransitions_iff_endpoint_wordBound
