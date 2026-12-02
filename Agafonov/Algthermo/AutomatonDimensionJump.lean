import Agafonov.Algthermo.EquilibriumJumpAssembly
import Agafonov.Algthermo.MatrixComponentCover
import Agafonov.Algthermo.TropicalPressureEnvelope

/-!
# Dimension jumps for complete weighted automata

The support graph is independent of the aggregation mode. A positive
returning matrix entry has all its intermediate states in the same
strongly connected class. Restricting to that class preserves the
entry, including its multiplicity of legal runs. The component pressure
cover supplies the positive endpoint corner in either aggregation
mode, which suffices for the equilibrium dimension corollary.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem matrixEdge_hasWeight {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (a : Fin b) (q : Fin d)
    (hp : 0 < matrixEdgeMass M p a q) :
    (M.weight p a q).isSome = true := by
  cases he : M.weight p a q with
  | none => simp [matrixEdgeMass, he] at hp
  | some _ => rfl

/-- A positive matrix entry on a nonempty word has a positive first
edge followed by a positive entry on the remaining word. -/
theorem matrixEntryMass_positiveStep {b d : ℕ} (M : WeightedEdges b d)
    (p q : Fin d) (a : Fin b) (w : List (Fin b))
    (hp : 0 < matrixEntryMass M p (a :: w) q) :
    ∃ r : Fin d, 0 < matrixEdgeMass M p a r ∧ 0 < matrixEntryMass M r w q := by
  by_cases hex : ∃ r : Fin d,
      0 < matrixEdgeMass M p a r ∧ 0 < matrixEntryMass M r w q
  · exact hex
  · exfalso
    have hz : matrixEntryMass M p (a :: w) q = 0 := by
      rw [matrixEntryMass]
      apply Finset.sum_eq_zero
      intro r _
      by_cases he : 0 < matrixEdgeMass M p a r
      · have ht : matrixEntryMass M r w q ≤ 0 :=
          le_of_not_gt (fun ht => hex ⟨r, he, ht⟩)
        rw [le_antisymm ht (matrixEntryMass_nonneg M w r q), mul_zero]
      · rw [le_antisymm (le_of_not_gt he) (matrixEdgeMass_nonneg M p a r),
          zero_mul]
    rw [hz] at hp
    exact lt_irrefl (0 : ℝ) hp

/-- Positive matrix entries and legal-run reachability use the same
support graph. Only the existence of a connecting word is asserted. -/
theorem matrixEntryMass_reaches {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    ∀ p q : Fin d, 0 < matrixEntryMass M p w q → M.tropicalReaches p q := by
  induction w with
  | nil =>
      intro p q hp
      by_cases he : p = q
      · subst q
        exact M.tropicalReaches_refl p
      · simp [matrixEntryMass, he] at hp
  | cons a w ih =>
      intro p q hp
      obtain ⟨r, he, ht⟩ := matrixEntryMass_positiveStep M p q a w hp
      exact M.tropicalReaches_trans
        (M.tropicalReaches_edge p r a (matrixEdge_hasWeight M p a r he))
        (ih r q ht)

/-- Reachability defined by positive matrix entries implies
reachability defined by legal tuples of states. -/
theorem matrixMassReaches_tropicalReaches {b d : ℕ} (M : WeightedEdges b d)
    {p q : Fin d} (h : matrixMassReaches M p q) : M.tropicalReaches p q := by
  obtain ⟨w, hw⟩ := h
  exact matrixEntryMass_reaches M w p q hw

/-- The image of the finite class enumeration is exactly the class. -/
theorem matrixClassEmbedding_mem_map {b d : ℕ} (M : WeightedEdges b d)
    (p r : Fin d) :
    r ∈ (Finset.univ : Finset (Fin (M.tropicalClassSize p))).map
        (M.tropicalClassEmbedding p) ↔ r ∈ M.tropicalClassStates p := by
  constructor
  · intro hr
    obtain ⟨i, _, he⟩ := Finset.mem_map.mp hr
    rw [← he]
    exact M.tropicalClassEmbedding_mem p i
  · intro hr
    let i := (M.tropicalClassStates p).equivFin ⟨r, hr⟩
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val
      ((M.tropicalClassStates p).equivFin.symm_apply_apply ⟨r, hr⟩)

/-- Restricting a matrix word to a strongly connected class preserves
every entry whose two endpoints lie in the class. In the multiplication
recursion, an intermediate state outside the class has zero product. -/
theorem matrixEntryMass_class_eq {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (w : List (Fin b)) :
    ∀ i j : Fin (M.tropicalClassSize p),
      matrixEntryMass (M.tropicalClassAutomaton p) i w j =
        matrixEntryMass M (M.tropicalClassEmbedding p i) w
          (M.tropicalClassEmbedding p j) := by
  let N := M.tropicalClassAutomaton p
  let e := M.tropicalClassEmbedding p
  change ∀ i j : Fin (M.tropicalClassSize p),
    matrixEntryMass N i w j = matrixEntryMass M (e i) w (e j)
  induction w with
  | nil =>
      intro i j
      by_cases h : i = j
      · subst j
        simp [matrixEntryMass]
      · have he : e i ≠ e j := fun he => h (e.injective he)
        simp [matrixEntryMass, h, he]
  | cons a w ih =>
      intro i j
      let f (r : Fin d) : ℝ :=
        matrixEdgeMass M (e i) a r * matrixEntryMass M r w (e j)
      let S := (Finset.univ : Finset (Fin (M.tropicalClassSize p))).map e
      have hi := (M.mem_tropicalClassStates p (e i)).mp
        (M.tropicalClassEmbedding_mem p i)
      have hj := (M.mem_tropicalClassStates p (e j)).mp
        (M.tropicalClassEmbedding_mem p j)
      have hz (r : Fin d) (hr : r ∉ S) : f r = 0 := by
        change matrixEdgeMass M (e i) a r * matrixEntryMass M r w (e j) = 0
        by_cases hhead : 0 < matrixEdgeMass M (e i) a r
        · by_cases htail : 0 < matrixEntryMass M r w (e j)
          · exfalso
            have hpr : M.tropicalReaches p r :=
              M.tropicalReaches_trans hi.1
                (M.tropicalReaches_edge (e i) r a
                  (matrixEdge_hasWeight M (e i) a r hhead))
            have hrp : M.tropicalReaches r p :=
              M.tropicalReaches_trans (matrixEntryMass_reaches M w r (e j) htail) hj.2
            exact hr ((matrixClassEmbedding_mem_map M p r).2
              ((M.mem_tropicalClassStates p r).2 ⟨hpr, hrp⟩))
          · rw [le_antisymm (le_of_not_gt htail)
              (matrixEntryMass_nonneg M w r (e j)), mul_zero]
        · rw [le_antisymm (le_of_not_gt hhead)
            (matrixEdgeMass_nonneg M (e i) a r), zero_mul]
      calc
        matrixEntryMass N i (a :: w) j =
            ∑ k : Fin (M.tropicalClassSize p),
              matrixEdgeMass N i a k * matrixEntryMass N k w j := rfl
        _ = ∑ k : Fin (M.tropicalClassSize p), f (e k) := by
          apply Finset.sum_congr rfl
          intro k _
          exact congrArg (fun z : ℝ => matrixEdgeMass M (e i) a (e k) * z)
            (ih k j)
        _ = ∑ r ∈ S, f r := by
          change _ = ∑ r ∈ (Finset.univ : Finset
            (Fin (M.tropicalClassSize p))).map e, f r
          rw [Finset.sum_map]
        _ = ∑ r : Fin d, f r :=
          Finset.sum_subset (Finset.subset_univ S) (fun r _ hr => hz r hr)
        _ = matrixEntryMass M (e i) (a :: w) (e j) := rfl

/-- A positive nonempty returning entry identifies a cyclic
representative in the support graph. -/
theorem matrixReturningEntry_cyclic {b d : ℕ} (M : WeightedEdges b d)
    (p q : Fin d) (hqp : matrixMassReaches M q p)
    (w : List (Fin b)) (hw : w ≠ []) (hp : 0 < matrixEntryMass M p w q) :
    p ∈ M.tropicalCyclicStates := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      obtain ⟨r, he, ht⟩ := matrixEntryMass_positiveStep M p q a w hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, r,
        matrixEdge_hasWeight M p a r he,
        M.tropicalReaches_trans (matrixEntryMass_reaches M w r q ht)
          (matrixMassReaches_tropicalReaches M hqp)⟩

/-- Every returning entry at positive word length is dominated by the
all-endpoints mass of its class restriction. -/
theorem matrixReturningEntry_le_class {b d : ℕ} (M : WeightedEdges b d)
    (p q : Fin d) (hpq : matrixMassReaches M p q)
    (hqp : matrixMassReaches M q p)
    (w : List (Fin b)) (hw : w ≠ []) :
    matrixEntryMass M p w q ≤ matrixComponentMass (M.tropicalClassAutomaton p) w := by
  have hq : q ∈ M.tropicalClassStates p :=
    (M.mem_tropicalClassStates p q).2
      ⟨matrixMassReaches_tropicalReaches M hpq, matrixMassReaches_tropicalReaches M hqp⟩
  let e := (M.tropicalClassStates p).equivFin
  let i := e ⟨p, M.tropicalClassStates_self p⟩
  let j := e ⟨q, hq⟩
  have hi : M.tropicalClassEmbedding p i = p :=
    congrArg Subtype.val (e.symm_apply_apply ⟨p, M.tropicalClassStates_self p⟩)
  have hj : M.tropicalClassEmbedding p j = q :=
    congrArg Subtype.val (e.symm_apply_apply ⟨q, hq⟩)
  rw [matrixComponentMass_of_ne_nil _ w hw]
  calc
    _ = matrixEntryMass (M.tropicalClassAutomaton p) i w j := by
      rw [matrixEntryMass_class_eq M p w i j, hi, hj]
    _ ≤ _ := matrixEntryMass_le_mass (M.tropicalClassAutomaton p) w i j

/-- Connectivity of the restricted support graph supplies positive
matrix entries between all ordered pairs of component states. -/
theorem matrixClass_connectedEntries {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (i j : Fin (M.tropicalClassSize p)) :
    ∃ w : List (Fin b), 0 < matrixEntryMass (M.tropicalClassAutomaton p) i w j := by
  obtain ⟨w, z, hz, hzi, hzj⟩ := M.tropicalClass_connected p i j
  have h := matrixEntryMass_pos_of_legal (M.tropicalClassAutomaton p) w z hz
  rw [hzi, hzj] at h
  exact ⟨w, h⟩

/-- Cyclic restrictions have a positive outgoing matrix edge from
each of their states. -/
theorem matrixClass_outgoingEntries {b d : ℕ} (M : WeightedEdges b d)
    (p : ↥M.tropicalCyclicStates) (i : Fin (M.tropicalClassSize p.val)) :
    ∃ (a : Fin b) (j : Fin (M.tropicalClassSize p.val)),
      0 < matrixEdgeMass (M.tropicalClassAutomaton p.val) i a j := by
  obtain ⟨a, j, hj⟩ := M.tropicalClass_outgoing p i
  exact ⟨a, j, matrixEdgeMass_pos_of_some _ i a j hj⟩

/-- The matrix pressure is attained by a cyclic strongly connected
restriction at every strictly positive temperature. -/
theorem matrixPressure_componentCover {b d : ℕ} (hb : 2 ≤ b)
    (M : WeightedEdges b d) (hM : M.Complete) (β : ℝ) (hβ : 0 < β) :
    ∃ i : ↥M.tropicalCyclicStates,
      matrixComponentPressure (M.tropicalClassAutomaton i.val) β =
        wordPressure (M.energy .matrixProduct) β := by
  let I := ↥M.tropicalCyclicStates
  letI : Nonempty I := by
    obtain ⟨i, _⟩ := M.tropicalPressure_componentCover hb hM 1 zero_lt_one
    exact ⟨i⟩
  let e (i : I) := M.tropicalClassSize i.val
  let N (i : I) := M.tropicalClassAutomaton i.val
  let ι (i : I) := M.tropicalClassEmbedding i.val
  refine matrixPressure_cover_of_returnEntries hb M hM e N ι
    (fun i => M.tropicalClassSize_pos i.val)
    (fun _ _ _ _ => le_rfl)
    (fun i => matrixClass_connectedEntries M i.val)
    (fun i => matrixClass_outgoingEntries M i)
    ?_ β hβ
  intro p q hpq hqp h
  obtain ⟨w, hw, hpos⟩ := h
  let i : I := ⟨p, matrixReturningEntry_cyclic M p q hqp w hw hpos⟩
  exact ⟨i, fun u hu => matrixReturningEntry_le_class M p q hpq hqp u hu⟩

/-- The positive endpoint of a complete matrix energy has a strict
pressure corner and a nonuniform stationary equilibrium. -/
theorem matrixEndpoint_corner {b d : ℕ} (hb : 2 ≤ b)
    (M : WeightedEdges b d) (hM : M.Complete)
    (c : ℝ) (hc : 0 < c)
    (hgreat : IsGreatest (normalTemperatures (M.energy .matrixProduct)) c) :
    HasDerivWithinAt (wordPressure (M.energy .matrixProduct))
        (uniformMeanEnergy (M.energy .matrixProduct)) (Set.Iic c) c ∧
      (∃ r : ℝ, uniformMeanEnergy (M.energy .matrixProduct) < r ∧
        HasDerivWithinAt (wordPressure (M.energy .matrixProduct)) r (Set.Ici c) c) ∧
      ∃ μ, IsEnergyEquilibrium (M.energy .matrixProduct) c μ ∧
        ¬ IsUniformCylinderLaw μ ∧ μ.entropyRate / Real.log 2 < logBits b := by
  let I := ↥M.tropicalCyclicStates
  let e (i : I) := M.tropicalClassSize i.val
  let N (i : I) := M.tropicalClassAutomaton i.val
  let ι (i : I) := M.tropicalClassEmbedding i.val
  exact matrixEndpoint_of_componentCover hb M hM e N ι
    (fun i => M.tropicalClassSize_pos i.val)
    (fun _ _ _ _ => le_rfl)
    (fun i => matrixClass_connectedEntries M i.val)
    (fun i => matrixClass_outgoingEntries M i)
    (fun t ht => matrixPressure_componentCover hb M hM t ht) c hc hgreat

/-- The dimension jump in both aggregation modes needs only the
positive pressure corner, not the negative-temperature classification. -/
theorem finiteStateDimensionJump : FiniteStateDimensionJumpStatement := by
  apply finiteStateDimensionJump_of_corner
  intro b d hb M hM mode c hc hgreat
  cases mode with
  | matrixProduct =>
      exact (matrixEndpoint_corner hb M hM c hc hgreat).2.1
  | tropical =>
      obtain ⟨μ, hμ, hnu⟩ := tropicalEndpoint_coexistence hb M hM c hc hgreat
      exact (normalEndpoint_of_nonuniformEquilibrium hb _
        (M.tropical_isWordEnergy hM) c hc hgreat μ hμ hnu).2.1

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixEntryMass_positiveStep
#print axioms Agafonov.Algthermo.matrixEntryMass_reaches
#print axioms Agafonov.Algthermo.matrixMassReaches_tropicalReaches
#print axioms Agafonov.Algthermo.matrixClassEmbedding_mem_map
#print axioms Agafonov.Algthermo.matrixEntryMass_class_eq
#print axioms Agafonov.Algthermo.matrixReturningEntry_cyclic
#print axioms Agafonov.Algthermo.matrixReturningEntry_le_class
#print axioms Agafonov.Algthermo.matrixClass_connectedEntries
#print axioms Agafonov.Algthermo.matrixClass_outgoingEntries
#print axioms Agafonov.Algthermo.matrixPressure_componentCover
#print axioms Agafonov.Algthermo.matrixEndpoint_corner
#print axioms Agafonov.Algthermo.finiteStateDimensionJump
