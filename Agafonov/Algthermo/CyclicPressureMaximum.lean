import Agafonov.Algthermo.PartitionEnvelopeGrowth
import Agafonov.Algthermo.MatrixComponentContinuity
import Agafonov.Algthermo.TropicalComponentGibbs
import Agafonov.Algthermo.EquilibriumJumpAssembly

/-!
# Cyclic components and the equilibrium dimension jump

Embedded connected cyclic systems supply pressure limits, Gibbs laws,
continuity and lower pressure bounds in both aggregation modes. The
remaining automaton-specific pressure comparison is separated from
these analytic facts and from the dimension corollary.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A finite nonempty family of embedded cyclic components. Only
internal legality, connectivity and outgoing edges are required;
no pressure-cover assertion is built into these data. -/
structure CyclicComponentFamily {b d : ℕ} (M : WeightedEdges b d) where
  count : ℕ
  count_pos : 0 < count
  size : Fin count → ℕ
  component : ∀ i, WeightedEdges b (size i)
  embed : ∀ i, Fin (size i) ↪ Fin d
  edge_eq : ∀ i p a q, (component i).weight p a q =
    M.weight (embed i p) a (embed i q)
  size_pos : ∀ i, 0 < size i
  connected : ∀ i (p q : Fin (size i)), ∃ (w : List (Fin b))
    (z : Fin (w.length+1) → Fin (size i)), (component i).Legal w z ∧
      z 0 = p ∧ z (Fin.last w.length) = q
  outgoing : ∀ i (p : Fin (size i)), ∃ (a : Fin b) (q : Fin (size i)),
    ((component i).weight p a q).isSome = true

namespace CyclicComponentFamily

variable {b d : ℕ} {M : WeightedEdges b d}

/-- The two component masses use the same embedded weighted edges. -/
def mass (F : CyclicComponentFamily M) (mode : EnergyAggregation)
    (i : Fin F.count) : List (Fin b) → ℝ :=
  match mode with
  | .matrixProduct => matrixComponentMass (F.component i)
  | .tropical => (F.component i).tropicalWordMass

/-- Component pressure is the limiting logarithmic partition rate. -/
def pressure (F : CyclicComponentFamily M) (mode : EnergyAggregation)
    (i : Fin F.count) (β : ℝ) : ℝ :=
  limsup (massPressureAtLength (F.mass mode i) β) atTop

/-- Component partition sums at a specified temperature. -/
def partition (F : CyclicComponentFamily M) (mode : EnergyAggregation)
    (β : ℝ) (i : Fin F.count) : ℕ → ℝ :=
  connectingPartition (fun w => (F.mass mode i w)^β)

private theorem matrix_connected (F : CyclicComponentFamily M) (i : Fin F.count) :
    ∀ p q : Fin (F.size i), ∃ w : List (Fin b),
      0 < matrixEntryMass (F.component i) p w q := by
  intro p q
  obtain ⟨w,z,hz,hp,hq⟩ := F.connected i p q
  have h := matrixEntryMass_pos_of_legal (F.component i) w z hz
  rw [hp,hq] at h
  exact ⟨w,h⟩

private theorem matrix_outgoing (F : CyclicComponentFamily M) (i : Fin F.count) :
    ∀ p : Fin (F.size i), ∃ (a : Fin b) (q : Fin (F.size i)),
      0 < matrixEdgeMass (F.component i) p a q := by
  intro p
  obtain ⟨a,q,h⟩ := F.outgoing i p
  exact ⟨a,q,matrixEdgeMass_pos_of_some (F.component i) p a q h⟩

private theorem matrix_edge_le (F : CyclicComponentFamily M) (i : Fin F.count) :
    ∀ p a q, matrixEdgeMass (F.component i) p a q ≤
      matrixEdgeMass M (F.embed i p) a (F.embed i q) := by
  intro p a q
  unfold matrixEdgeMass
  rw [F.edge_eq i p a q]

/-- Forbidden words have zero rather than negative mass. -/
theorem mass_nonneg (F : CyclicComponentFamily M)
    (mode : EnergyAggregation) (i : Fin F.count) (w : List (Fin b)) :
    0 ≤ F.mass mode i w := by
  cases mode with
  | matrixProduct => exact matrixComponentMass_nonneg (F.component i) w
  | tropical => exact (F.component i).tropicalWordMass_nonneg w

/-- Internal component runs are dominated by the full word mass. -/
theorem mass_le_full (F : CyclicComponentFamily M) (hM : M.Complete)
    (mode : EnergyAggregation) (i : Fin F.count) (w : List (Fin b)) :
    F.mass mode i w ≤ (2 : ℝ)^(M.energy mode w) := by
  cases mode with
  | matrixProduct =>
      exact matrixComponentMass_le_energy M hM (F.component i) (F.embed i)
        (F.matrix_edge_le i) w
  | tropical =>
      change (F.component i).tropicalWordMass w ≤ (2 : ℝ)^(M.energy .tropical w)
      rw [← M.tropicalWordMass_eq_energy hM w]
      exact WeightedEdges.tropicalWordMass_le_of_embedding M (F.component i)
        (F.embed i) (F.edge_eq i) w

/-- Each cyclic component has its own pressure limit for positive
temperature, in either aggregation mode. -/
theorem pressure_tendsto (F : CyclicComponentFamily M)
    (mode : EnergyAggregation) (i : Fin F.count) (β : ℝ) (hβ : 0 < β) :
    Tendsto (massPressureAtLength (F.mass mode i) β) atTop (𝓝 (F.pressure mode i β)) := by
  cases mode with
  | matrixProduct =>
      exact (matrixComponentPressure_gibbs (F.component i) (F.size_pos i)
        (F.matrix_connected i) (F.matrix_outgoing i) β hβ).1
  | tropical =>
      exact ((F.component i).tropicalComponent_partitionBounds (F.size_pos i)
        (F.connected i) (F.outgoing i) β hβ).1

/-- Each component pressure lies below the full pressure. -/
theorem pressure_le_full (F : CyclicComponentFamily M) (hb : 2 ≤ b)
    (hM : M.Complete) (mode : EnergyAggregation) (i : Fin F.count)
    (β : ℝ) (hβ : 0 < β) :
    F.pressure mode i β ≤ wordPressure (M.energy mode) β := by
  cases mode with
  | matrixProduct =>
      exact matrixComponentPressure_le_full hb M hM (F.component i)
        (F.size_pos i) (F.embed i) (F.matrix_edge_le i)
        (F.matrix_connected i) (F.matrix_outgoing i) β hβ
  | tropical =>
      exact WeightedEdges.tropicalComponent_le_pressure hb M hM (F.component i)
        (F.embed i) (F.edge_eq i) (F.size_pos i) (F.outgoing i) β hβ
        (F.pressure_tendsto .tropical i β hβ)

/-- The component pressure is continuous at every positive temperature. -/
theorem pressure_continuousAt (F : CyclicComponentFamily M)
    (mode : EnergyAggregation) (i : Fin F.count) (c : ℝ) (hc : 0 < c) :
    ContinuousAt (F.pressure mode i) c := by
  cases mode with
  | matrixProduct =>
      exact matrixComponentPressure_continuousAt (F.component i)
        (F.size_pos i) (F.matrix_connected i) (F.matrix_outgoing i) c hc
  | tropical =>
      exact (F.component i).tropicalComponent_continuousAt
        (F.size_pos i) (F.connected i) (F.outgoing i) c hc

/-- Both modes have actual two-sided stationary Gibbs cylinder bounds. -/
theorem gibbs (F : CyclicComponentFamily M)
    (mode : EnergyAggregation) (i : Fin F.count) (c : ℝ) (hc : 0 < c) :
    ∃ μ : BlockFamily (Fin b), ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ n (w : Fin n → Fin b),
        a*(2 : ℝ)^(-((n : ℝ)*F.pressure mode i c))*(F.mass mode i (List.ofFn w))^c
          ≤ μ.law n w ∧
        μ.law n w ≤
          B*(2 : ℝ)^(-((n : ℝ)*F.pressure mode i c))*(F.mass mode i (List.ofFn w))^c := by
  cases mode with
  | matrixProduct =>
      exact (matrixComponentPressure_gibbs (F.component i) (F.size_pos i)
        (F.matrix_connected i) (F.matrix_outgoing i) c hc).2
  | tropical =>
      exact (F.component i).tropicalComponent_gibbs
        (F.size_pos i) (F.connected i) (F.outgoing i) c hc

/-- All component partition sums are nonnegative. -/
theorem partition_nonneg (F : CyclicComponentFamily M)
    (mode : EnergyAggregation) (β : ℝ) (i : Fin F.count) (n : ℕ) :
    0 ≤ F.partition mode β i n :=
  connectingPartition_nonneg _ (fun w => Real.rpow_nonneg (F.mass_nonneg mode i w) _) n

/-- One constant bounds every component partition sum at any rate
which bounds all their pressures. Finiteness of the family is used
only to choose the common constant. -/
theorem partition_upper (F : CyclicComponentFamily M)
    (mode : EnergyAggregation) (β r : ℝ) (hβ : 0 < β)
    (hr : ∀ i, F.pressure mode i β ≤ r) :
    ∃ B : ℝ, 0 < B ∧ ∀ i n,
      F.partition mode β i n ≤ B*(2 : ℝ)^((n : ℝ)*r) := by
  classical
  letI : Nonempty (Fin F.count) := ⟨⟨0,F.count_pos⟩⟩
  have hex (i : Fin F.count) : ∃ B : ℝ, 0 < B ∧ ∀ n,
      F.partition mode β i n ≤ B*(2 : ℝ)^((n : ℝ)*r) := by
    obtain ⟨μ,a,_,ha,_,hG⟩ := F.gibbs mode i β hβ
    obtain ⟨B,hB,hbound⟩ := partitionUpper_of_lowerGibbs
      (fun w => (F.mass mode i w)^β) (F.pressure mode i β) μ a ha
      (fun n w => (hG n w).1)
    refine ⟨B,hB,?_⟩
    intro n
    exact (hbound n).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left (hr i) (Nat.cast_nonneg n))) hB.le)
  choose B hB hbound using hex
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin F.count)) B Finset.univ_nonempty
  refine ⟨B i,hB i,?_⟩
  intro j n
  exact (hbound j n).trans
    (mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j))
      (Real.rpow_nonneg (by norm_num) _))

/-- The full pressure is attained by a component whenever the
polynomial partition comparison at a common upper rate is known. -/
theorem pressureCover_of_polynomial (F : CyclicComponentFamily M)
    (hb : 2 ≤ b) (hM : M.Complete) (mode : EnergyAggregation) (β : ℝ)
    (hβ : 0 < β)
    (hupper : ∀ r : ℝ, (∀ i, F.pressure mode i β ≤ r) →
      ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ n : ℕ, 0 < n →
        wordPartition (M.energy mode) β n ≤
          C*((n : ℝ)+1)^K*(2 : ℝ)^((n : ℝ)*r)) :
    ∃ i, F.pressure mode i β = wordPressure (M.energy mode) β := by
  letI : Nonempty (Fin F.count) := ⟨⟨0,F.count_pos⟩⟩
  exact pressure_attained_of_polynomialPartition hb (M.energy mode)
    (completeAutomaton_wordEnergy M hM mode) β (fun i => F.pressure mode i β)
    (fun i => F.pressure_le_full hb hM mode i β hβ) hupper

/-- The pressure maximum over embedded cyclic components gives the
strict right derivative and a nonuniform stationary equilibrium at
any finite positive normal endpoint. -/
theorem endpoint_of_pressureCover (F : CyclicComponentFamily M)
    (hb : 2 ≤ b) (hM : M.Complete) (mode : EnergyAggregation)
    (hcover : ∀ t : ℝ, 0 < t → ∃ i,
      F.pressure mode i t = wordPressure (M.energy mode) t)
    (c : ℝ) (hc : 0 < c) (hgreat : IsGreatest (normalTemperatures (M.energy mode)) c) :
    HasDerivWithinAt (wordPressure (M.energy mode)) (uniformMeanEnergy (M.energy mode))
        (Set.Iic c) c ∧
      (∃ r : ℝ, uniformMeanEnergy (M.energy mode) < r ∧
        HasDerivWithinAt (wordPressure (M.energy mode)) r (Set.Ici c) c) ∧
      ∃ μ, IsEnergyEquilibrium (M.energy mode) c μ ∧ ¬IsUniformCylinderLaw μ ∧
        μ.entropyRate/Real.log 2 < logBits b := by
  exact normalEndpoint_of_massGibbs_envelope hb (M.energy mode)
    (completeAutomaton_wordEnergy M hM mode) (F.mass mode) (F.pressure mode)
    (F.mass_nonneg mode) (fun i w _ => F.mass_le_full hM mode i w)
    (F.pressure_tendsto mode) (F.pressure_le_full hb hM mode)
    hcover c hc hgreat (fun i => F.pressure_continuousAt mode i c hc)
    (fun i => F.gibbs mode i c hc)

end CyclicComponentFamily

/-- Only the positive-temperature component pressure maximum is
needed for the full dimension statement; no negative-temperature
classification hypothesis is used. -/
theorem finiteStateDimensionJump_of_cyclicPressureCover
    (hcover : ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
      ∃ F : CyclicComponentFamily M, ∀ mode (β : ℝ), 0 < β →
        ∃ i, F.pressure mode i β = wordPressure (M.energy mode) β) :
    FiniteStateDimensionJumpStatement := by
  apply finiteStateDimensionJump_of_corner
  intro b d hb M hM mode c hc hgreat
  obtain ⟨F,hF⟩ := hcover b d hb M hM
  exact (F.endpoint_of_pressureCover hb hM mode (hF mode) c hc hgreat).2.1

/-- A polynomial upper bound for the full partition sum at the
largest component pressure supplies every clause of the dimension
corollary, including the actual equilibrium-tape infimum. -/
theorem finiteStateDimensionJump_of_cyclicPartitionPolynomial
    (hupper : ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
      ∃ F : CyclicComponentFamily M, ∀ mode (β : ℝ), 0 < β →
        ∀ r : ℝ, (∀ i, F.pressure mode i β ≤ r) →
          ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ n : ℕ, 0 < n →
            wordPartition (M.energy mode) β n ≤
              C*((n : ℝ)+1)^K*(2 : ℝ)^((n : ℝ)*r)) :
    FiniteStateDimensionJumpStatement := by
  apply finiteStateDimensionJump_of_cyclicPressureCover
  intro b d hb M hM
  obtain ⟨F,hF⟩ := hupper b d hb M hM
  refine ⟨F,?_⟩
  intro mode β hβ
  exact F.pressureCover_of_polynomial hb hM mode β hβ (hF mode β hβ)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.CyclicComponentFamily.mass_nonneg
#print axioms Agafonov.Algthermo.CyclicComponentFamily.mass_le_full
#print axioms Agafonov.Algthermo.CyclicComponentFamily.pressure_tendsto
#print axioms Agafonov.Algthermo.CyclicComponentFamily.pressure_le_full
#print axioms Agafonov.Algthermo.CyclicComponentFamily.pressure_continuousAt
#print axioms Agafonov.Algthermo.CyclicComponentFamily.gibbs
#print axioms Agafonov.Algthermo.CyclicComponentFamily.partition_nonneg
#print axioms Agafonov.Algthermo.CyclicComponentFamily.partition_upper
#print axioms Agafonov.Algthermo.CyclicComponentFamily.pressureCover_of_polynomial
#print axioms Agafonov.Algthermo.CyclicComponentFamily.endpoint_of_pressureCover
#print axioms Agafonov.Algthermo.finiteStateDimensionJump_of_cyclicPressureCover
#print axioms Agafonov.Algthermo.finiteStateDimensionJump_of_cyclicPartitionPolynomial
