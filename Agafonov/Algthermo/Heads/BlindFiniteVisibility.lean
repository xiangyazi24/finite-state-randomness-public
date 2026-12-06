module
public import Agafonov.Algthermo.Heads.BlindStageExperiment
public import Agafonov.Algthermo.Heads.BlindPhysicalWriter
public import Agafonov.Algthermo.Heads.BlindVisibilityStage
@[expose] public section

/-!
# Fixed-interface visibility on the common finite experiment

At a guessed entrance and physical start, the raw target,
transport and copy coins may all be fixed. The source residue
bound is uniform in those assignments. The finite union over
interfaces precedes the actual entrance and cutoff choices.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- The visibility sum for an arbitrary guessed physical
interface on the finite primitive experiment. -/
def blindFiniteVisibilitySum {m H N d l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) (6*N)) (j : Fin m) (w : FeedbackWindow l) (letter : Fin 2)
    (old : ℕ → Fin 2) (b : ℕ) (start cutoff a R r : ℕ) (z : BlindFiniteStageSample H N d) : ℝ :=
  let src := finiteEmissionDraws z.1.2
  let transport := finiteEmissionDraws z.2
  let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
  let slots := (N/2-5)/16
  ∑ i ∈ Finset.range (blindResidueLength R r),
    blindBlockCoefficient a R r slots src raw allow
      (blindStageVisibilityTest k F e j w letter old transport N start cutoff H a R r (fun c => src c.val))
      (fun i => src (blindResidueAddress a r i)) i * kernelLetterSign (src (blindResidueAddress a r i))

/-- One guessed visibility interface has the source residue
tail under the same joint finite experiment used for supply
and occupation. -/
theorem blindFiniteVisibility_tail {m H N d l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) (6*N)) (j : Fin m) (w : FeedbackWindow l) (letter : Fin 2)
    (old : ℕ → Fin 2) (b : ℕ) (hd : 0 < d) (start cutoff a R r : ℕ)
    (hH : a+R+2 ≤ H) (hr : r < 3) (V : ℝ) (hV : 0 < V) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let D := blindResidueLength R r
    finiteUniformLaw (BlindFiniteStageSample H N d)
      {z | V < |blindFiniteVisibilitySum k F e j w letter old b start cutoff a R r z|} ≤
      (2*(D+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ)))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro D
  let A := Fin (N/2-5) → Fin (2*d)
  let B := Fin H → Fin 2
  let C := Fin (4*N) → Fin 2
  let swap : ((A × B) × C) ≃ ((A × C) × B) :=
    { toFun := fun z => ((z.1.1,z.2),z.1.2)
      invFun := fun z => ((z.1.1,z.2),z.1.2)
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  let P (ac : A × C) (src : B) := V <
    |blindFiniteVisibilitySum k F e j w letter old b start cutoff a R r ((ac.1,src),ac.2)|
  have H' := finiteUniform_equiv_preserving swap
  change finiteUniformLaw ((A × B) × C) (swap ⁻¹' {z : (A × C) × B | P z.1 z.2}) ≤ _
  rw [← Measure.map_apply H'.measurable (Set.toFinite _).measurableSet,H'.map_eq]
  apply finiteUniform_product_event_le
  intro ac
  let input := finiteEmissionDraws (fun i => blindUniformDraw b (ac.1 i))
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
  let test := blindStageVisibilityTest k F e j w letter old (finiteEmissionDraws ac.2) N start cutoff H a R r
  exact blindResidue_finite_tail H a R r ((N/2-5)/16) hH hr raw allow test
    (fun v c t word q => blindVisibilityRecordTest_abs k F e j w letter
      (blindTransportPilot old (blindResidueOutsideTape H a R r v) (finiteEmissionDraws ac.2) N)
      N start R cutoff c t word q) V hV

/-- At scale `K`, a single visibility failure is bounded by a
quadratic exponential tail independently of the residue length. -/
theorem blindFiniteVisibility_scale_tail {m H N d l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) (6*N)) (j : Fin m) (w : FeedbackWindow l) (letter : Fin 2)
    (old : ℕ → Fin 2) (b : ℕ) (hd : 0 < d) (start cutoff a K r : ℕ)
    (hK : 2 ≤ K) (hH : a+K^4+2 ≤ H) (hr : r < 3) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    finiteUniformLaw (BlindFiniteStageSample H N d) {z | (K : ℝ)^3 <
      |blindFiniteVisibilitySum k F e j w letter old b start cutoff a (K^4) r z|} ≤
      (2*(K^4+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2)) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let D := blindResidueLength (K^4) r
  have hD : D ≤ K^4 := by unfold D blindResidueLength; omega
  have hD' : 0 < D := by
    have H' := Nat.pow_le_pow_left hK 4
    unfold D blindResidueLength
    norm_num at H'
    omega
  apply (blindFiniteVisibility_tail k F e j w letter old b hd start cutoff a (K^4) r hH hr
    ((K : ℝ)^3) (by positivity)).trans
  apply mul_le_mul
  · exact_mod_cast (show 2*(D+1) ≤ 2*(K^4+1) by omega)
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div]
    apply neg_le_neg
    have hR : (D : ℝ) ≤ (K : ℝ)^4 := by exact_mod_cast hD
    have hDp : 0 < (D : ℝ) := Nat.cast_pos.mpr hD'
    apply (le_div_iff₀ (by positivity : 0 < 2*(D : ℝ))).2
    have H' := mul_le_mul_of_nonneg_left hR (sq_nonneg (K : ℝ))
    nlinarith only [H']
  · positivity
  · positivity

end
end Agafonov.Algthermo.Heads
