module
public import Agafonov.Algthermo.Heads.BlindStageExperiment
public import Agafonov.Algthermo.Heads.BlindPermissionTransfer
public import Agafonov.Algthermo.Heads.BlindPhysicalWriter
@[expose] public section

/-!
# Permission losses on the common finite stage experiment

For each fixed guessed entrance, the guarded target is fair
after averaging over its source and primitive vectors. The
radius estimate may therefore be unioned over every entrance
before the actual entrance is selected (§2.3).
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- The source prefix and primitive target vector remain jointly
uniform after removing the independent transport and padding. -/
theorem blindFiniteStage_sourceDraw_preserving (H N d : ℕ) (hH : N/2 ≤ H) (hd : 0 < d) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    MeasurePreserving (fun z : BlindFiniteStageSample H N d =>
      ((fun i : Fin (N/2) => z.1.2 ⟨i.val,i.isLt.trans_le hH⟩),z.1.1))
      (finiteUniformLaw (BlindFiniteStageSample H N d))
      (finiteUniformLaw ((Fin (N/2) → Fin 2) × (Fin (N/2-5) → Fin (2*d)))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let L := N/2-5
  let A := Fin L → Fin (2*d)
  let B := Fin H → Fin 2
  let C := Fin (N/2) → Fin 2
  let addr (i : Fin (N/2)) : Fin H := ⟨i.val,i.isLt.trans_le hH⟩
  have haddr : Function.Injective addr := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun q : Fin H => q.val) h
  have hsrc := finiteUniform_vector_projection (A := Fin 2) addr haddr
  have hpair := uniformProduct_projection (finiteUniformLaw A) (finiteUniformLaw B) id _
    (MeasurePreserving.id _) hsrc
  rw [finiteUniform_prod_eq] at hpair
  have hfst : MeasurePreserving Prod.fst (finiteUniformLaw (BlindFiniteStageSample H N d))
      (finiteUniformLaw (A × B)) := by rw [← finiteUniform_prod_eq]; exact measurePreserving_fst
  exact (finiteUniform_equiv_preserving (Equiv.prodComm A C)).comp (hpair.comp hfst)

private theorem blindSourceDraw_event_sum (U L d : ℕ) (hd : 0 < d)
    (P : (Fin U → Fin 2) → (Fin L → Fin (2*d)) → Prop) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    finiteUniformLaw ((Fin U → Fin 2) × (Fin L → Fin (2*d))) {z | P z.1 z.2} =
      ENNReal.ofReal (∑ src : Fin U → Fin 2, ∑ draw : Fin L → Fin (2*d),
        (1/(2*(d : ℝ)))^L*(if P src draw then (1/2 : ℝ)^U else 0)) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  rw [finiteUniform_event_sum,Fintype.sum_prod_type]
  have heq : (Fintype.card ((Fin U → Fin 2) × (Fin L → Fin (2*d))) : ℝ)⁻¹ =
      (1/(2*(d : ℝ)))^L*(1/2 : ℝ)^U := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_two,mul_inv_rev,← inv_pow,one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro src _
  apply Finset.sum_congr rfl
  intro draw _
  rw [heq]
  by_cases h : P src draw <;> simp only [h,ite_true,ite_false,mul_zero]

private theorem blindFiniteStage_target_projected_event {m : ℕ}
    (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (H N d b : ℕ) (hH : N/2 ≤ H) (hd : 0 < d)
    (e : ∀ j, BlindBehavioralEntrance (k j) (6*N))
    (R : ℕ) (test : List (Fin 2) → Prop) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let L := N/2-5
    let slots := L/16
    finiteUniformLaw (BlindFiniteStageSample H N d) {z |
      let src := finiteEmissionDraws z.1.2
      let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
      let raw := fun i => (input i).2
      let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
      let target := blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)
      test (prefixList target L)} =
    finiteUniformLaw ((Fin (N/2) → Fin 2) × (Fin L → Fin (2*d))) {z |
      test (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots
        (blindPrescribedTargetPermit k F e R N) z.1))
        (finiteEmissionDraws (fun i => blindUniformDraw b (z.2 i))) L)} := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro L slots
  let permit := blindPrescribedTargetPermit k F e R N
  let P (src : Fin (N/2) → Fin 2) (draw : Fin L → Fin (2*d)) :=
    test (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots permit src))
      (finiteEmissionDraws (fun i => blindUniformDraw b (draw i))) L)
  let f (z : BlindFiniteStageSample H N d) :=
    ((fun i : Fin (N/2) => z.1.2 ⟨i.val,i.isLt.trans_le hH⟩),z.1.1)
  let E : Set ((Fin (N/2) → Fin 2) × (Fin L → Fin (2*d))) := {z | P z.1 z.2}
  have hf : MeasurePreserving f (finiteUniformLaw (BlindFiniteStageSample H N d))
      (finiteUniformLaw ((Fin (N/2) → Fin 2) × (Fin L → Fin (2*d)))) :=
    blindFiniteStage_sourceDraw_preserving H N d hH hd
  have he (z : BlindFiniteStageSample H N d) :
      (fun i : Fin (N/2) => finiteEmissionDraws z.1.2 i.val) = (f z).1 := by
    funext i
    simp only [finiteEmissionDraws,dite_eq_left (i.isLt.trans_le hH),f]
  have htarget (z : BlindFiniteStageSample H N d) := blindQualifiedTarget_eq_causal (L := N/2)
    k F e N R slots L (finiteEmissionDraws z.1.2) (finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i)))
  have hset : {z : BlindFiniteStageSample H N d |
      let src := finiteEmissionDraws z.1.2
      let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
      let raw := fun i => (input i).2
      let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
      let target := blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)
      test (prefixList target L)} = f ⁻¹' E := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_preimage]
    have hz := htarget z
    dsimp only at hz
    rw [hz,he z]
    rfl
  rw [hset,← Measure.map_apply hf.measurable (Set.toFinite E).measurableSet,hf.map_eq]

private theorem blindFiniteStage_target_event_sum {m : ℕ}
    (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (H N d b : ℕ) (hH : N/2 ≤ H) (hd : 0 < d)
    (e : ∀ j, BlindBehavioralEntrance (k j) (6*N))
    (R : ℕ) (test : List (Fin 2) → Prop) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let L := N/2-5
    let slots := L/16
    finiteUniformLaw (BlindFiniteStageSample H N d) {z |
      let src := finiteEmissionDraws z.1.2
      let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
      let raw := fun i => (input i).2
      let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
      let target := blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)
      test (prefixList target L)} =
    ENNReal.ofReal (∑ src : Fin (N/2) → Fin 2, ∑ draw : Fin L → Fin (2*d),
      (1/(2*(d : ℝ)))^L*(if test
        (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots
          (blindPrescribedTargetPermit k F e R N) src))
          (finiteEmissionDraws (fun i => blindUniformDraw b (draw i))) L)
        then (1/2 : ℝ)^(N/2) else 0)) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro L slots
  exact (blindFiniteStage_target_projected_event k F H N d b hH hd e R test).trans
    (blindSourceDraw_event_sum (N/2) L d hd (fun src draw =>
      test (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots
        (blindPrescribedTargetPermit k F e R N) src))
        (finiteEmissionDraws (fun i => blindUniformDraw b (draw i))) L)))

/-- The target produced for any fixed guessed entrance on the
common finite experiment satisfies the fair occupation bound. -/
theorem blindFiniteStage_permission_tail {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (j : Fin m) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (H N d b : ℕ) (_ : 100 ≤ N) (_ : N/2 ≤ H) (hd : 0 < d) (_ : b ≤ d),
      ∀ e : ∀ i, BlindBehavioralEntrance (k i) (6*N), ∀ R p n stride : ℕ,
      0 < R → 0 < stride → p*M+n = N/2-5 → ∀ t : ℝ, 0 ≤ t →
      letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
      let L := N/2-5
      let slots := L/16
      let κ := ((4*R-1 : ℕ) : ℝ)*B/Real.sqrt ((stride : ℝ)+1)
      finiteUniformLaw (BlindFiniteStageSample H N d) {z |
        let src := finiteEmissionDraws z.1.2
        let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
        let raw := fun i => (input i).2
        let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
        let target := blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)
        ((p*M : ℕ) : ℝ)+2*κ*n+(stride : ℝ)*(t+1) <
          (blindPermissionCount (k j) (blindDriftTable (F j)) ((e j).2.1.val,(e j).2.2)
            (e j).1.val (N+2) R slots (prefixList target L) : ℝ)} ≤
        (1-((2 : ℝ≥0∞)⁻¹)^M)^p+(stride : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨M,hM,B,hB,hprob⟩ := blindPermissionCount_uniform_tail (k j) (blindDriftTable (F j))
  refine ⟨M,hM,B,hB,?_⟩
  intro H N d b hN hH hd hb e R p n stride hR hstride hsum t ht
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro L slots κ
  let permit := blindPrescribedTargetPermit k F e R N
  let T (w : List (Fin 2)) :=
    ((p*M : ℕ) : ℝ)+2*κ*n+(stride : ℝ)*(t+1) <
      (blindPermissionCount (k j) (blindDriftTable (F j)) ((e j).2.1.val,(e j).2.2)
        (e j).1.val (N+2) R slots w : ℝ)
  refine (blindFiniteStage_target_event_sum k F H N d b hH hd e R T).le.trans ?_
  have H' := hprob (N/2) d b (by omega) hd hb ((e j).2.1.val,(e j).2.2)
    (e j).2.1.property (e j).1.val (N+2) R p n stride hR hstride t ht permit
  dsimp only at H'
  have hsum' : p*M+n = L := hsum
  rw [hsum'] at H'
  exact H'


end
end Agafonov.Algthermo.Heads
