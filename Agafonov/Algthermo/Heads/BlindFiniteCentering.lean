module
public import Agafonov.Algthermo.Heads.BlindBlockRecords
public import Agafonov.Algthermo.Heads.BlindFinitePermission
public import Agafonov.Algthermo.Heads.BlindCenteredTail
public import Agafonov.Algthermo.Heads.BlindPredictableMaximum
public import Agafonov.Algthermo.Heads.BlindStageTargetMean
@[expose] public section

/-!
# Joint finite maximal tests for centered stage scores

The pilot is a fair concatenated word; the target is a
conditionally centered primitive word after fixing the pilot.
Both maximal estimates concern the original joint stage
experiment, with coefficients allowed to be any bounded
physical prefix tests (§2.5).
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- The uniformly drawn source and transport concatenate to
one uniform capped pilot vector. -/
theorem blindFiniteStage_pilot_preserving (H N d : ℕ) (hH : N/2 ≤ H) (hd : 0 < d) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    MeasurePreserving (fun z : BlindFiniteStageSample H N d =>
      Fin.addCases (fun i : Fin (N/2) => z.1.2 ⟨i.val,i.isLt.trans_le hH⟩) z.2)
      (finiteUniformLaw (BlindFiniteStageSample H N d))
      (finiteUniformLaw (Fin (N/2+4*N) → Fin 2)) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let A := Fin (N/2-5) → Fin (2*d)
  let B := Fin H → Fin 2
  let C := Fin (4*N) → Fin 2
  let D := Fin (N/2) → Fin 2
  let addr (i : Fin (N/2)) : Fin H := ⟨i.val,i.isLt.trans_le hH⟩
  have hf : MeasurePreserving (fun z : A × B => z.2) (finiteUniformLaw (A × B)) (finiteUniformLaw B) := by
    rw [← finiteUniform_prod_eq]
    exact measurePreserving_snd
  have haddr : Function.Injective addr := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun q : Fin H => q.val) h
  have hproj := (finiteUniform_vector_projection (A := Fin 2) addr haddr).comp hf
  have hpair := uniformProduct_projection (finiteUniformLaw (A × B)) (finiteUniformLaw C) _ id
    hproj (MeasurePreserving.id _)
  rw [finiteUniform_prod_eq] at hpair
  let e : D × C ≃ (Fin (N/2+4*N) → Fin 2) :=
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun v => (fun i => v (i.castAdd (4*N)),fun i => v (i.natAdd (N/2)))
      left_inv := by intro p; apply Prod.ext <;> funext i <;> simp
      right_inv := by intro v; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }
  exact (finiteUniform_equiv_preserving e).comp hpair

private theorem blindBitSign_neg_kernel (b : Fin 2) : bitSign b = -kernelLetterSign b := by
  fin_cases b <;> norm_num [bitSign,kernelLetterSign]

/-- The centered score in the fair pilot, at every cutoff
through the capped transport, has a uniform maximal bound. -/
theorem blindFinitePilot_centered_tail {H N d : ℕ} (hH : N/2 ≤ H) (hd : 0 < d)
    (old : ℕ → Fin 2) (coeff : (ℕ → Fin 2) → ℕ → ℝ) (hcoeff : ∀ x n, |coeff x n| ≤ 1)
    (hpref : ∀ x y n, (∀ i < n, x i = y i) → coeff x n = coeff y n)
    (V : ℝ) (hV : 0 < V) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let D := N/2+4*N
    finiteUniformLaw (BlindFiniteStageSample H N d) {z |
      let pilot := blindTransportPilot old (finiteEmissionDraws z.1.2) (finiteEmissionDraws z.2) N
      ∃ n ≤ D, V < |∑ i ∈ Finset.range n, coeff pilot (N+i)*bitSign (pilot (N+i))|} ≤
      (2*(D+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(2*(D : ℝ)))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro D
  let f (x : ℕ → Fin 2) (i : ℕ) := -coeff (fun j => if j < N then old j else x (j-N)) (N+i)
  have hf (x : ℕ → Fin 2) (i : ℕ) : |f x i| ≤ 1 := by unfold f; rw [abs_neg]; exact hcoeff _ _
  have hpred (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ i < n, x i = y i) : f x n = f y n := by
    unfold f
    congr 1
    apply hpref
    intro j hj
    by_cases H' : j < N
    · simp only [ite_eq_left H']
    · rw [ite_eq_right H',ite_eq_right H',h _ (by omega)]
  let P (v : Fin D → Fin 2) : Prop := ∃ n ≤ D,
    V < |∑ i ∈ Finset.range n, f (finiteEmissionDraws v) i*kernelLetterSign (finiteEmissionDraws v i)|
  have hE : {x : ℕ → Fin 2 | ∃ n ≤ D, V < |∑ i ∈ Finset.range n, f x i*kernelLetterSign (x i)|} =
      {x | P (fun i => x i.val)} := by
    ext x
    have he (n : ℕ) (hn : n ≤ D) :
        (∑ i ∈ Finset.range n, f x i*kernelLetterSign (x i)) =
          ∑ i ∈ Finset.range n, f (finiteEmissionDraws (fun j : Fin D => x j.val)) i*
            kernelLetterSign (finiteEmissionDraws (fun j : Fin D => x j.val) i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_range.mp hi).trans_le hn
      rw [hpred x (finiteEmissionDraws (fun j : Fin D => x j.val)) i
        (fun j hj => by simp only [finiteEmissionDraws,dite_eq_left (hj.trans hi')])]
      simp only [finiteEmissionDraws,dite_eq_left hi']
    exact ⟨fun ⟨n,hn,hv⟩ => ⟨n,hn,he n hn ▸ hv⟩,fun ⟨n,hn,hv⟩ => ⟨n,hn,(he n hn).symm ▸ hv⟩⟩
  have hmass := blindPredictable_prefix_sum_tail D f hf hpred V hV
  rw [hE,fairRoot_finiteVector_event] at hmass
  let read (z : BlindFiniteStageSample H N d) : Fin D → Fin 2 :=
    Fin.addCases (fun i : Fin (N/2) => z.1.2 ⟨i.val,i.isLt.trans_le hH⟩) z.2
  have hm := blindFiniteStage_pilot_preserving H N d hH hd
  have hset : {z : BlindFiniteStageSample H N d |
      let pilot := blindTransportPilot old (finiteEmissionDraws z.1.2)
        (finiteEmissionDraws z.2) N
      ∃ n ≤ D, V < |∑ i ∈ Finset.range n,
        coeff pilot (N+i)*bitSign (pilot (N+i))|} = read ⁻¹' {v | P v} := by
    ext z
    let x := blindTransportPilot old (finiteEmissionDraws z.1.2) (finiteEmissionDraws z.2) N
    let v := finiteEmissionDraws (read z)
    have hv (i : ℕ) (hi : i < D) : x (N+i) = v i := by
      unfold x blindTransportPilot v finiteEmissionDraws read
      rw [ite_eq_right (by omega : ¬ N+i < N),dite_eq_left hi]
      by_cases h : i < N/2
      · rw [ite_eq_left (Nat.add_lt_add_left h N)]
        simp only [Nat.add_sub_cancel_left,dite_eq_left (h.trans_le hH)]
        have he : (⟨i,hi⟩ : Fin D) = (⟨i,h⟩ : Fin (N/2)).castAdd (4*N) := rfl
        rw [he,Fin.addCases_left]
      · have h' : i-N/2 < 4*N := by dsimp [D] at hi; omega
        rw [ite_eq_right (by omega : ¬ N+i < N+N/2)]
        rw [show N+i-(N+N/2) = i-N/2 by omega,dite_eq_left h']
        have he : (⟨i,hi⟩ : Fin D) = (⟨i-N/2,h'⟩ : Fin (4*N)).natAdd (N/2) := Fin.ext (by dsimp; omega)
        rw [he,Fin.addCases_right]
    have hp (i : ℕ) (hi : i < D) : coeff x (N+i) =
        coeff (fun j => if j < N then old j else v (j-N)) (N+i) := by
      apply hpref
      intro j hj
      by_cases h : j < N
      · simp only [ite_eq_left h,x,blindTransportPilot]
      · rw [ite_eq_right h,← hv (j-N) (by omega),Nat.add_sub_of_le (by omega)]
    have he (n : ℕ) (hn : n ≤ D) :
      (∑ i ∈ Finset.range n, coeff x (N+i)*bitSign (x (N+i))) =
        ∑ i ∈ Finset.range n, f v i*kernelLetterSign (v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have H' := (Finset.mem_range.mp hi).trans_le hn
      rw [hv i H',hp i H',blindBitSign_neg_kernel]
      unfold f
      ring
    change (∃ n ≤ D, V < |∑ i ∈ Finset.range n, coeff x (N+i)*bitSign (x (N+i))|) ↔ P (read z)
    exact ⟨fun ⟨n,hn,hv⟩ => ⟨n,hn,he n hn ▸ hv⟩,fun ⟨n,hn,hv⟩ => ⟨n,hn,(he n hn).symm ▸ hv⟩⟩
  rw [hset,← Measure.map_apply hm.measurable (Set.toFinite _).measurableSet,hm.map_eq]
  exact hmass

/-- The actual conditional target trace of the finite experiment.
The pilot stop and behavioral entrances depend on source and
transport only. -/
def blindFiniteTargetTrace {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hH : N/2 ≤ H) (old : ℕ → Fin 2) (b R : ℕ)
    (coeff : (ℕ → Fin 2) → ℕ → ℝ) (z : BlindFiniteStageSample H N d) (n : ℕ) : ℝ :=
  let src := finiteEmissionDraws z.1.2
  let transport := finiteEmissionDraws z.2
  let pilot := blindTransportPilot old src transport N
  let start := N+N/2+blindTransportCut pilot N
  have hstart : start ≤ 6*N := by have H' := blindTransportCut_le pilot N; dsimp [start]; omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hstart
  let source : Fin (N/2) → Fin 2 := fun i => z.1.2 ⟨i.val,i.isLt.trans_le hH⟩
  let slots := (N/2-5)/16
  let choice := blindFiniteTargetChoice slots (blindPrescribedTargetPermit k F e R N) source
  let c (w : List (Fin 2)) := coeff (blindRecordReplayTape start pilot w) (start+w.length)
  (blindCenteredTrace b choice c ((List.ofFn z.1.1).take n)).2

/-- The centered target maximum is bounded after averaging the
fixed pilot and source of the same finite experiment. -/
theorem blindFiniteTarget_centered_tail {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hH : N/2 ≤ H) (old : ℕ → Fin 2) (dpos : 0 < d) (b R : ℕ) (hb : b ≤ d)
    (coeff : (ℕ → Fin 2) → ℕ → ℝ) (hcoeff : ∀ x n, |coeff x n| ≤ 1) (V : ℝ) (hV : 0 < V) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let L := N/2-5
    finiteUniformLaw (BlindFiniteStageSample H N d)
      {z | ∃ n ≤ L, V < |blindFiniteTargetTrace k F hH old b R coeff z n|} ≤
      (2*(L+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-V^2/(8*(L : ℝ)))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro L
  let A := Fin L → Fin (2*d)
  let B := Fin H → Fin 2
  let C := Fin (4*N) → Fin 2
  let swap : ((A × B) × C) ≃ ((B × C) × A) :=
    { toFun := fun z => ((z.1.2,z.2),z.1.1)
      invFun := fun z => ((z.2,z.1.1),z.1.2)
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  let P (bc : B × C) (a : A) := ∃ n ≤ L,
    V < |blindFiniteTargetTrace k F hH old b R coeff ((a,bc.1),bc.2) n|
  have H' := finiteUniform_equiv_preserving swap
  change finiteUniformLaw ((A × B) × C) (swap ⁻¹' {z : (B × C) × A | P z.1 z.2}) ≤ _
  rw [← Measure.map_apply H'.measurable (Set.toFinite _).measurableSet,H'.map_eq]
  apply finiteUniform_product_event_le
  intro bc
  let pilot := blindTransportPilot old (finiteEmissionDraws bc.1) (finiteEmissionDraws bc.2) N
  let start := N+N/2+blindTransportCut pilot N
  have hstart : start ≤ 6*N := by have H' := blindTransportCut_le pilot N; dsimp [start]; omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hstart
  let source : Fin (N/2) → Fin 2 := fun i => bc.1 ⟨i.val,i.isLt.trans_le hH⟩
  let choice := blindFiniteTargetChoice (L/16) (blindPrescribedTargetPermit k F e R N) source
  let c (w : List (Fin 2)) := coeff (blindRecordReplayTape start pilot w) (start+w.length)
  exact blindCenteredTrace_max_tail dpos hb choice c (fun w => hcoeff _ _) L V hV

end
end Agafonov.Algthermo.Heads
