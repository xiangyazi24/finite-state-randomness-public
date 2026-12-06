module
public import Agafonov.Algthermo.Heads.PairingReferenceFlag
public import Agafonov.Algthermo.Heads.PairingMaskBudget
@[expose] public section

/-!
# Comparing the two paired tape laws on finite prefixes

The actual masks in the adaptive three-head separation (§7.2)
can affect only the power-of-two copy constraints. The finite
data likelihood comparison is integrated against the same flag
law on both sides.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- The actual pairing tape on the same product of flags and data
used by the reference tape. -/
def pairedProductTape (z : PairingReferenceSpace) : ℕ → Fin 2 :=
  pairingTape (fun i => z.1 (0,i)) (fun i => z.1 (1,i))
    (fun i => z.2 (Sum.inl i)) (fun i => z.2 (Sum.inr i))

/-- The actual tape is measurable on the joint flag and data space. -/
theorem pairedProductTape_measurable : Measurable pairedProductTape := by
  let f (z : PairingReferenceSpace) (i : Fin 4) (n : ℕ) : Fin 2 :=
    ![z.1 (0,n),z.1 (1,n),z.2 (Sum.inl n),z.2 (Sum.inr n)] i
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro n
    fin_cases i <;> simp [f] <;>
      first | exact (measurable_pi_apply _).comp measurable_fst
            | exact (measurable_pi_apply _).comp measurable_snd
  have h := pairingTape_measurable.comp hm
  exact h

/-- Partial physical-prefix prescription under the actual masks. -/
def pairedProductEvent (P : Set (Fin 2 × ℕ → Fin 2)) (a b : Finset ℕ)
    (u : a → Fin 2) (v : b → Fin 2) : Set PairingReferenceSpace :=
  {z | z.1 ∈ P ∧ (∀ i : a, z.2 (Sum.inl i.val) = u i) ∧
    (∀ j : b, pairedProductTape z (4*j.val+3) = v j)}

private theorem pairedProductEvent_measurable (P : Set (Fin 2 × ℕ → Fin 2))
    (hP : MeasurableSet P) (a b : Finset ℕ) (u : a → Fin 2) (v : b → Fin 2) :
    MeasurableSet (pairedProductEvent P a b u v) := by
  have h₁ (i : a) : MeasurableSet {z : PairingReferenceSpace | z.2 (Sum.inl i.val) = u i} :=
    ((measurable_pi_apply (Sum.inl i.val)).comp measurable_snd) (measurableSet_singleton _)
  have h₂ (j : b) : MeasurableSet {z : PairingReferenceSpace |
      pairedProductTape z (4*j.val+3) = v j} :=
    ((measurable_pi_apply (4*j.val+3)).comp pairedProductTape_measurable)
      (measurableSet_singleton _)
  have he : pairedProductEvent P a b u v =
      Prod.fst ⁻¹' P ∩ ((⋂ i : a, {z : PairingReferenceSpace | z.2 (Sum.inl i.val) = u i}) ∩
        (⋂ j : b, {z : PairingReferenceSpace | pairedProductTape z (4*j.val+3) = v j})) := by
    ext z
    simp only [pairedProductEvent,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter]
  rw [he]
  exact (measurable_fst hP).inter ((MeasurableSet.iInter h₁).inter (MeasurableSet.iInter h₂))

/-- The actual probability of an old data and flag prescription
is at most a linear factor times its reference probability. -/
theorem pairingPrefix_probability_le (P : Set (Fin 2 × ℕ → Fin 2))
    (hP : MeasurableSet P) (a b : Finset ℕ) (u : a → Fin 2) (v : b → Fin 2)
    (N : ℕ) (hb : ∀ j ∈ b, j < N+1) :
    pairingReferenceLaw (pairedProductEvent P a b u v) ≤
      (2 : ℝ≥0∞)*((N+1 : ℕ) : ℝ≥0∞)*pairingReferenceLaw (pairingReferenceEvent P a b u v) := by
  let μ := fairRootLaw (Fin 2 × ℕ)
  let ν := fairRootLaw (Sum ℕ ℕ)
  let E := pairedProductEvent P a b u v
  let F := pairingReferenceEvent P a b u v
  have hE := pairedProductEvent_measurable P hP a b u v
  have hF := pairingReferenceEvent_measurable P hP a b u v
  change μ.prod ν E ≤ _ * μ.prod ν F
  rw [Measure.prod_apply hE,Measure.prod_apply hF]
  rw [← lintegral_const_mul _ (measurable_measure_prodMk_left hF)]
  apply lintegral_mono
  intro f
  change ν (Prod.mk f ⁻¹' E) ≤ _ * ν (Prod.mk f ⁻¹' F)
  by_cases hf : f ∈ P
  · let A := fun i => f (0,i)
    let B := fun i => f (1,i)
    have he : Prod.mk f ⁻¹' E = pairingDataCylinder (pairingDataAddress A B) (pairingDataMask A B) a b u v := by
      ext z
      simp only [E,Set.mem_preimage,pairedProductEvent,pairedProductTape,Set.mem_ofPred_eq,hf,true_and,
        (pairingTape_roles _ _ _ _ _).2.2.2,pairingCopy_dataAddress,pairingDataCylinder]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      cases pairingDataAddress A B i.val <;> rfl
    have hF' : Prod.mk f ⁻¹' F = pairingDataCylinder (pairingReferenceAddress A B) (fun _ => 0) a b u v := by
      ext z
      simp only [F,Set.mem_preimage,pairingReferenceEvent,pairingDataCylinder,Set.mem_ofPred_eq,hf,true_and,
        referenceTape_copy,add_zero,A,B]
    rw [he,hF']
    apply (pairingPrefix_compare A B a b u v).trans
    gcongr
    exact_mod_cast pairingPowerCopy_budget A B b N hb
  · have h : Prod.mk f ⁻¹' E = ∅ := by ext z; simp [E,pairedProductEvent,hf]
    rw [h,measure_empty]
    exact zero_le

end
end Agafonov.Algthermo.Heads
