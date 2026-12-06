module
public import Agafonov.Algthermo.Heads.PairingReferenceLaw
public import Agafonov.Algthermo.Heads.FairRootPredictable
@[expose] public section

/-!
# Conditional fairness of the reference flag columns

In the reference pairing source (§7.2), observed data determine
no additional unobserved flag. The data likelihood is constant
on an old flag cylinder, so a new flag has probability one half
after any particular old flag and data prescription.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

private theorem prod_constant_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (E : Set (X × Y)) (hE : MeasurableSet E)
    (P : Set X) (hP : MeasurableSet P) (m : ℝ≥0∞)
    (hsection : ∀ x, ν (Prod.mk x ⁻¹' E) = P.indicator (fun _ => m) x) :
    μ.prod ν E = μ P*m := by
  rw [Measure.prod_apply hE]
  simp_rw [hsection]
  rw [lintegral_indicator_const hP,mul_comm]

/-- Data prescriptions and a restriction on the flag source
describe an event on the reference tape. -/
def pairingReferenceEvent (P : Set (Fin 2 × ℕ → Fin 2)) (a b : Finset ℕ)
    (u : a → Fin 2) (v : b → Fin 2) : Set PairingReferenceSpace :=
  {z | z.1 ∈ P ∧ (∀ i : a, z.2 (Sum.inl i.val) = u i) ∧
    (∀ j : b, pairingReferenceTape z (4*j.val+3) = v j)}

/-- The fourth aligned cell uses its reference data-root address. -/
theorem referenceTape_copy (z : PairingReferenceSpace) (j : ℕ) :
    pairingReferenceTape z (4*j+3) =
      z.2 (pairingReferenceAddress (fun i => z.1 (0,i)) (fun i => z.1 (1,i)) j) := by
  rw [pairingReferenceTape,show (4*j+3)%4 = 3 by omega,show (4*j+3)/4 = j by omega]
  rfl

/-- A measurable flag restriction and finite data prescription
give a measurable reference event. -/
theorem pairingReferenceEvent_measurable (P : Set (Fin 2 × ℕ → Fin 2))
    (hP : MeasurableSet P) (a b : Finset ℕ) (u : a → Fin 2) (v : b → Fin 2) :
    MeasurableSet (pairingReferenceEvent P a b u v) := by
  have h₁ (i : a) : MeasurableSet {z : PairingReferenceSpace | z.2 (Sum.inl i.val) = u i} :=
    ((measurable_pi_apply (Sum.inl i.val)).comp measurable_snd) (measurableSet_singleton _)
  have h₂ (j : b) : MeasurableSet {z : PairingReferenceSpace |
      pairingReferenceTape z (4*j.val+3) = v j} :=
    ((measurable_pi_apply (4*j.val+3)).comp pairingReferenceTape_measurable)
      (measurableSet_singleton _)
  have he : pairingReferenceEvent P a b u v =
      Prod.fst ⁻¹' P ∩ ((⋂ i : a, {z : PairingReferenceSpace | z.2 (Sum.inl i.val) = u i}) ∩
        (⋂ j : b, {z : PairingReferenceSpace | pairingReferenceTape z (4*j.val+3) = v j})) := by
    ext z
    simp only [pairingReferenceEvent,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter]
  rw [he]
  exact (measurable_fst hP).inter ((MeasurableSet.iInter h₁).inter (MeasurableSet.iInter h₂))

/-- Fixed observed flags give one data likelihood independent of
how the unobserved flag coordinates are restricted. -/
theorem pairingReferenceEvent_factor (P : Set (Fin 2 × ℕ → Fin 2)) (hP : MeasurableSet P)
    (f₀ : Fin 2 × ℕ → Fin 2) (N : ℕ)
    (hP₀ : ∀ f ∈ P, ∀ i < N, f (0,i) = f₀ (0,i))
    (hP₁ : ∀ f ∈ P, ∀ i < N, f (1,i) = f₀ (1,i))
    (a b : Finset ℕ) (ha : ∀ i ∈ a, i < N) (hb : ∀ j ∈ b, j < N)
    (u : a → Fin 2) (v : b → Fin 2) :
    let m := fairRootLaw (Sum ℕ ℕ) (pairingDataCylinder
      (pairingReferenceAddress (fun i => f₀ (0,i)) (fun i => f₀ (1,i))) (fun _ => 0) a b u v)
    pairingReferenceLaw (pairingReferenceEvent P a b u v) =
      fairRootLaw (Fin 2 × ℕ) P*m := by
  intro m
  unfold pairingReferenceLaw
  apply prod_constant_section _ _ _ (pairingReferenceEvent_measurable P hP a b u v) P hP m
  intro f
  by_cases hf : f ∈ P
  · rw [Set.indicator_of_mem hf]
    have he : Prod.mk f ⁻¹' pairingReferenceEvent P a b u v =
        pairingDataCylinder (pairingReferenceAddress (fun i => f (0,i)) (fun i => f (1,i)))
          (fun _ => 0) a b u v := by
      ext z
      simp only [Set.mem_preimage,pairingReferenceEvent,pairingDataCylinder,Set.mem_ofPred_eq,
        hf,true_and,referenceTape_copy,add_zero]
    rw [he]
    exact pairingReference_prefix_local _ _ _ _ N a b u v ha hb (hP₀ f hf) (hP₁ f hf)
  · rw [Set.indicator_of_notMem hf]
    have he : Prod.mk f ⁻¹' pairingReferenceEvent P a b u v = ∅ := by
      ext z
      simp [pairingReferenceEvent,hf]
    rw [he,measure_empty]

/-- Prescribing a fresh flag halves the probability of the same
old flag cylinder and the same data prescription. -/
theorem pairingReference_freshFlag (Q : Finset (Fin 2 × ℕ)) (f₀ : Fin 2 × ℕ → Fin 2)
    (N : ℕ) (hq₀ : ∀ i < N, (0,i) ∈ Q) (hq₁ : ∀ i < N, (1,i) ∈ Q)
    (a b : Finset ℕ) (ha : ∀ i ∈ a, i < N) (hb : ∀ j ∈ b, j < N)
    (u : a → Fin 2) (v : b → Fin 2) (t : Fin 2 × ℕ) (ht : t ∉ Q) (c : Fin 2) :
    let P : Set (Fin 2 × ℕ → Fin 2) := {f | ∀ i ∈ Q, f i = f₀ i}
    pairingReferenceLaw (pairingReferenceEvent (P ∩ {f | f t = c}) a b u v) =
      pairingReferenceLaw (pairingReferenceEvent P a b u v) * (2 : ℝ≥0∞)⁻¹ := by
  intro P
  have hlocal (x y : Fin 2 × ℕ → Fin 2) (h : ∀ i ∈ Q, x i = y i) :
      x ∈ P ↔ y ∈ P := by
    constructor <;> intro hx i hi
    · exact (h i hi).symm.trans (hx i hi)
    · exact (h i hi).trans (hx i hi)
  have hP := measurableSet_of_finite_root_read Q P hlocal
  have ht' : MeasurableSet {f : Fin 2 × ℕ → Fin 2 | f t = c} := by
    change MeasurableSet ((fun f : Fin 2 × ℕ → Fin 2 => f t) ⁻¹' {c})
    exact (measurable_pi_apply t : Measurable (fun f : Fin 2 × ℕ → Fin 2 => f t))
      (measurableSet_singleton c)
  rw [pairingReferenceEvent_factor _ (hP.inter ht') f₀ N
      (fun f hf i hi => hf.1 _ (hq₀ i hi)) (fun f hf i hi => hf.1 _ (hq₁ i hi)) a b ha hb u v,
    pairingReferenceEvent_factor P hP f₀ N
      (fun f hf i hi => hf _ (hq₀ i hi)) (fun f hf i hi => hf _ (hq₁ i hi)) a b ha hb u v,
    fairRoot_finiteEvent_letter Q P hlocal t ht c]
  ac_rfl

end
end Agafonov.Algthermo.Heads
