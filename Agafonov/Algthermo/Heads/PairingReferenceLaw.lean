module
public import Agafonov.Algthermo.Heads.PairingPrefixComparison
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section

/-!
# Measurable reference tape for the paired flags

The reference law in the three-head separation (§7.2) masks
power-of-two copies independently. Its flags and data roots
have separate product laws. The tape is constructed from
measurable cursor updates and their countable synchronization
events.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical

/-- Independent flag and data coordinates of the reference law. -/
abbrev PairingReferenceSpace := (Fin 2 × ℕ → Fin 2) × (Sum ℕ ℕ → Fin 2)

/-- Product of the fair flag and data-root measures. -/
noncomputable def pairingReferenceLaw : Measure PairingReferenceSpace :=
  (fairRootLaw (Fin 2 × ℕ)).prod (fairRootLaw (Sum ℕ ℕ))

/-- The two independent components give a probability measure. -/
instance : IsProbabilityMeasure pairingReferenceLaw := by
  unfold pairingReferenceLaw
  infer_instance

/-- An almost-sure property of the flags remains almost sure on the
joint flag and data space. -/
theorem pairingReference_fst_ae (P : (Fin 2 × ℕ → Fin 2) → Prop)
    (h : ∀ᵐ z ∂(fairRootLaw (Fin 2 × ℕ)), P z) :
    ∀ᵐ z ∂pairingReferenceLaw, P z.1 :=
  (measurePreserving_fst (μ := fairRootLaw (Fin 2 × ℕ))
    (ν := fairRootLaw (Sum ℕ ℕ))).quasiMeasurePreserving.ae h

/-- The aligned reference tape, with independent roots for
power-of-two copies. -/
noncomputable def pairingReferenceTape (z : PairingReferenceSpace) (n : ℕ) : Fin 2 :=
  match n%4 with
  | 0 => z.1 (0,n/4)
  | 1 => z.1 (1,n/4)
  | 2 => z.2 (Sum.inl (n/4))
  | _ => z.2 (pairingReferenceAddress (fun i => z.1 (0,i)) (fun i => z.1 (1,i)) (n/4))

private theorem measurable_indexed_sign {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (root : Ω → I → Fin 2) (hroot : ∀ j, Measurable (fun x => root x j))
    (index : Ω → I) (hi : ∀ j, MeasurableSet (index ⁻¹' {j})) :
    Measurable (fun x => root x (index x)) := by
  intro E hE
  have he : (fun x => root x (index x)) ⁻¹' E =
      ⋃ j : I, (index ⁻¹' {j}) ∩ ((fun x => root x j) ⁻¹' E) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨index x,rfl,h⟩,fun ⟨j,he,h⟩ => he.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun j => (hi j).inter (hroot j hE))

private theorem referenceAddress_preimage (j : ℕ) (r : Sum ℕ ℕ) :
    MeasurableSet ((fun f : Fin 2 × ℕ → Fin 2 =>
      pairingReferenceAddress (fun i => f (0,i)) (fun i => f (1,i)) j) ⁻¹' {r}) := by
  let A (f : Fin 2 × ℕ → Fin 2) (i : ℕ) := f (0,i)
  let B (f : Fin 2 × ℕ → Fin 2) (i : ℕ) := f (1,i)
  let run (r : ℕ) (f : Fin 2 × ℕ → Fin 2) := pairingRun (A f) (B f) r
  have hrun (r : ℕ) : Measurable (run r) :=
    pairingRun_measurable A B (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _) r
  let Sync (r : ℕ) : Set (Fin 2 × ℕ → Fin 2) := {f | pairingSync (A f) (B f) r}
  have hsync (r : ℕ) : MeasurableSet (Sync r) :=
    measurableSet_eq_fun
      (measurable_indexed_sign A (fun _ => measurable_pi_apply _) _ (fun i =>
        (hrun r).fst (measurableSet_singleton i)))
      (measurable_indexed_sign B (fun _ => measurable_pi_apply _) _ (fun i =>
        (hrun r).snd.fst (measurableSet_singleton i)))
  let E (i r : ℕ) : Set (Fin 2 × ℕ → Fin 2) := {f |
    pairingSync (A f) (B f) r ∧ (run (r+1) f).1 = i ∧ (run (r+1) f).2.1 = j}
  have hE (i r : ℕ) : MeasurableSet (E i r) :=
    (hsync r).inter (((hrun (r+1)).fst (measurableSet_singleton i)).inter
      ((hrun (r+1)).snd.fst (measurableSet_singleton j)))
  let P (r : ℕ) : Set (Fin 2 × ℕ → Fin 2) := {f |
    pairingSync (A f) (B f) r ∧ (run (r+1) f).2.1 = j ∧
      ∃ e : ℕ, (run (r+1) f).2.2 = 2^e}
  have hP (r : ℕ) : MeasurableSet (P r) := by
    have he : P r = Sync r ∩ {f | (run (r+1) f).2.1 = j} ∩
        ⋃ e : ℕ, {f | (run (r+1) f).2.2 = 2^e} := by
      ext f
      simp only [P,Sync,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion,and_assoc]
    rw [he]
    exact ((hsync r).inter ((hrun (r+1)).snd.fst (measurableSet_singleton j))).inter
      (MeasurableSet.iUnion (fun e => (hrun (r+1)).snd.snd (measurableSet_singleton (2^e))))
  let address (f : Fin 2 × ℕ → Fin 2) := pairingReferenceAddress (A f) (B f) j
  have haddress (i : ℕ) : MeasurableSet (address ⁻¹' {Sum.inl i}) := by
    have he : address ⁻¹' {Sum.inl i} = (⋃ r, E i r) \ (⋃ r, P r) := by
      ext f
      simp only [address,Set.mem_preimage,Set.mem_singleton_iff,pairingReferenceAddress_link,
        Set.mem_sdiff,Set.mem_iUnion,E,P,Set.mem_ofPred_eq,pairingLink,pairingPowerCopy,run]
    rw [he]
    exact (MeasurableSet.iUnion (hE i)).diff (MeasurableSet.iUnion hP)
  have hother (i : ℕ) : MeasurableSet (address ⁻¹' {Sum.inr i}) := by
    have he : address ⁻¹' {Sum.inr i} =
        {f | j = i} ∩ (⋃ t : ℕ, address ⁻¹' {Sum.inl t})ᶜ := by
      ext f
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_inter_iff,Set.mem_ofPred_eq,
        Set.mem_compl_iff,Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨pairingReferenceAddress_own (A f) (B f) j i h,fun ⟨t,ht⟩ => by
          rw [h] at ht
          cases ht⟩
      · rintro ⟨he,hn⟩
        cases H : address f with
        | inl t => exact (hn ⟨t,H⟩).elim
        | inr t =>
          exact congrArg Sum.inr ((pairingReferenceAddress_own (A f) (B f) j t H).symm.trans he)
    rw [he]
    have hc : MeasurableSet {f : Fin 2 × ℕ → Fin 2 | j = i} := by
      by_cases h : j = i <;> simp [h]
    exact hc.inter (MeasurableSet.iUnion haddress).compl
  cases r with
  | inl i => exact haddress i
  | inr i => exact hother i

/-- The reference tape is measurable as a map on the two
independent root streams. -/
theorem pairingReferenceTape_measurable : Measurable pairingReferenceTape := by
  apply Measurable.of_eval
  intro n
  have hn := Nat.mod_lt n (show 0 < 4 by decide)
  generalize h : n%4 = j at hn
  interval_cases j
  · simp only [pairingReferenceTape,h]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [pairingReferenceTape,h]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [pairingReferenceTape,h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [pairingReferenceTape,h]
    exact measurable_indexed_sign Prod.snd
      (fun i => (measurable_pi_apply i).comp measurable_snd) _
      (fun i => (referenceAddress_preimage (n/4) i).preimage measurable_fst)

end Agafonov.Algthermo.Heads
