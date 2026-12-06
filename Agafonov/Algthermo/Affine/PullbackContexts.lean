module
public import Agafonov.Algthermo.Affine.ContextTransfer
public import Agafonov.Algthermo.Affine.PastCoordinates
public import Mathlib.Data.Int.ModEq
@[expose] public section

/-!
# Refinement by affine pullbacks

Earlier observations are recovered through exact inverse images of
phase cuts, composed reads, and residue classes (note 35, §3.4.2).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo
noncomputable section

/-- A past observation with phase cuts given by scale-shift pairs. -/
structure AffinePastPartition where
  forms : List PastForm
  modulus : ℕ
  positive : 0 < modulus
  pairs : Finset (ℝ × ℝ)

/-- Forgetting shifts gives a fixed context for past entropy. -/
def AffinePastPartition.nominal (C : AffinePastPartition) : PastContext where
  forms := C.forms
  modulus := C.modulus
  positive := C.positive
  cuts := nominalPhaseCuts C.pairs
  interior := by
    classical
    intro p hp
    exact (Finset.mem_filter.mp hp).2

/-- The exact observation at the sampling horizon. -/
def AffinePastPartition.observe {A : Type*} (C : AffinePastPartition)
    (z : ℕ → A) (N t : ℕ) : ℕ × Finset ℝ × List (Option A) :=
  exactPastObservation C.nominal C.pairs z N t

/-- Adjoin one layer of earlier reads and exact inverse cut images. -/
def AffinePastPartition.refine (C : AffinePastPartition) (L : List PastForm)
    (A : ℕ) (hA : 0 < A) : AffinePastPartition := by
  classical
  exact
    { forms := C.forms ++ L ++ L.flatMap (fun q => C.forms.map (fun p => composePastForms p q))
      modulus := A * C.modulus
      positive := Nat.mul_pos hA C.positive
      pairs := C.pairs ∪ L.toFinset.biUnion (fun q =>
        pullbackPhaseCuts C.pairs (q.slope : ℝ) (q.offset : ℝ)) }

private theorem pointwise_of_map_eq {A B : Type*} (f g : A → B) (L : List A)
    (H : L.map f = L.map g) {a : A} (ha : a ∈ L) : f a = g a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
      simp only [List.map_cons, List.cons.injEq] at H
      rcases List.mem_cons.mp ha with h | h
      · subst a
        exact H.1
      · exact ih H.2 h

/-- Equal refined observations imply equal original observations. -/
theorem AffinePastPartition.refine_observe_eq {B : Type*}
    (C : AffinePastPartition) (L : List PastForm) (A : ℕ) (hA : 0 < A)
    (z : ℕ → B) (N s t : ℕ)
    (H : (C.refine L A hA).observe z N s = (C.refine L A hA).observe z N t) :
    C.observe z N s = C.observe z N t := by
  classical
  simp only [AffinePastPartition.observe, exactPastObservation, AffinePastPartition.nominal,
    Prod.mk.injEq] at H ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.ModEq.of_dvd (dvd_mul_left C.modulus A) H.1
  · apply (cutTrace_eq_iff _ _ _).mpr
    have hsub : C.pairs ⊆ (C.refine L A hA).pairs := Finset.subset_union_left
    exact phaseCutAgreement_mono (exactPhaseCuts_subset hsub N)
      ((cutTrace_eq_iff _ _ _).mp H.2.1)
  · apply List.map_congr_left
    intro a ha
    apply pointwise_of_map_eq _ _ _ H.2.2
    simp [AffinePastPartition.refine, ha]

/-- A top-cell residue fixes the parameter residue after cancelling
the common slope from the modulus. -/
theorem affine_parameter_modeq {f : AffineForm} {m s t : ℕ}
    (hs : (f.cell s : ℤ) = integerAddress f s)
    (ht : (f.cell t : ℤ) = integerAddress f t)
    (h : f.cell s ≡ f.cell t [MOD f.slope * m]) : s ≡ t [MOD m] := by
  have h' := Int.natCast_modEq_iff.mpr h
  rw [hs, ht, Nat.cast_mul] at h'
  have hf : (f.slope : ℤ) ≠ 0 := by exact_mod_cast f.positive.ne'
  exact Int.natCast_modEq_iff.mp (Int.ModEq.mul_left_cancel' hf
    (Int.ModEq.add_right_cancel' f.offset h'))

/-- A refined top observation determines the earlier observation
and the tape letter at each of its lower coordinates. -/
theorem AffinePastPartition.refine_observe_pullback {B : Type*}
    (C : AffinePastPartition) (L : List PastForm) (A : ℕ) (hA : 0 < A)
    (z : ℕ → B) (N s t s' t' : ℕ) (q : PastForm) (hq : q ∈ L)
    (hs : q.slope * (s : ℚ) + q.offset = (s' : ℚ))
    (ht : q.slope * (t : ℚ) + q.offset = (t' : ℚ))
    (hsl : s' < s) (htl : t' < t)
    (hmod : s' ≡ t' [MOD C.modulus])
    (hbefore : ∀ p ∈ C.forms,
      p.slope * (s' : ℚ) + p.offset < (s' : ℚ) ∧
      p.slope * (t' : ℚ) + p.offset < (t' : ℚ))
    (H : (C.refine L A hA).observe z N s = (C.refine L A hA).observe z N t) :
    C.observe z N s' = C.observe z N t' ∧ z s' = z t' := by
  classical
  simp only [AffinePastPartition.observe, exactPastObservation, AffinePastPartition.nominal,
    Prod.mk.injEq] at H ⊢
  refine ⟨⟨hmod, ?_, ?_⟩, ?_⟩
  · apply (cutTrace_eq_iff _ _ _).mpr
    have hsub : pullbackPhaseCuts C.pairs (q.slope : ℝ) (q.offset : ℝ) ⊆
        (C.refine L A hA).pairs := by
      intro p hp
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨q, List.mem_toFinset.mpr hq, hp⟩))
    have H' := phaseCutAgreement_mono (exactPhaseCuts_subset hsub N)
      ((cutTrace_eq_iff _ _ _).mp H.2.1)
    have hsr : (q.slope : ℝ) * (s : ℝ) + (q.offset : ℝ) = (s' : ℝ) := by exact_mod_cast hs
    have htr : (q.slope : ℝ) * (t : ℝ) + (q.offset : ℝ) = (t' : ℝ) := by exact_mod_cast ht
    simpa only [hsr, htr] using phaseCutAgreement_pullback C.pairs N
      (show 0 < (q.slope : ℝ) by exact_mod_cast q.positive) H'
  · apply List.map_congr_left
    intro p hp
    have hmem : composePastForms p q ∈ (C.refine L A hA).forms := by
      simp only [AffinePastPartition.refine, List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
    have e := pointwise_of_map_eq _ _ _ H.2.2 hmem
    rw [pastRead_compose_at z p q hsl hs (hbefore p hp).1,
      pastRead_compose_at z p q htl ht (hbefore p hp).2] at e
    exact e
  · have hmem : q ∈ (C.refine L A hA).forms := by
      simp [AffinePastPartition.refine, hq]
    have e := pointwise_of_map_eq _ _ _ H.2.2 hmem
    rw [pastRead_eq_some_of_address z q hsl hs, pastRead_eq_some_of_address z q htl ht] at e
    exact Option.some.inj e

end

end Agafonov.Algthermo.Affine
