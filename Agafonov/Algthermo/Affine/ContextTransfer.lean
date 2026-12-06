module
public import Agafonov.Algthermo.Affine.PhaseBoundaries
public import Agafonov.Algthermo.AffineMomentEstimates
@[expose] public section

/-!
# Empirical conditioning across phase partitions

An exceptional set controls the difference of the least-squares
prediction errors for two phase observations. The observation identities
and error bound implement Lemma R of note 35, §3.4.2.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo

noncomputable section

/-- A cut trace records all cut points strictly to the left of the address. -/
def cutTrace (Q : Finset ℝ) (t : ℝ) : Finset ℝ := by
  classical
  exact Q.filter (fun p => p < t)

/-- Equality of cut traces is equivalent to membership in the same phase cell. -/
theorem cutTrace_eq_iff (Q : Finset ℝ) (s t : ℝ) :
    cutTrace Q s = cutTrace Q t ↔ phaseCutAgreement Q s t := by
  constructor
  · intro H p hp
    have h := Finset.ext_iff.mp H p
    simp only [cutTrace, Finset.mem_filter, hp, true_and] at h
    simpa only [not_lt] using not_congr h
  · intro H
    ext p
    simp only [cutTrace, Finset.mem_filter]
    by_cases hp : p ∈ Q
    · simpa only [hp, true_and, not_le] using not_congr (H p hp)
    · simp only [hp, false_and]

/-- For a linearly ordered cut family only the size of the trace is needed. -/
theorem cutTrace_card_eq_iff (Q : Finset ℝ) (s t : ℝ) :
    (cutTrace Q s).card = (cutTrace Q t).card ↔ cutTrace Q s = cutTrace Q t := by
  have mono : Monotone (cutTrace Q) := by
    intro x y h p hp
    have hmem := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2.trans_le h⟩
  refine ⟨fun he => ?_, fun he => congrArg Finset.card he⟩
  rcases le_total s t with h | h
  · exact Finset.eq_of_subset_of_card_le (mono h) he.ge
  · exact (Finset.eq_of_subset_of_card_le (mono h) he.le).symm

/-- The exact past observation records a residue, a phase computed from
the displaced cuts, and the past coordinates. -/
def exactPastObservation {A : Type*} (C : PastContext) (P : Finset (ℝ × ℝ))
    (z : ℕ → A) (N t : ℕ) :=
  (t % C.modulus, cutTrace (exactPhaseCuts P N) t,
    C.forms.map (fun a => pastRead z a t))

/-- Two exact observations agree off the boundary precisely when their
nominal observations agree. -/
theorem exactPastObservation_eq_iff_nominal {A : Type*} (C : PastContext)
    (P : Finset (ℝ × ℝ)) (z : ℕ → A) (N B s t : ℕ)
    (hC : C.cuts = nominalPhaseCuts P) (hδ : ∀ q ∈ P, |q.2| ≤ (B : ℝ))
    (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N)
    (hs' : s ∉ phaseBoundaryPoints (insert 0 (insert 1 (nominalPhaseCuts P))) N B)
    (ht' : t ∉ phaseBoundaryPoints (insert 0 (insert 1 (nominalPhaseCuts P))) N B) :
    exactPastObservation C P z N s = exactPastObservation C P z N t ↔
      C.observe z N s = C.observe z N t := by
  classical
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N from (Finset.mem_Icc.mp hs).1.trans (Finset.mem_Icc.mp hs).2)
  have hphase := (cutTrace_eq_iff _ _ _).trans
    (exactPhaseCutAgreement_iff_nominal P N B s t hδ hs ht hs' ht')
  have hscale :
      phaseCutAgreement
          (exactPhaseCuts ((nominalPhaseCuts P).image (fun p => (p, 0))) N)
          s t ↔
      phaseCutAgreement C.cuts ((s : ℝ) / N) ((t : ℝ) / N) := by
    constructor
    · intro H p hp
      rw [hC] at hp
      have hm : (N : ℝ) * p ∈
          exactPhaseCuts ((nominalPhaseCuts P).image (fun p => (p, 0))) N := by
        unfold exactPhaseCuts
        exact Finset.mem_image.mpr ⟨(p, 0), Finset.mem_image.mpr ⟨p, hp, rfl⟩, add_zero _⟩
      simpa only [div_le_iff₀ hN, mul_comm p (N : ℝ)] using H _ hm
    · intro H p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      rw [← hC] at hx
      simpa only [add_zero, div_le_iff₀ hN, mul_comm x (N : ℝ)] using H x hx
  have hcount := (cutTrace_card_eq_iff C.cuts ((s : ℝ) / N) ((t : ℝ) / N)).trans
    (cutTrace_eq_iff _ _ _)
  have hcut := hphase.trans (hscale.trans hcount.symm)
  simp only [cutTrace] at hcut
  simp only [exactPastObservation, PastContext.observe, Prod.mk.injEq, cutTrace]
  exact and_congr Iff.rfl (and_congr hcut Iff.rfl)

/-- If the first observation determines the second on the good sample,
an optimal predictor for the second can be used for the first by paying
at most one unit of squared error per exceptional point. -/
theorem empiricalError_le_of_determines_off {C D : Type*} (I E : Finset ℕ)
    (z : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D)
    (hunit : ∀ t ∈ I, 0 ≤ z t ∧ z t ≤ 1)
    (h : ∀ s ∈ I, s ∉ E → ∀ t ∈ I, t ∉ E → c s = c t → d s = d t) :
    empiricalFiberSquaredError I z c ≤
      empiricalFiberSquaredError I z d + (E.card : ℝ) := by
  classical
  let m := empiricalFiberMean I z d
  let pred (x : C) : ℝ :=
    if hx : ∃ t, t ∈ I ∧ t ∉ E ∧ c t = x then m (d (Classical.choose hx)) else 0
  have good (t : ℕ) (ht : t ∈ I) (he : t ∉ E) : pred (c t) = m (d t) := by
    have hx : ∃ s, s ∈ I ∧ s ∉ E ∧ c s = c t := ⟨t, ht, he, rfl⟩
    obtain ⟨hs, hsE, hst⟩ := Classical.choose_spec hx
    simpa only [pred, dite_eq_left hx] using
      congrArg m (h _ hs hsE _ ht he hst)
  have unit (x : C) : 0 ≤ pred x ∧ pred x ≤ 1 := by
    unfold pred
    split
    · exact empiricalFiberMean_unit I z d hunit _
    · norm_num
  have count :
      (∑ t ∈ I, (if t ∈ E then (1 : ℝ) else 0)) ≤ (E.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (s := I.filter (fun t => t ∈ E))
      (fun t ht => (Finset.mem_filter.mp ht).2)
  calc
    _ ≤ ∑ t ∈ I, (z t - pred (c t)) ^ 2 :=
      empiricalFiberSquaredError_le_predictor I z c pred
    _ ≤ ∑ t ∈ I, ((z t - m (d t)) ^ 2 + if t ∈ E then 1 else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      by_cases hE : t ∈ E
      · obtain ⟨hz₀, hz₁⟩ := hunit t ht
        obtain ⟨hp₀, hp₁⟩ := unit (c t)
        have habs : |z t - pred (c t)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hsq : (z t - pred (c t)) ^ 2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using
            (sq_le_sq₀ (abs_nonneg (z t - pred (c t))) zero_le_one).mpr habs
        rw [ite_eq_left hE]
        linarith [sq_nonneg (z t - m (d t))]
      · rw [good t ht hE, ite_eq_right hE, add_zero]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl count

/-- Displaced cuts change the unnormalized conditional variance by at
most the number of exceptional sample points. -/
theorem exactPastVariance_error {A : Type*} (C : PastContext)
    (P : Finset (ℝ × ℝ)) (z : ℕ → A) (v : ℕ → ℝ) (N B : ℕ)
    (hC : C.cuts = nominalPhaseCuts P) (hδ : ∀ q ∈ P, |q.2| ≤ (B : ℝ))
    (hv : ∀ t ∈ Finset.Icc 1 N, 0 ≤ v t ∧ v t ≤ 1) :
    |empiricalFiberSquaredError (Finset.Icc 1 N) v (exactPastObservation C P z N) -
      empiricalFiberSquaredError (Finset.Icc 1 N) v (C.observe z N)| ≤
    ((insert 0 (insert 1 (nominalPhaseCuts P)) : Finset ℝ).card * (2 * B + 1) : ℕ) := by
  classical
  let I := Finset.Icc 1 N
  let E := phaseBoundaryPoints (insert 0 (insert 1 (nominalPhaseCuts P))) N B
  have h₁ := empiricalError_le_of_determines_off I E v
    (exactPastObservation C P z N) (C.observe z N) hv
    (fun s hs hs' t ht ht' =>
      (exactPastObservation_eq_iff_nominal C P z N B s t hC hδ hs ht hs' ht').mp)
  have h₂ := empiricalError_le_of_determines_off I E v
    (C.observe z N) (exactPastObservation C P z N) hv
    (fun s hs hs' t ht ht' =>
      (exactPastObservation_eq_iff_nominal C P z N B s t hC hδ hs ht hs' ht').mpr)
  have habs :
      |empiricalFiberSquaredError I v (exactPastObservation C P z N) -
        empiricalFiberSquaredError I v (C.observe z N)| ≤ (E.card : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans (by exact_mod_cast
    phaseBoundaryPoints_card (insert 0 (insert 1 (nominalPhaseCuts P))) N B)

end

end Agafonov.Algthermo.Affine
