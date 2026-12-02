import Agafonov.Algthermo.PastContextRefinement

namespace Agafonov.Algthermo

open scoped Classical

noncomputable section

/-- Two real positions belong to the same interval of a cut
partition when every cut puts them on the same side. The cut itself
belongs to the interval on its left. -/
def phaseCutAgreement (P : Finset ℝ) (s t : ℝ) : Prop :=
  ∀ p ∈ P, (s ≤ p ↔ t ≤ p)

/-- A finite family of slope and offset pairs represents the exact
cut positions at sample size N. -/
def exactPhaseCuts (P : Finset (ℝ × ℝ)) (N : ℕ) : Finset ℝ :=
  P.image (fun p => (N : ℝ) * p.1 + p.2)

/-- Pull back a cut pair by the increasing affine map a times t plus b. -/
def pullbackPhaseCuts (P : Finset (ℝ × ℝ)) (a b : ℝ) :
    Finset (ℝ × ℝ) :=
  P.image (fun p => (p.1 / a, (p.2 - b) / a))

/-- Adding cut points refines the interval partition. -/
theorem phaseCutAgreement_mono {P Q : Finset ℝ}
    (h : P ⊆ Q) {s t : ℝ} (H : phaseCutAgreement Q s t) :
    phaseCutAgreement P s t :=
  fun p hp => H p (h hp)

/-- Every cut in the original family remains in the exact partition
after adjoining any other cut pairs. -/
theorem exactPhaseCuts_subset {P Q : Finset (ℝ × ℝ)}
    (h : P ⊆ Q) (N : ℕ) :
    exactPhaseCuts P N ⊆ exactPhaseCuts Q N := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨p, h hp, rfl⟩

/-- Evaluating the pulled-back pair gives the exact inverse image
of the evaluated cut, with no approximation in N. -/
theorem exactPhaseCuts_pullback (P : Finset (ℝ × ℝ))
    (N : ℕ) (a b : ℝ) :
    exactPhaseCuts (pullbackPhaseCuts P a b) N =
      (exactPhaseCuts P N).image (fun x => (x - b) / a) := by
  classical
  unfold exactPhaseCuts pullbackPhaseCuts
  rw [Finset.image_image, Finset.image_image]
  apply congrArg (fun f : ℝ × ℝ → ℝ => P.image f)
  funext p
  change (N : ℝ) * (p.1 / a) + (p.2 - b) / a =
    ((N : ℝ) * p.1 + p.2 - b) / a
  ring

/-- The exact pullback partition determines the original partition
at the two affine images. This is the phase transport property
used by nested affine-past observations. -/
theorem phaseCutAgreement_pullback (P : Finset (ℝ × ℝ))
    (N : ℕ) {a b s t : ℝ} (ha : 0 < a)
    (H : phaseCutAgreement (exactPhaseCuts (pullbackPhaseCuts P a b) N) s t) :
    phaseCutAgreement (exactPhaseCuts P N) (a * s + b) (a * t + b) := by
  intro p hp
  have hmem : (p - b) / a ∈ exactPhaseCuts (pullbackPhaseCuts P a b) N := by
    rw [exactPhaseCuts_pullback]
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have h := H ((p - b) / a) hmem
  constructor
  · intro hs
    have hs' : s ≤ (p - b) / a := (le_div_iff₀ ha).mpr
      (by rw [mul_comm s a]; exact le_sub_iff_add_le.mpr hs)
    have ht := (le_div_iff₀ ha).mp (h.mp hs')
    exact le_sub_iff_add_le.mp (by rw [mul_comm a t]; exact ht)
  · intro ht
    have ht' : t ≤ (p - b) / a := (le_div_iff₀ ha).mpr
      (by rw [mul_comm t a]; exact le_sub_iff_add_le.mpr ht)
    have hs := (le_div_iff₀ ha).mp (h.mpr ht')
    exact le_sub_iff_add_le.mp (by rw [mul_comm a s]; exact hs)

/-- The refinement containing a family and its pullback
simultaneously determines the original phase at both positions
and the original phase at their affine images. -/
theorem phaseCutAgreement_refined_pullback (P : Finset (ℝ × ℝ))
    (N : ℕ) {a b s t : ℝ} (ha : 0 < a)
    (H : phaseCutAgreement
      (exactPhaseCuts (P ∪ pullbackPhaseCuts P a b) N) s t) :
    phaseCutAgreement (exactPhaseCuts P N) s t ∧
      phaseCutAgreement (exactPhaseCuts P N) (a * s + b) (a * t + b) := by
  refine ⟨phaseCutAgreement_mono (exactPhaseCuts_subset Finset.subset_union_left N) H, ?_⟩
  apply phaseCutAgreement_pullback P N ha
  exact phaseCutAgreement_mono (exactPhaseCuts_subset Finset.subset_union_right N) H

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.phaseCutAgreement_mono
#print axioms Agafonov.Algthermo.exactPhaseCuts_subset
#print axioms Agafonov.Algthermo.exactPhaseCuts_pullback
#print axioms Agafonov.Algthermo.phaseCutAgreement_pullback
#print axioms Agafonov.Algthermo.phaseCutAgreement_refined_pullback
