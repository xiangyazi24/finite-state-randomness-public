module
public import Agafonov.Algthermo.Heads.BlindVisibilityFiber
@[expose] public section

/-!
# Reindexing the blind visibility sum by physical source centers

In the restricted separator (§2.4), the neutral raw guard
schedule maps target times injectively to candidate centers.
The prefix cutoff can be part of the coefficient, leaving all
source interval boundaries fixed before the experiment.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- Each requested source center is used at only one raw target
time. -/
theorem blindTargetSourceAt_unique (raw : ℕ → Fin 2) (m t u c : ℕ)
    (ht : blindTargetSourceAt raw m t = some c) (hu : blindTargetSourceAt raw m u = some c) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · have H := blindTargetSourceAt_order raw m t u c c h ht hu
    omega
  · exact h
  · have H := blindTargetSourceAt_order raw m u t c c h hu ht
    omega

/-- The target contribution is moved to its unique candidate
center and is zero whenever there is no in-range request. -/
def blindCenterContribution (raw : ℕ → Fin 2) (m : ℕ) (f : ℕ → ℕ → ℝ) (c : ℕ) : ℝ :=
  if h : ∃ t, blindTargetSourceAt raw m t = some c then f (Nat.find h) c else 0

/-- The source-center and target-time sums of any cutoff test
agree once in-range candidates are accounted for. -/
theorem blindCenterContribution_sum (raw : ℕ → Fin 2) (m K : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ c ∈ Finset.range K, blindCenterContribution raw m f c) =
      ∑ t ∈ Finset.range (16*m), (blindTargetSourceAt raw m t).elim 0
        (fun c => if c < K then f t c else 0) := by
  let P (t : ℕ) := ∃ c < K, blindTargetSourceAt raw m t = some c
  let U := (Finset.range (16*m)).filter P
  let V := (Finset.range K).filter (fun c => ∃ t, blindTargetSourceAt raw m t = some c)
  let addr (t : ℕ) := (blindTargetSourceAt raw m t).getD 0
  let g (t : ℕ) := (blindTargetSourceAt raw m t).elim 0 (fun c => if c < K then f t c else 0)
  have hU : (∑ t ∈ Finset.range (16*m), g t) = ∑ t ∈ U, g t := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht htu
    have H : ¬ P t := fun h => htu (Finset.mem_filter.mpr ⟨ht,h⟩)
    cases he : blindTargetSourceAt raw m t with
    | none => simp [g,he]
    | some c => simp [g,he,show ¬ c < K from fun hc => H ⟨c,hc,he⟩]
  have hV : (∑ c ∈ Finset.range K, blindCenterContribution raw m f c) =
      ∑ c ∈ V, blindCenterContribution raw m f c := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro c hc hcv
    have H : ¬ ∃ t, blindTargetSourceAt raw m t = some c := fun h => hcv (Finset.mem_filter.mpr ⟨hc,h⟩)
    simp only [blindCenterContribution,dite_eq_right H]
  have hA : U.image addr = V := by
    ext c
    constructor
    · intro hc
      obtain ⟨t,ht,ha⟩ := Finset.mem_image.mp hc
      obtain ⟨d,hd,he⟩ := (Finset.mem_filter.mp ht).2
      change (blindTargetSourceAt raw m t).getD 0 = c at ha
      rw [he] at ha
      change d = c at ha
      subst d
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd,⟨t,he⟩⟩
    · intro hc
      obtain ⟨hc,⟨t,ht⟩⟩ := Finset.mem_filter.mp hc
      obtain ⟨i,hi,he,_,_⟩ := blindTargetSourceAt_some raw m t c ht
      have htime : t < 16*m := by omega
      refine Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htime,
        ⟨c,Finset.mem_range.mp hc,ht⟩⟩,?_⟩
      simp only [addr,ht,Option.getD_some]
  have hInj : Set.InjOn addr (U : Set ℕ) := by
    intro t ht u hu h
    obtain ⟨c,_,hc⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨d,_,hd⟩ := (Finset.mem_filter.mp hu).2
    simp only [addr,hc,hd,Option.getD_some] at h
    exact blindTargetSourceAt_unique raw m t u c hc (h.symm ▸ hd)
  change _ = ∑ t ∈ Finset.range (16*m), g t
  rw [hV,hU,← hA,Finset.sum_image hInj]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨c,hc,he⟩ := (Finset.mem_filter.mp ht).2
  let h : ∃ u, blindTargetSourceAt raw m u = some c := ⟨t,he⟩
  have hfind : Nat.find h = t := blindTargetSourceAt_unique raw m _ t c (Nat.find_spec h) he
  simp only [addr,he,Option.getD_some,g,Option.elim_some,ite_eq_left hc,blindCenterContribution,dite_eq_left h,hfind]

private theorem blindBlockSource_recover (a R r : ℕ) (src : ℕ → Fin 2) :
    blindBlockSource a R r src (fun j => src (blindResidueAddress a r j)) = src := by
  funext c
  unfold blindBlockSource
  split
  next H =>
    dsimp only
    apply congrArg src
    have he := Nat.mod_add_div (c-a) 3
    rw [H.2.2] at he
    unfold blindResidueAddress
    omega
  next => rfl

/-- On a residue read from the actual source, the exposure
sum is the corresponding restriction of a target test which
matches its coefficients on candidate centers. -/
theorem blindCenterContribution_residue_eq (a R r m : ℕ) (hr : r < 3) (src raw : ℕ → Fin 2)
    (allow : List (Fin 2) → ℕ → ℕ → Bool)
    (test : ℕ → ℕ → List (Fin 2) → Bool → ℝ) (f : ℕ → ℕ → ℝ)
    (hsmall : ∀ t c, c < 2 → blindTargetSourceAt raw m t = some c → f t c = 0)
    (hmatch : ∀ t c, a ≤ c → c < a+R → (c-a)%3 = r → 2 ≤ c →
      blindTargetSourceAt raw m t = some c →
      test c t (prefixList (blindTargetWrite raw src m (blindQualifiedTargetPermit raw src m allow)) t)
        (blindFlankQualified src c)*kernelLetterSign (src c) = f t c) :
    let u := fun j => src (blindResidueAddress a r j)
    (∑ c ∈ (Finset.Ico a (a+R)).filter (fun c => (c-a)%3 = r), blindCenterContribution raw m f c) =
      ∑ j ∈ Finset.range (blindResidueLength R r),
        blindBlockCoefficient a R r m src raw allow test u j*kernelLetterSign (u j) := by
  intro u
  let d := blindResidueLength R r
  rw [blindResidue_sum a R r hr]
  have hd : d ≤ R := by unfold d blindResidueLength; omega
  rw [show (∑ j ∈ Finset.range R,
      if blindResidueAddress a r j < a+R then blindCenterContribution raw m f (blindResidueAddress a r j) else 0) =
      ∑ j ∈ Finset.range d, blindCenterContribution raw m f (blindResidueAddress a r j) by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have haddr : blindResidueAddress a r j < a+R ↔ j < d := by
      unfold d blindResidueAddress blindResidueLength
      omega
    rw [haddr]
    exact and_iff_right_of_imp (fun h => h.trans_le hd)]
  apply Finset.sum_congr rfl
  intro j hj
  let c := blindResidueAddress a r j
  have hc := (blindResidueAddress_lt a R r j hr).2 (Finset.mem_range.mp hj)
  change blindCenterContribution raw m f c =
    blindBlockCoefficient a R r m src raw allow test u j*kernelLetterSign (src c)
  by_cases h : ∃ t, blindTargetSourceAt raw m t = some c
  · have hrequest := Nat.find_spec h
    by_cases hmin : 2 ≤ c
    · have H : c < a+R ∧ 2 ≤ c ∧ ∃ t, blindTargetSourceAt raw m t = some c := ⟨hc,hmin,h⟩
      unfold blindCenterContribution blindBlockCoefficient
      change (if e : ∃ t, blindTargetSourceAt raw m t = some c then f (Nat.find e) c else 0) =
        (if e : c < a+R ∧ 2 ≤ c ∧ ∃ t, blindTargetSourceAt raw m t = some c then _ else 0)*_
      rw [dite_eq_left h,dite_eq_left H,blindBlockSource_recover]
      exact (hmatch (Nat.find h) c (by dsimp [c,blindResidueAddress]; omega) hc
        (by dsimp [c,blindResidueAddress]; omega) hmin hrequest).symm
    · have H : ¬ (c < a+R ∧ 2 ≤ c ∧ ∃ t, blindTargetSourceAt raw m t = some c) := fun e => hmin e.2.1
      simp only [blindCenterContribution,dite_eq_left h,blindBlockCoefficient,
        show a+r+3*j = c from rfl,dite_eq_right H,zero_mul,hsmall _ _ (lt_of_not_ge hmin) hrequest]
  · have H : ¬ (c < a+R ∧ 2 ≤ c ∧ ∃ t, blindTargetSourceAt raw m t = some c) := fun e => h e.2.2
    simp only [blindCenterContribution,dite_eq_right h,blindBlockCoefficient,
      show a+r+3*j = c from rfl,dite_eq_right H,zero_mul]

end
end Agafonov.Algthermo.Heads
