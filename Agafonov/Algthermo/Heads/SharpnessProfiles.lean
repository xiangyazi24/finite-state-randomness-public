module
public import Agafonov.Algthermo.Heads.SharpnessOutput
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
@[expose] public section

/-!
# Independent output profiles for the sharpness example

The sampled `r`-tuple in the head-product example (Selection-based
multi-head Kamae–Weiss, §3.10.1) is a function of the common parity
label and `r` distinct filler labels. Profiles use disjoint sets of labels
at different group indices and share one finite product distribution.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

/-- Addresses of the independent labels for one output profile. -/
def sharpnessProfileKeys (k r m : ℕ) : Fin (r+1) → Sum ℕ ℕ :=
  Fin.cons (α := fun _ => Sum ℕ ℕ) (Sum.inl m) (fun j => Sum.inr
    (sharpnessGroupCell (r*(k+1)) (m,sharpnessRole j (Fin.last k))+1))

private theorem sharpnessProfileKeys_injective (k r : ℕ) :
    Function.Injective (fun z : ℕ × Fin (r+1) => sharpnessProfileKeys k r z.1 z.2) := by
  rintro ⟨m,i⟩ ⟨n,j⟩ h
  refine Fin.cases ?_ (fun a => ?_) i h
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro h'
      have hm : m = n := Sum.inl.inj h'
      exact Prod.ext hm rfl
    · intro h'
      cases h'
  · refine Fin.cases ?_ (fun b => ?_) j
    · intro h'
      cases h'
    · intro h'
      have he := sharpnessGroupCell_injective (r*(k+1))
        (Nat.add_right_cancel (Sum.inr.inj h'))
      obtain ⟨hm,hr⟩ := Prod.mk.inj he
      have ab : (a,Fin.last k) = (b,Fin.last k) := finProdFinEquiv.injective hr
      exact Prod.ext hm (congrArg Fin.succ (congrArg Prod.fst ab))

/-- The full tuple of independent labels used for one sampled output tuple. -/
def sharpnessProfile (k r m : ℕ) (ω : Sum ℕ ℕ → Fin (r*(k+1)) → Fin 2) :
    Fin (r+1) → (Fin (r*(k+1)) → Fin 2) := fun i => ω (sharpnessProfileKeys k r m i)

/-- The profile's parity coordinate is biased and its filler coordinates
carry the unbiased word law. -/
def sharpnessProfileCoordinate {k r : ℕ} (hd : 0 < r*(k+1)) :
    Fin (r+1) → Measure (Fin (r*(k+1)) → Fin 2) :=
  Fin.cons (biasedParityGroupPMF hd 1 (by norm_num)).toMeasure
    (fun _ : Fin r => (biasedParityGroupPMF hd 0 (by simp)).toMeasure)

/-- Every coordinate law in the profile is a probability measure. -/
instance {k r : ℕ} (hd : 0 < r*(k+1)) (i : Fin (r+1)) :
    IsProbabilityMeasure (sharpnessProfileCoordinate hd i) := by
  unfold sharpnessProfileCoordinate
  refine Fin.cases ?_ (fun _ => ?_) i
  · change IsProbabilityMeasure (biasedParityGroupPMF hd 1 (by norm_num)).toMeasure
    infer_instance
  · change IsProbabilityMeasure (biasedParityGroupPMF hd 0 (by simp)).toMeasure
    infer_instance

/-- The product measure of the independent labels in an output profile. -/
def sharpnessProfileMeasure {k r : ℕ} (hd : 0 < r*(k+1)) :
    Measure (Fin (r+1) → (Fin (r*(k+1)) → Fin 2)) :=
  Measure.pi (sharpnessProfileCoordinate hd)

/-- A profile is a finite tuple of coordinate projections. -/
theorem sharpnessProfile_measurable (k r m : ℕ) : Measurable (sharpnessProfile k r m) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (sharpnessProfileKeys k r m i)

private theorem sharpnessLaw_iIndep {d : ℕ} (hd : 0 < d) :
    iIndepFun (fun i (ω : Sum ℕ ℕ → Fin d → Fin 2) => ω i) (sharpnessLaw hd) :=
  iIndepFun_infinitePi (fun _ => measurable_id)

/-- The finite product of the profile coordinate laws is a probability. -/
instance {k r : ℕ} (hd : 0 < r*(k+1)) : IsProbabilityMeasure (sharpnessProfileMeasure hd) := by
  unfold sharpnessProfileMeasure
  infer_instance

/-- The law of the profile is the same product measure at every group index. -/
theorem sharpnessProfile_map {k r : ℕ} (hd : 0 < r*(k+1)) (m : ℕ) :
    (sharpnessLaw hd).map (sharpnessProfile k r m) = sharpnessProfileMeasure hd := by
  have H := (sharpnessLaw_iIndep hd).precomp (g := sharpnessProfileKeys k r m)
    (fun i j h => by
      have he : (m,i) = (m,j) := sharpnessProfileKeys_injective k r h
      exact congrArg Prod.snd he)
  rw [show (sharpnessLaw hd).map (sharpnessProfile k r m) =
    Measure.pi (fun i => (sharpnessLaw hd).map (fun ω => ω (sharpnessProfileKeys k r m i))) from
      H.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)]
  congr 1
  funext i
  unfold sharpnessLaw parityTapeMeasure
  rw [Measure.infinitePi_map_eval]
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Different profiles are independent, because their label keys are disjoint. -/
theorem sharpnessProfile_indep {k r : ℕ} (hd : 0 < r*(k+1)) {m n : ℕ} (hmn : m ≠ n) :
    IndepFun (sharpnessProfile k r m) (sharpnessProfile k r n) (sharpnessLaw hd) := by
  let F (s : ℕ) := Finset.univ.image (sharpnessProfileKeys k r s)
  have hdisj : Disjoint (F m) (F n) := by
    apply Finset.disjoint_left.mpr
    intro i hm hn
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hm
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hn
    have he : (m,u) = (n,v) := sharpnessProfileKeys_injective k r (hu.trans hv.symm)
    exact hmn (congrArg Prod.fst he)
  let restr (s : ℕ) (v : ↥(F s) → (Fin (r*(k+1)) → Fin 2)) (i : Fin (r+1)) :=
    v ⟨sharpnessProfileKeys k r s i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have H := (sharpnessLaw_iIndep hd).indepFun_finset (F m) (F n) hdisj
    (fun i => measurable_pi_apply i)
  exact H.comp (measurable_of_countable (restr m)) (measurable_of_countable (restr n))

end
end Agafonov.Algthermo.Heads
