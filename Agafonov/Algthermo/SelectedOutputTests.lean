import Agafonov.Algthermo.SelectedWindowNormality

/-!
# Single-letter obstructions and the identity selector

Ordinary normality already excludes a positive one-letter bias.
The entropy of a constant mask is zero in the literal affine-past
definition, and the identity enumeration preserves joint-normal sources.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- A one-letter word count is exactly the corresponding letter
frequency, with the same starting positions and denominator. -/
theorem singletonBlock_frequency {b : ℕ} (y : ℕ → Fin b)
    (a : Fin b) (N : ℕ) :
    frequency (fun t => y t=a) N =
      (blockCount y [a] N : ℝ)/(N : ℝ) := by
  classical
  have hc : ((Finset.range N).filter (fun t => y t=a)).card =
      blockCount y [a] N := by
    rw [blockCount_eq_sum,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    change (if y t = a then (1 : ℕ) else 0) =
      if prefixList (fun j => y (t+j)) 1 == [a] then 1 else 0
    simp
  calc
    frequency (fun t => y t = a) N =
        (((Finset.range N).filter (fun t => y t = a)).card : ℝ) / (N : ℝ) := by
      unfold frequency
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (N : ℝ))
      ext t
      simp only [Finset.mem_filter]
    _ = _ := by rw [hc]

/-- The upper frequency of any output letter of a normal selected
sequence equals its uniform probability. -/
theorem normalSelectedLetter_limsup {b : ℕ} (hb : 2≤b)
    (e : ℕ → ℕ) (x : ℕ → Fin b) (a : Fin b)
    (hn : IsNormal (x ∘ e)) :
    limsup (frequency (fun t => x (e t)=a)) atTop=1/(b : ℝ) := by
  have h := IsNormal.blockFrequency_tendsto (show 0 < b by omega) hn [a]
  have ht : Tendsto (frequency (fun t => x (e t)=a)) atTop
      (𝓝 (1/(b : ℝ))) := by
    have heq : frequency (fun t => x (e t)=a) =
        fun N => (blockCount (x ∘ e) [a] N : ℝ)/(N : ℝ) := by
      funext N
      exact singletonBlock_frequency (x ∘ e) a N
    rw [heq]
    simpa only [List.length_singleton,pow_one,one_div] using h
  exact ht.limsup_eq

/-- A witnessed positive excess in upper letter frequency rules out
ordinary normality, with exactly the coefficient in the bias contract. -/
theorem selectedLetter_bias_not_normal {b : ℕ} (hb : 2≤b)
    (e : ℕ → ℕ) (x : ℕ → Fin b) (a : Fin b)
    (η : ℝ) (hη : 0<η)
    (hbias : 1/(b : ℝ)+η^2/(16*b)≤
      limsup (frequency (fun t => x (e t)=a)) atTop) :
    ¬ IsNormal (x ∘ e) := by
  intro hn
  rw [normalSelectedLetter_limsup hb e x a hn] at hbias
  have hbR : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
  have hδ : 0<η^2/(16*(b : ℝ)) :=
    div_pos (pow_pos hη 2) (mul_pos (by norm_num) hbR)
  exact (not_lt_of_ge hbias) (lt_add_of_pos_right _ hδ)

/-- A constant sampled letter has zero empirical conditional
entropy, regardless of the context or sample length. -/
theorem conditionalBits_const {A D : Type*} (a : A)
    (c : ℕ → D) (N : ℕ) :
    conditionalBits (fun _ => a) c N=0 := by
  classical
  change
    (∑ t ∈ Finset.Icc 1 N, Real.logb 2
      ((((Finset.Icc 1 N).filter (fun u => c u=c t)).card : ℝ) /
        ((Finset.Icc 1 N).filter (fun u => c u=c t ∧ a=a)).card)) /
      (N : ℝ) = 0
  have hsum :
      (∑ t ∈ Finset.Icc 1 N, Real.logb 2
        ((((Finset.Icc 1 N).filter (fun u => c u=c t)).card : ℝ) /
          ((Finset.Icc 1 N).filter (fun u => c u=c t ∧ a=a)).card)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hcard : 0<((Finset.Icc 1 N).filter (fun u => c u=c t)).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
    have hn : (((Finset.Icc 1 N).filter (fun u => c u=c t)).card : ℝ)≠0 :=
      Nat.cast_ne_zero.mpr hcard.ne'
    have hf :
        (Finset.Icc 1 N).filter (fun u => c u=c t ∧ a=a) =
          (Finset.Icc 1 N).filter (fun u => c u=c t) := by
      ext u
      simp
    rw [hf,div_self hn,Real.logb_one]
  rw [hsum,zero_div]

/-- A constant mask has zero upper affine-past entropy. -/
theorem pastEntropy_const {A : Type*} (a : A) :
    pastEntropy (fun _ => a)=0 := by
  letI : Nonempty PastContext :=
    ⟨⟨[],1,by decide,∅,by simp⟩⟩
  unfold pastEntropy
  simp only [conditionalBits_const,limsup_const,ciInf_const]

/-- The identity enumeration selects every natural position. -/
theorem identity_rangeIndicator :
    Kamae1973.rangeIndicator (fun n : ℕ => n)=fun _ => true := by
  funext n
  exact (Kamae1973.rangeIndicator_eq_true_iff (fun n : ℕ => n) n).mpr ⟨n,rfl⟩

/-- The identity selector has zero affine-past entropy and preserves
ordinary normality of every jointly affine-normal source. -/
theorem identity_normalOutput :
    StrictMono (fun n : ℕ => n) ∧
      Kamae1973.HasLinearGrowth (fun n : ℕ => n) ∧
      (∀ b, 2≤b → ∀ x : ℕ → Fin b, JointAll x → IsNormal (x ∘ fun n => n)) ∧
      pastEntropy (Kamae1973.rangeIndicator (fun n : ℕ => n))=0 := by
  refine ⟨fun _ _ h => h,⟨1,Eventually.of_forall (fun n => by simp only [one_mul,le_refl])⟩,?_,?_⟩
  · intro b hb x hx
    change IsNormal x
    exact (oneSlope hb x).mp (hx 1 (by decide))
  · rw [identity_rangeIndicator]
    exact pastEntropy_const true

/-- Assemble ordinary output normality from the qualitative entropy
equivalence and the quantitative positive-entropy obstruction. -/
theorem normalOutput_of_entropy_and_bias
    (hEntropy : AffineEntropyStatement) (hBias : EntropicBiasStatement) :
    NormalOutputStatement := by
  intro e he hlinear
  constructor
  · intro hpreserves
    apply le_antisymm _ (boolPastEntropy_nonnegative _)
    apply le_of_not_gt
    intro hpositive
    obtain ⟨x, hx, a, ha⟩ := hBias e he hpositive 2 (by decide)
    exact selectedLetter_bias_not_normal (by decide) e x a
      (pastEntropy (Kamae1973.rangeIndicator e)) hpositive ha
      (hpreserves 2 (by decide) x hx)
  · intro hzero b hb x hx
    have hrec : pastEntropy (finTwoEquiv.symm ∘ Kamae1973.rangeIndicator e) = 0 :=
      (boolPastEntropy_finTwo _).trans hzero
    have horth := (hEntropy 2 (finTwoEquiv.symm ∘ Kamae1973.rangeIndicator e)).mpr hrec
    exact normalOutput_of_affineOrthogonal e he hlinear
      ((boolAffineOrthogonal_finTwo _).mp horth) b hb x hx

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.singletonBlock_frequency
#print axioms Agafonov.Algthermo.normalSelectedLetter_limsup
#print axioms Agafonov.Algthermo.selectedLetter_bias_not_normal
#print axioms Agafonov.Algthermo.conditionalBits_const
#print axioms Agafonov.Algthermo.pastEntropy_const
#print axioms Agafonov.Algthermo.identity_rangeIndicator
#print axioms Agafonov.Algthermo.identity_normalOutput
#print axioms Agafonov.Algthermo.normalOutput_of_entropy_and_bias
