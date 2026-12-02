import Agafonov.Algthermo.StorageRun
import Agafonov.Kamae1973.FiniteEntropy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Agafonov.Algthermo.Storage

open scoped BigOperators
noncomputable section

/-- The empirical law of a finite nonempty sample. -/
def kernelSampleLaw {A I : Type*} (S : Finset I)
    (obs : I → A) (a : A) : ℝ := by
  classical
  exact ((S.filter (fun i => obs i = a)).card : ℝ)/(S.card : ℝ)

private theorem kernelSampleLaw_nonneg {A I : Type*}
    (S : Finset I) (obs : I → A) (a : A) :
    0 ≤ kernelSampleLaw S obs a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem kernelSampleLaw_sum {A I : Type*} [Fintype A]
    (S : Finset I) (hS : S.Nonempty) (obs : I → A) :
    ∑ a, kernelSampleLaw S obs a = 1 := by
  classical
  have hm : (S : Set I).MapsTo obs (Finset.univ : Finset A) :=
    fun _ _ => Finset.mem_univ _
  have hc := Finset.card_eq_sum_card_fiberwise hm
  have hr : (∑ a : A, ((S.filter (fun i => obs i = a)).card : ℝ)) =
      (S.card : ℝ) := by
    exact_mod_cast hc.symm
  unfold kernelSampleLaw
  rw [← Finset.sum_div,hr]
  exact div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')

private theorem kernelSampleLaw_support {A I : Type*}
    (S : Finset I) (obs : I → A) (a : A)
    (ha : 0 < kernelSampleLaw S obs a) :
    ∃ i ∈ S, obs i = a := by
  classical
  let J := S.filter (fun i => obs i = a)
  have hj : 0 < J.card := by
    by_cases h : 0 < J.card
    · exact h
    · have hz : J.card = 0 := by omega
      change 0 < (J.card : ℝ)/(S.card : ℝ) at ha
      rw [hz,Nat.cast_zero,zero_div] at ha
      exact (lt_irrefl _ ha).elim
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hj
  obtain ⟨hiS,hobs⟩ := Finset.mem_filter.mp hi
  exact ⟨i,hiS,hobs⟩

private theorem kernelSample_average_log {A I : Type*} [Fintype A]
    (S : Finset I) (obs : I → A) (v : A → ℝ) :
    (∑ i ∈ S, Real.log (v (obs i)))/(S.card : ℝ) =
      ∑ a, kernelSampleLaw S obs a * Real.log (v a) := by
  classical
  unfold kernelSampleLaw
  calc
    _ = (∑ a : A, ∑ _i ∈ S.filter (fun i => obs i = a),
      Real.log (v a))/(S.card : ℝ) := by
        rw [Finset.sum_fiberwise' S obs]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

/-- Gibbs' inequality remains valid for a subprobability target,
including zero target values off the support of the empirical law. -/
theorem logScore_le_empirical {A : Type*} [Fintype A]
    (p v : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hv : ∀ a, 0 ≤ v a)
    (hpsum : ∑ a, p a = 1) (hvsum : ∑ a, v a ≤ 1)
    (hs : ∀ a, 0 < p a → 0 < v a) :
    (∑ a, p a * Real.log (v a)) ≤ ∑ a, p a * Real.log (p a) := by
  have hpoint (a : A) :
      p a * Real.log (v a) ≤ p a * Real.log (p a) + (v a-p a) := by
    have hg := Agafonov.gibbsGap_nonneg (hp a) (hv a) (hs a)
    have hdiff : p a-v a ≤ p a*(Real.log (p a)-Real.log (v a)) :=
      sub_nonneg.mp hg
    calc
      _ = p a*Real.log (p a)+(v a-p a)+
          (p a-v a-p a*(Real.log (p a)-Real.log (v a))) := by ring
      _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr hdiff)
  calc
    _ ≤ ∑ a, (p a * Real.log (p a) + (v a-p a)) :=
      Finset.sum_le_sum (fun a _ => hpoint a)
    _ = (∑ a, p a * Real.log (p a)) + ((∑ a, v a)-1) := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hpsum]
    _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr hvsum)

/-- A finite mixture of subprobability word kernels has precisely
one logarithmic conditioning-cardinality charge. -/
theorem sampleKernel_log_bound {A C I : Type*} [Fintype A] [Fintype C]
    (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (state : I → C) (K : C → A → ℝ)
    (hK : ∀ c a, 0 ≤ K c a) (hKsum : ∀ c, ∑ a, K c a ≤ 1)
    (hpos : ∀ i ∈ S, 0 < K (state i) (obs i)) :
    (∑ i ∈ S, Real.log (K (state i) (obs i)))/(S.card : ℝ) ≤
      Real.log (Fintype.card C : ℝ) +
        ∑ a, kernelSampleLaw S obs a * Real.log (kernelSampleLaw S obs a) := by
  classical
  let v (a : A) : ℝ := (∑ c : C, K c a)/(Fintype.card C : ℝ)
  obtain ⟨i,hi⟩ := hS
  have hc : (0 : ℝ) < Fintype.card C :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨state i⟩)
  have hcount : (0 : ℝ) < S.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨i,hi⟩)
  have hv (a : A) : 0 ≤ v a :=
    div_nonneg (Finset.sum_nonneg (fun c _ => hK c a)) hc.le
  have hvsum : ∑ a, v a ≤ 1 := by
    unfold v
    rw [← Finset.sum_div,Finset.sum_comm]
    apply (div_le_iff₀ hc).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _c : C, (1 : ℝ) := Finset.sum_le_sum (fun c _ => hKsum c)
      _ = _ := by simp
  have hrow (c : C) (a : A) :
      K c a ≤ (Fintype.card C : ℝ)*v a := by
    calc
      _ ≤ ∑ d : C, K d a :=
        Finset.single_le_sum (fun d _ => hK d a) (Finset.mem_univ c)
      _ = _ := by
        dsimp [v]
        rw [mul_comm (Fintype.card C : ℝ),div_mul_cancel₀ _ hc.ne']
  have hsample (j : I) (hj : j ∈ S) : 0 < v (obs j) :=
    pos_of_mul_pos_right ((hpos j hj).trans_le (hrow (state j) (obs j))) hc.le
  have hsupport (a : A) (ha : 0 < kernelSampleLaw S obs a) : 0 < v a := by
    obtain ⟨j,hj,he⟩ := kernelSampleLaw_support S obs a ha
    rw [← he]
    exact hsample j hj
  have hg := logScore_le_empirical (kernelSampleLaw S obs) v
    (kernelSampleLaw_nonneg S obs) hv
    (kernelSampleLaw_sum S ⟨i,hi⟩ obs) hvsum hsupport
  calc
    _ ≤ (∑ j ∈ S, (Real.log (Fintype.card C : ℝ) +
        Real.log (v (obs j))))/(S.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ hcount.le
      apply Finset.sum_le_sum
      intro j hj
      have h := Real.log_le_log (hpos j hj) (hrow (state j) (obs j))
      rwa [Real.log_mul hc.ne' (hsample j hj).ne'] at h
    _ = Real.log (Fintype.card C : ℝ) +
        ∑ a, kernelSampleLaw S obs a * Real.log (v a) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        add_div,kernelSample_average_log]
      rw [mul_comm (S.card : ℝ),mul_div_cancel_right₀ _ hcount.ne']
    _ ≤ _ := add_le_add le_rfl hg

/-- The same kernel estimate in bits, with exactly the logarithm
of the finite conditioning space as overhead. -/
theorem sampleKernel_entropy_bound {A C I : Type*} [Fintype A] [Fintype C]
    (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (state : I → C) (K : C → A → ℝ)
    (hK : ∀ c a, 0 ≤ K c a) (hKsum : ∀ c, ∑ a, K c a ≤ 1)
    (hpos : ∀ i ∈ S, 0 < K (state i) (obs i)) :
    -(∑ a, kernelSampleLaw S obs a * Real.log (kernelSampleLaw S obs a)) /
        Real.log 2 ≤
      -(∑ i ∈ S, Real.log (K (state i) (obs i)))/(S.card : ℝ)/Real.log 2 +
        logBits (Fintype.card C : ℝ) := by
  have h := sampleKernel_log_bound S hS obs state K hK hKsum hpos
  have h' :
      -(∑ a, kernelSampleLaw S obs a * Real.log (kernelSampleLaw S obs a)) ≤
        -(∑ i ∈ S, Real.log (K (state i) (obs i)))/(S.card : ℝ) +
          Real.log (Fintype.card C : ℝ) := by
    calc
      _ = -(Real.log (Fintype.card C : ℝ) +
          ∑ a, kernelSampleLaw S obs a * Real.log (kernelSampleLaw S obs a)) +
          Real.log (Fintype.card C : ℝ) := by ring
      _ ≤ -((∑ i ∈ S, Real.log (K (state i) (obs i)))/(S.card : ℝ)) +
          Real.log (Fintype.card C : ℝ) := add_le_add (neg_le_neg h) le_rfl
      _ = _ := by ring
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have H := div_le_div_of_nonneg_right h' hlog
  simpa only [logBits,add_div] using H

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.logScore_le_empirical
#print axioms Agafonov.Algthermo.Storage.sampleKernel_log_bound
#print axioms Agafonov.Algthermo.Storage.sampleKernel_entropy_bound
