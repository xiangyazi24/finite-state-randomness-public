module
public import Agafonov.Algthermo.Heads.SelectorDiscardForcing
public import Agafonov.Algthermo.Heads.FiniteUniformLaw
public import Agafonov.WeightedNormalAlmostSure
@[expose] public section

/-!
# Linear supply of retentions in the causal selector source

The discarded root stream has the usual aligned-word frequencies.
A common forcing word then gives linear retentions uniformly over
every prescribed selected stream, as required for the rank-to-time
conversion in *Selection-based multi-head Kamae–Weiss* (§3.9.1).
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead ProbabilityTheory Topology
open scoped ENNReal Classical

noncomputable section

private theorem fairRootNat_eq_bernoulli :
    fairRootLaw ℕ = (LetterDistribution.uniform 2 (by decide)).bernoulli := by
  let α := LetterDistribution.uniform 2 (by decide)
  have hα : α.toPMF.toMeasure = finiteUniformLaw (Fin 2) := by
    apply finiteUniform_eq_of_singletons
    intro a
    rw [LetterDistribution.toPMF,BernoulliFinite.letterPMF_singleton,Fintype.card_fin]
    change ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹
    rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  have hf : fairRootBit = finiteUniformLaw (Fin 2) := by
    apply finiteUniform_eq_of_singletons
    intro a
    rw [fairRootBit,uniformOn_univ,Fintype.card_fin]
    simp
  change fairRootLaw ℕ = α.bernoulli
  unfold fairRootLaw LetterDistribution.bernoulli DoobSelection.bernoulli
  rw [hf,hα]

private theorem count_forcing_matches (z : ℕ → Fin 2) (W : List (Fin 2)) (m : ℕ) :
    ((Finset.range m).filter (fun i => prefixList (fun j => z (i*W.length+j)) W.length = W)).card =
      stepBlockCount z W W.length 0 m := by
  unfold stepBlockCount blockIndicator
  simp only [Nat.zero_add,beq_iff_eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- The discarded source can be projected injectively from any fair
root tape. Almost surely its forcing-word count is bounded below
linearly, with an additive allowance for short prefixes. -/
theorem selectorDiscardMatch_ae_linear {I : Type*} (addr : ℕ → I)
    (ha : Function.Injective addr) (W : List (Fin 2)) (hW : 0 < W.length) :
    ∀ᵐ x ∂fairRootLaw I, ∃ A : ℕ, ∀ m,
      m ≤ A*(stepBlockCount (fun i => x (addr i)) W W.length 0 m+1) := by
  let α := LetterDistribution.uniform 2 (by decide)
  let f (x : I → Fin 2) (i : ℕ) := x (addr i)
  have hm : MeasurePreserving f (fairRootLaw I) α.bernoulli := by
    refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (addr i)),?_⟩
    rw [← fairRootNat_eq_bernoulli]
    unfold fairRootLaw
    exact Measure.map_infinitePi_infinitePi_of_inj ha
  have hp : 0 < α.wordMass W := by
    rw [show α = LetterDistribution.uniform 2 (by decide) from rfl,LetterDistribution.uniform_wordMass]
    positivity
  filter_upwards [hm.quasiMeasurePreserving.ae
    (α.ae_stepBlockFrequency_tendsto W 0 hW)] with x hx
  let p := α.wordMass W/2
  have hp' : 0 < p := half_pos hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_order.1 hx).1 p (by dsimp [p]; linarith))
  obtain ⟨A,hA⟩ := exists_nat_gt (1/p)
  refine ⟨max A T,fun m => ?_⟩
  by_cases h : T ≤ m
  · let n := stepBlockCount (f x) W W.length 0 m
    have ht : p < (n : ℝ)/m := hT m h
    have hm' : 0 < (m : ℝ) := by
      by_contra! hn
      have he : (m : ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
      rw [he,div_zero] at ht
      exact hp'.not_gt ht
    have hn := (lt_div_iff₀ hm').mp ht
    have hprod := (div_lt_iff₀ hp').mp hA
    have hreal : (m : ℝ) ≤ (A : ℝ)*n := by
      nlinarith only [mul_le_mul_of_nonneg_right hprod.le hm'.le,
        mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg (α := ℝ) A)]
    have hnat : m ≤ A*n := by exact_mod_cast hreal
    exact hnat.trans (Nat.mul_le_mul (le_max_left _ _) (Nat.le_succ _))
  · exact (le_of_not_ge h).trans ((le_max_right A T).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

/-- For almost every discarded stream, the number of physical steps
is at most a fixed multiple of the selected count plus one. The
multiple works for every selected stream and class starting state. -/
theorem selectorDiscard_ae_linear_time {I : Type*} (addr : ℕ → I)
    (ha : Function.Injective addr) {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (t : Fin q)
    (ht : t ∈ C) (hk : S.keep t = true) :
    ∀ᵐ x ∂fairRootLaw I, ∃ B : ℕ, ∀ s ∈ C, ∀ (y : ℕ → Fin 2) (N : ℕ),
      N ≤ B*((S.select s (selectorCausalWord S s y (fun i => x (addr i)) N)).length+1) := by
  obtain ⟨W,hW⟩ := selectorClass_common_word S C hC t ht [0]
  have hL : 0 < W.length := by
    obtain ⟨a,b,h,_⟩ := hW t ht
    rw [h]
    simp
  filter_upwards [selectorDiscardMatch_ae_linear addr ha W hL] with x hx
  obtain ⟨A,hA⟩ := hx
  refine ⟨W.length*(A+1)+1,?_⟩
  intro s hs y N
  let z (i : ℕ) := x (addr i)
  let K := (S.select s (selectorCausalWord S s y z N)).length
  let D := selectorDiscardCount S s y z N
  let m := D/W.length
  have hK : K ≤ N :=
    (S.select_length_le s _).trans_eq (selectorCausalWord_length S s y z N)
  have he : D+K = N := Nat.sub_add_cancel hK
  have hcount := selectorDiscardMatch_count_le S C hC s hs t hk W hW hL y z N
  change ((Finset.range m).filter _).card ≤ K at hcount
  rw [count_forcing_matches] at hcount
  have hm := (hA m).trans (Nat.mul_le_mul_left A (Nat.add_le_add_right hcount 1))
  have hmb : m+1 ≤ (A+1)*(K+1) := by
    rw [Nat.add_mul,one_mul]
    omega
  have hD : D ≤ W.length*(m+1) := by
    have hdiv := Nat.mod_add_div D W.length
    have hmod := Nat.mod_lt D hL
    change D%W.length+W.length*m = D at hdiv
    rw [Nat.mul_succ]
    omega
  calc
    N = D+K := he.symm
    _ ≤ W.length*(m+1)+K := Nat.add_le_add_right hD _
    _ ≤ W.length*((A+1)*(K+1))+(K+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hmb) (Nat.le_succ _)
    _ = (W.length*(A+1)+1)*(K+1) := by ring

end
end Agafonov.Algthermo.Heads
