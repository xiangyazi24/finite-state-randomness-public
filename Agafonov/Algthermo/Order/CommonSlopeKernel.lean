module
public import Agafonov.Algthermo.NullKernelBlockTests
public import Agafonov.Algthermo.PairProfileObservations
public import Agafonov.Kamae1973.CorrelatedJoining
public import Agafonov.Kamae1973.PairGenericPainting
public import Agafonov.Kamae1973.EntropyIncrements
@[expose] public section

/-!
# Common-slope kernels from a positive-entropy mask

For the non-deterministic mask argument of item 7, Theorem P, a
correlated joining can supply a bounded innovation on one effective patch.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators

noncomputable section

/-- The centered indicator of a chosen binary letter, scaled to take
values in the interval from minus one to one. -/
def centeredBit (a x : Fin 2) : ℝ :=
  2 * (if x = a then 1 else 0) - 1

/-- The absolute value of a centered binary letter indicator is at most one. -/
theorem centeredBit_bound (a x : Fin 2) : |centeredBit a x| ≤ 1 := by
  unfold centeredBit
  split_ifs <;> norm_num

private theorem centeredBit_sum (a : Fin 2) : ∑ x, centeredBit a x = 0 := by
  norm_num [centeredBit, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Centered letters of a binary normal tape have zero mixed moments
on distinct affine cells with a common slope. -/
theorem commonSlopeKernel_of_normal (x : ℕ → Fin 2) (hx : IsNormal x) (a : Fin 2) :
    NullKernel (some 1) (fun t => centeredBit a (x t)) := by
  classical
  refine ⟨⟨1, fun t => centeredBit_bound a _⟩, ?_⟩
  intro r hr f hf hs
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let y (t : ℕ) (j : Fin r) := x ((f j).cell t)
  have hcount : (Finset.univ.image fun j => (f j).slope).card ≤ 1 :=
    hs 1 (by simp)
  have Hlaw (w : Fin r → Fin 2) :
      Tendsto (frequency (fun t => y t = w)) atTop (𝓝 (((2 : ℝ)^r)⁻¹)) := by
    have H := affine_tuple_uniform_of_grouped_words (A := Fin r) (by decide : 0 < 2) x
      (by simpa only [JointNormal, prefixList] using (oneSlope (by decide) x).mpr hx)
      (fun j => (f j).slope) (fun j => (f j).offset) (fun j => (f j).positive)
      (fun _ _ h => hf (forms_eq_of_coordinates _ _ (congrArg Prod.fst h)
        (congrArg Prod.snd h))) hcount w
    simpa only [Fintype.card_fin, Nat.cast_ofNat, y, AffineForm.cell] using H
  have hsign : (∑ w : Fin r → Fin 2, ∏ j, centeredBit a (w j)) = 0 := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) b => centeredBit a b)]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r)) (centeredBit_sum a)
  exact scalarCesaro_uniform_centered y (fun w => ∏ j, centeredBit a (w j)) _ Hlaw hsign

private theorem singleton_empiricalLaw {A : Type*} [DecidableEq A]
    (y : ℕ → A) (a : A) (N : ℕ) :
    empiricalLaw y N 1 (fun _ => a) = frequency (fun t => y t = a) N := by
  have E := sliding_empirical_eq_frequency y N 1 (fun _ => a)
  change empiricalLaw y N 1 (fun _ => a) =
    frequency (fun t => (fun j : Fin 1 => y (t + j.val)) = fun _ => a) N at E
  rw [E]
  congr 1
  funext t
  apply propext
  constructor
  · intro H
    simpa using congrFun H (0 : Fin 1)
  · intro H
    funext i
    simpa [Fin.eq_zero i] using H

/-- Non-complete determinism gives a common-slope kernel with positive
linear correlation at physical cutoffs of the given mask. -/
theorem exists_commonSlopeKernel_of_nonCD (y : ℕ → Bool) (hy : ¬ IsCompletelyDeterministic y) :
    ∃ v : ℕ → ℝ, NullKernel (some 1) v ∧ (∀ t, |v t| ≤ 1) ∧
      ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ c : ℝ, 0 < c ∧
        Tendsto (fun k => scalarCesaro (fun t => if y t then v t else 0) (N k))
          atTop (𝓝 c) := by
  classical
  unfold IsCompletelyDeterministic at hy
  obtain ⟨S, hs⟩ := not_forall.mp hy
  obtain ⟨μ, hμ⟩ := not_forall.mp hs
  obtain ⟨hprofile, hzero⟩ := Classical.not_imp.mp hμ
  have hrate : 0 < μ.entropyRate := lt_of_le_of_ne (entropyRate_nonneg μ) (Ne.symm hzero)
  let P := LetterDistribution.uniform 2 (by decide)
  have hpoint : ¬ IsPointMass P := by
    rintro ⟨a, ha⟩
    norm_num [P, LetterDistribution.uniform] at ha
  obtain ⟨a, δ, hδ, ν, hfst, hsnd, hgap⟩ := correlatedJoining P μ hpoint hrate
  obtain ⟨x, hx, N, hN, hNS, Hν⟩ :=
    exists_weightedNormal_pair_generic P y S μ ν hprofile hfst hsnd
  let v (t : ℕ) := centeredBit a (x t)
  have hx' := (isWeightedNormal_uniform_iff (by decide) x).mp hx
  refine ⟨v, commonSlopeKernel_of_normal x hx' a, (fun _ => centeredBit_bound _ _),
    N, hN, 2 * ν.law 1 (fun _ => (a, true)) - μ.law 1 (fun _ => true), ?_, ?_⟩
  · change P.prob a * μ.law 1 (fun _ => true) + δ ≤ _ at hgap
    norm_num [P, LetterDistribution.uniform] at hgap
    linarith
  · have Hy := IsLimitProfile.tendsto_comp_of_mem hprofile hN.tendsto_atTop hNS 1
      (fun _ => true)
    have Hpair := Hν 1 (fun _ => (a, true))
    have H := (Hpair.const_mul 2).sub Hy
    apply H.congr
    intro k
    rw [singleton_empiricalLaw, singleton_empiricalLaw, event_frequency_eq_sum,
      event_frequency_eq_sum]
    simp only [scalarCesaro]
    rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    cases h : y t <;> simp [v, centeredBit]

end

end Agafonov.Algthermo.Order
