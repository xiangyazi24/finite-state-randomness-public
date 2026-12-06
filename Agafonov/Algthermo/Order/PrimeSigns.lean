module
public import Agafonov.Algthermo.Order.MultiplicativeMoments
public import Agafonov.Algthermo.Order.GroupQueries
public import Agafonov.Algthermo.Order.FairBitLaw
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section

/-!
# The independent-prime construction of multiplicative signs

For the existence input in item 7, Theorem 2, choosing one independent
fair bit per prime gives a completely multiplicative tape. A product
with an odd prime exponent has mean zero.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory
open scoped BigOperators Classical ENNReal

noncomputable section

/-- Extend the bits at primes by complete multiplicativity in sign notation. -/
def primeBitTape (z : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  n.factorization.sum fun p a => a • z p

/-- The independent-prime extension is completely multiplicative at positive indices. -/
theorem primeBitTape_mul (z : ℕ → Fin 2) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    primeBitTape z (m * n) = primeBitTape z m + primeBitTape z n := by
  unfold primeBitTape
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.sum_add_index' (fun p => zero_nsmul (z p))
    (fun p a b => add_nsmul (z p) a b)

private theorem letterSign_nsmul (a : ℕ) (b : Fin 2) :
    kernelLetterSign (a • b) = kernelLetterSign b ^ a := by
  induction a with
  | zero => simp [kernelLetterSign]
  | succ a ih => rw [succ_nsmul, letterSign_add, ih, pow_succ, mul_comm]

private theorem letterSign_sum {I : Type*} (S : Finset I) (f : I → Fin 2) :
    kernelLetterSign (∑ i ∈ S, f i) = ∏ i ∈ S, kernelLetterSign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [kernelLetterSign]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, letterSign_add, ih]

/-- The sign at an integer is the product of the prime signs raised to their exponents. -/
theorem primeBitTape_sign (z : ℕ → Fin 2) (n : ℕ) :
    kernelLetterSign (primeBitTape z n) =
      ∏ p ∈ n.factorization.support, kernelLetterSign (z p) ^ n.factorization p := by
  unfold primeBitTape Finsupp.sum
  rw [letterSign_sum]
  simp only [letterSign_nsmul]

private theorem fair_odd_power_integral {a : ℕ} (ha : Odd a) :
    (∫ b, kernelLetterSign b ^ a ∂fairBitLaw) = 0 := by
  unfold fairBitLaw
  rw [PMF.integral_eq_sum]
  simp only [fairBitPMF, PMF.ofFintype_apply, smul_eq_mul,
    ← Finset.mul_sum, letterSign_odd_power_sum ha, mul_zero]

/-- The independent-prime law kills a moment if the argument has
an odd exponent at any prime. -/
theorem primeBitTape_mean_of_odd_exponent (n p : ℕ)
    (hp : Odd (n.factorization p)) :
    (∫ z, kernelLetterSign (primeBitTape z n)
      ∂Measure.infinitePi (fun _ => fairBitLaw)) = 0 := by
  simp_rw [primeBitTape_sign]
  let S := n.factorization.support
  let law : ℕ → Measure (Fin 2) := fun _ => fairBitLaw
  let μ := Measure.infinitePi law
  have hcoord : ProbabilityTheory.iIndepFun (fun k (z : ℕ → Fin 2) => z k) μ :=
    ProbabilityTheory.iIndepFun_infinitePi (P := law) (X := fun _ (a : Fin 2) => a)
      (fun _ => measurable_id)
  have hs := hcoord.precomp (g := fun i : S => (i : ℕ)) Subtype.val_injective
  have heq (z : ℕ → Fin 2) :
      (∏ k ∈ n.factorization.support, kernelLetterSign (z k) ^ n.factorization k) =
        ∏ k : S, kernelLetterSign (z k) ^ n.factorization k :=
    (Finset.prod_coe_sort S _).symm
  simp_rw [heq]
  rw [hs.integral_fun_prod_comp (fun k => (measurable_pi_apply (k : ℕ)).aemeasurable)
    (fun k => (measurable_of_finite (fun a => kernelLetterSign a ^ n.factorization (k : ℕ))).aestronglyMeasurable)]
  have hpS : p ∈ S := Finsupp.mem_support_iff.mpr (by
    intro he
    rw [he] at hp
    exact (by decide : ¬ Odd (0 : ℕ)) hp)
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨p, hpS⟩ : S))
  have H := integral_map (μ := μ) (φ := fun z : ℕ → Fin 2 => z p)
    (measurable_pi_apply p).aemeasurable
    (f := fun b => kernelLetterSign b ^ n.factorization p)
    (measurable_of_finite _).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at H
  exact H.symm.trans (fair_odd_power_integral hp)

end

end Agafonov.Algthermo.Order
