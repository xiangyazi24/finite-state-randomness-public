module
public import Agafonov.Algthermo.PairProfileObservations
public import Agafonov.Kamae1973.SectionFiveFactorEntropy
public import Agafonov.Kamae1973.FiniteLawFactorEntropy
@[expose] public section

/-!
# Entropy of finite observations and subsamples

The mask traces of item 7, Theorem S are finite observations of
arithmetic subsamples. A dominated subsample law costs at most its
mass ratio times the entropy of the full sample.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973
open scoped BigOperators Classical

noncomputable section

/-- The entropy of the empirical law of finite sample values. -/
def sampleEntropy {A : Type*} [Fintype A] (x : ℕ → A) (N : ℕ) : ℝ :=
  finiteLawEntropy (fun a => frequency (fun t => x t = a) N)

/-- An empirical sample assigns nonnegative mass to each observation. -/
theorem sampleMass_nonneg {A : Type*} (x : ℕ → A) (N : ℕ) (a : A) :
    0 ≤ frequency (fun t => x t = a) N := by
  unfold frequency
  positivity

/-- The empirical masses at a positive cutoff sum to one. -/
theorem sampleMass_sum {A : Type*} [Fintype A] (x : ℕ → A) {N : ℕ} (hN : 0 < N) :
    (∑ a, frequency (fun t => x t = a) N) = 1 := by
  have h := observed_frequency_eq_pushforward x (fun _ => ()) () N
  simp only [samplePushforward, ite_true] at h
  rw [← h]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [frequency, hN']

/-- A deterministic observation of a finite sample cannot increase entropy. -/
theorem sampleEntropy_factor {A B : Type*} [Fintype A] [Fintype B]
    (x : ℕ → A) (g : A → B) {N : ℕ} (hN : 0 < N) :
    sampleEntropy (g ∘ x) N ≤ sampleEntropy x N := by
  unfold sampleEntropy
  have he : (fun a => frequency (fun t => (g ∘ x) t = a) N) =
      finitePushforward g (fun w => frequency (fun t => x t = w) N) := by
    funext a
    exact observed_frequency_eq_pushforward x g a N
  rw [he]
  exact finiteLawEntropy_pushforward_le g _ (sampleMass_nonneg x N) (sampleMass_sum x hN)

/-- Observation entropy is bounded by the sum of the entropies of its
two coordinate observations. -/
theorem sampleEntropy_pair {A B : Type*} [Fintype A] [Fintype B]
    (x : ℕ → A) (y : ℕ → B) {N : ℕ} (hN : 0 < N) :
    sampleEntropy (fun t => (x t, y t)) N ≤ sampleEntropy x N + sampleEntropy y N := by
  let z (t : ℕ) := (x t, y t)
  let p (a : A × B) := frequency (fun t => z t = a) N
  have hfst : finiteFstMarginal p = fun a => frequency (fun t => x t = a) N := by
    funext a
    rw [show (fun t => x t = a) = (fun t => (z t).1 = a) by rfl,
      observed_frequency_eq_pushforward]
    unfold samplePushforward finiteFstMarginal
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [p]
  have hsnd : finiteSndMarginal p = fun a => frequency (fun t => y t = a) N := by
    funext a
    rw [show (fun t => y t = a) = (fun t => (z t).2 = a) by rfl,
      observed_frequency_eq_pushforward]
    unfold samplePushforward finiteSndMarginal
    rw [Fintype.sum_prod_type]
    simp [p]
  change finiteLawEntropy p ≤ _
  simpa only [hfst, hsnd, sampleEntropy] using
    finiteLawEntropy_le_add_marginals p (sampleMass_nonneg z N) (sampleMass_sum z hN)

/-- Entropy of a finite observation never exceeds the logarithm of
the number of possible values. -/
theorem sampleEntropy_le_log_card {A : Type*} [Fintype A] (x : ℕ → A)
    {N : ℕ} (hN : 0 < N) :
    sampleEntropy x N ≤ Real.log (Fintype.card A : ℝ) := by
  unfold sampleEntropy
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using finiteLawEntropy_le_log_ncard_of_support
    (fun a => frequency (fun t => x t = a) N) Set.univ (Set.toFinite _)
    (sampleMass_nonneg x N) (sampleMass_sum x hN) (fun _ _ => Set.mem_univ _)

/-- A law dominated pointwise by a multiple of another probability law
has entropy at most that multiple of the other entropy. -/
theorem finiteLawEntropy_le_of_domination {A : Type*} [Fintype A] (p q : A → ℝ)
    (h₀ : ∀ a, 0 ≤ p a) (h₁ : ∀ a, 0 ≤ q a) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    {M : ℝ} (hM : 0 ≤ M) (hdom : ∀ a, p a ≤ M * q a) :
    finiteLawEntropy p ≤ M * finiteLawEntropy q := by
  have hqle (a : A) : q a ≤ 1 := by
    calc
      q a ≤ ∑ b, q b := Finset.single_le_sum (fun b _ => h₁ b) (Finset.mem_univ a)
      _ = 1 := hq
  have hsupport (a : A) (hpa : 0 < p a) : 0 < q a := by
    by_contra! h
    exact (not_le_of_gt hpa) ((hdom a).trans
      (mul_nonpos_of_nonneg_of_nonpos hM h))
  have hgap : 0 ≤ ∑ a, (p a * (Real.log (p a) - Real.log (q a)) - (p a - q a)) :=
    Finset.sum_nonneg (fun a _ => gibbsGap_nonneg (h₀ a) (h₁ a) (hsupport a))
  simp only [mul_sub, Finset.sum_sub_distrib, hp, hq, sub_self, sub_zero] at hgap
  unfold finiteLawEntropy Real.negMulLog
  calc
    _ ≤ ∑ a, -(p a * Real.log (q a)) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    _ ≤ ∑ a, M * (-(q a) * Real.log (q a)) := by
      apply Finset.sum_le_sum
      intro a _
      have hlog : 0 ≤ -Real.log (q a) := neg_nonneg.mpr (Real.log_nonpos (h₁ a) (hqle a))
      have H := mul_le_mul_of_nonneg_right (hdom a) hlog
      convert H using 1 <;> ring
    _ = _ := (Finset.mul_sum _ _ _).symm

end

end Agafonov.Algthermo.Order
