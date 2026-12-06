module
public import Agafonov.Algthermo.Energy.WeightedExpectation
@[expose] public section

/-!
# Expected energy of the planting mixture

The expectation inequality of §4 of *Partition functions of finite-state
energies and loss of normality* evaluates a sequence of independent
mixture slots by conditioning on their base or planted law.
-/

namespace Agafonov.Algthermo.Energy

private theorem planting_tsum_affine {Ω : Type*} {f g : Ω → ℝ} (hf : Summable f)
    (hg : Summable g) (a b : ℝ) :
    (∑' x : Ω, (a * f x + b * g x)) = a * (∑' x, f x) + b * (∑' x, g x) := by
  rw [(hf.mul_left a).tsum_add (hg.mul_left b), tsum_mul_left, tsum_mul_left]

/-- Conditioning on the mixture choice at any selected slot. -/
theorem plantingWeightedExpect_expose {Ω : Type*} {ℓ : Ω → ℝ}
    (Q R : PlantingLaw Ω ℓ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (s t : List (PlantingLaw Ω ℓ)) (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F) :
    plantingWeightedExpect (s ++ Q.mix R hη0 hη1 :: t) F =
      (1 - η) * plantingWeightedExpect (s ++ Q :: t) F +
        η * plantingWeightedExpect (s ++ R :: t) F := by
  induction s generalizing F with
  | nil =>
      let f : Ω → ℝ := fun x => Q.mass x * plantingWeightedExpect t (fun xs => F (x :: xs))
      let g : Ω → ℝ := fun x => R.mass x * plantingWeightedExpect t (fun xs => F (x :: xs))
      have hf : Summable f := (plantingWeightedExpect_integrand_summable Q t hF).of_norm
      have hg : Summable g := (plantingWeightedExpect_integrand_summable R t hF).of_norm
      change (∑' x, ((1 - η) * Q.mass x + η * R.mass x) *
          plantingWeightedExpect t (fun xs => F (x :: xs))) = _
      calc
        _ = ∑' x : Ω, ((1 - η) * f x + η * g x) := by
          apply tsum_congr
          intro x
          dsimp only [f, g]
          ring
        _ = _ := planting_tsum_affine hf hg _ _
  | cons p s ih =>
      let f : Ω → ℝ := fun x =>
        p.mass x * plantingWeightedExpect (s ++ Q :: t) (fun xs => F (x :: xs))
      let g : Ω → ℝ := fun x =>
        p.mass x * plantingWeightedExpect (s ++ R :: t) (fun xs => F (x :: xs))
      have hf : Summable f := (plantingWeightedExpect_integrand_summable p _ hF).of_norm
      have hg : Summable g := (plantingWeightedExpect_integrand_summable p _ hF).of_norm
      change (∑' x, p.mass x *
        plantingWeightedExpect (s ++ Q.mix R hη0 hη1 :: t) (fun xs => F (x :: xs))) = _
      calc
        _ = ∑' x : Ω, ((1 - η) * f x + η * g x) := by
          apply tsum_congr
          intro x
          rw [ih (fun xs => F (x :: xs)) (plantingLengthBound_cons hF x)]
          dsimp only [f, g]
          ring
        _ = _ := planting_tsum_affine hf hg _ _

/-- The planting bound for countable iid laws with finite length moment. -/
theorem plantingWeightedExpect_le {Ω : Type*} {ℓ : Ω → ℝ}
    (Q R : PlantingLaw Ω ℓ) {η K a z : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F)
    (hsub : ∀ xs ys, F (xs ++ ys) ≤ F xs + F ys) (hK : 0 ≤ K) (hzero : F [] = 0)
    (hbase : ∀ k : ℕ, 0 < k → plantingWeightedExpect (List.replicate k Q) F ≤ K + (k : ℝ) * a)
    (hplant : (∑' x, R.mass x * F [x]) ≤ z) (n : ℕ) :
    plantingWeightedExpect (List.replicate n (Q.mix R hη0 hη1)) F ≤
      K + (n : ℝ) * ((1 - η) * a + η * (K + z)) := by
  apply plantingExpectation_le (fun s => plantingWeightedExpect s F) Q R (Q.mix R hη0 hη1)
    η K a z hη0 hη1 (plantingWeightedExpect_cut F hF hsub)
  · intro s t
    exact plantingWeightedExpect_expose Q R hη0 hη1 s t F hF
  · intro k
    cases k with
    | zero => simpa only [List.replicate_zero, plantingWeightedExpect, hzero, Nat.cast_zero,
        zero_mul, add_zero] using hK
    | succ k => exact hbase (k + 1) (Nat.zero_lt_succ _)
  · exact hplant


end Agafonov.Algthermo.Energy
