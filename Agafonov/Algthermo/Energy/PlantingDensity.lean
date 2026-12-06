module
public import Agafonov.Algthermo.Energy.DensityPerturbation
public import Agafonov.Algthermo.Energy.ReturnWindowCovariance
@[expose] public section

/-!
# Finite-event mass under planting

The product formula for the squared density and Cauchy--Schwarz bound
the original mass of the energy-deficit event in §4 of
*Partition functions of finite-state energies and loss of normality*.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- A finite-support law has a centered perturbation with finite
nonnegative second moment relative to a strictly positive law. -/
theorem exists_plantingDensity_secondMoment {Ω : Type*} {ℓ : Ω → ℝ}
    (Q R : PlantingLaw Ω ℓ) (hQ : ∀ x, 0 < Q.mass x)
    (S : Finset Ω) (hS : ∀ x ∉ S, R.mass x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧
      HasSum (fun x => Q.mass x * (R.mass x / Q.mass x - 1)) 0 ∧
      HasSum (fun x => Q.mass x * (R.mass x / Q.mass x - 1)^2) D := by
  classical
  let H : Ω → ℝ := fun x => R.mass x ^ 2 / Q.mass x
  have hs : HasSum H (∑ x ∈ S, H x) := by
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    simp [H, hS x hx]
  have h₁ (x) : Q.mass x * (R.mass x / Q.mass x - 1) = R.mass x - Q.mass x := by
    field_simp [(hQ x).ne']
  have h₂ (x) : Q.mass x * (R.mass x / Q.mass x - 1)^2 =
      H x - 2 * R.mass x + Q.mass x := by
    dsimp [H]
    field_simp [(hQ x).ne']
    ring
  have hcenter : HasSum (fun x => Q.mass x * (R.mass x / Q.mass x - 1)) 0 := by
    simp_rw [h₁]
    simpa only [sub_self] using R.total.sub Q.total
  have hsecond : HasSum (fun x => Q.mass x * (R.mass x / Q.mass x - 1)^2)
      ((∑ x ∈ S, H x) - 2 * 1 + 1) := by
    simp_rw [h₂]
    exact (hs.sub (R.total.mul_left 2)).add Q.total
  exact ⟨_, hsecond.tsum_eq ▸ tsum_nonneg (fun x => mul_nonneg (Q.nonneg x) (sq_nonneg _)),
    hcenter, hsecond⟩

/-- A finite event with large mass under independent planting pays at
most the exponential squared-density cost under the original law. -/
theorem plantingEvent_sq_le {Ω : Type*} {ℓ : Ω → ℝ}
    (Q R : PlantingLaw Ω ℓ) (hQ : ∀ x, 0 < Q.mass x)
    {D η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hcenter : HasSum (fun x => Q.mass x * (R.mass x / Q.mass x - 1)) 0)
    (hsecond : HasSum (fun x => Q.mass x * (R.mass x / Q.mass x - 1)^2) D)
    {n : ℕ} (E : Finset (Fin n → Ω)) :
    (∑ x ∈ E, plantingTupleWeight (Q.mix R hη0 hη1) x)^2 ≤
      (∑ x ∈ E, plantingTupleWeight Q x) * (1 + η^2 * D)^n := by
  let g (x : Ω) := R.mass x / Q.mass x - 1
  let d (x : Ω) := 1 + η * g x
  let ρ (y : Fin n → Ω) := ∏ i, d (y i)
  have hd (x) : Q.mass x * d x = (Q.mix R hη0 hη1).mass x := by
    dsimp [d, g, PlantingLaw.mix]
    field_simp [(hQ x).ne']
    ring
  have hproduct (y) : plantingTupleWeight Q y * ρ y =
      plantingTupleWeight (Q.mix R hη0 hη1) y := by
    simp only [plantingTupleWeight, ρ, ← Finset.prod_mul_distrib, hd]
  have hsingle : HasSum (fun x => Q.mass x * (d x)^2) (1 + η^2 * D) :=
    perturbDensity_hasSum_sq Q.mass g Q.total hcenter hsecond η
  have hs := returnWindow_product_hasSum n (fun _ x => Q.mass x * (d x)^2)
    (fun _ => 1 + η^2 * D) (fun _ x => mul_nonneg (Q.nonneg x) (sq_nonneg _))
    (fun _ => hsingle)
  have hsum : HasSum (fun y => plantingTupleWeight Q y * (ρ y)^2) ((1 + η^2 * D)^n) := by
    simpa only [plantingTupleWeight, ρ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] using hs
  have h := eventSq_le_mass_mul_tsumDensitySq (plantingTupleWeight Q) ρ
    (fun x => Finset.prod_nonneg fun i _ => Q.nonneg (x i)) hsum.summable E
  simpa only [hproduct, hsum.tsum_eq] using h


end Agafonov.Algthermo.Energy
