module
public import Agafonov.Algthermo.StorageGibbs.PrefixSecondMoment
@[expose] public section

/-!
# Finite future observations of prefix likelihoods

The stability argument in *Gibbs-generic likelihood ratios*, §4,
tests each prefix measure against a finite future observable with
conditional mean zero under the reference law.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Filter Topology
open scoped BigOperators

/-- Summation over finite words splits at any prescribed cut. -/
theorem wordSum_split {b : ℕ} {R : Type*} [AddCommMonoid R] (f : List (Fin b) → R) (n k : ℕ) :
    (∑ w : Fin (n+k) → Fin b, f (List.ofFn w)) =
      ∑ u : Fin n → Fin b, ∑ v : Fin k → Fin b, f (List.ofFn u ++ List.ofFn v) := by
  calc
    _ = ∑ z : (Fin n → Fin b) × (Fin k → Fin b),
        f (List.ofFn (Fin.append z.1 z.2)) :=
      (Fintype.sum_equiv (Fin.appendEquiv (α := Fin b) n k)
        (fun z => f (List.ofFn (Fin.append z.1 z.2)))
        (fun w => f (List.ofFn w)) (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [List.ofFn_fin_append]

/-- A bounded consistent likelihood has vanishing mean absolute
evaluation against any fixed future observable of reference conditional mean zero. -/
theorem prefixObservation_tendsto_zero {b : ℕ} (P N : List (Fin b) → ℝ) (B : ℝ)
    (hP : ∀ w, 0 < P w)
    (hp₁ : ∀ n, (∑ w : Fin n → Fin b, P (List.ofFn w)) = 1)
    (hn : ∀ w, 0 ≤ N w)
    (hB : ∀ w, N w ≤ B * P w)
    (hpCons : ∀ k u, (∑ v : Fin k → Fin b, P (u ++ List.ofFn v)) = P u)
    (hnCons : ∀ k u, (∑ v : Fin k → Fin b, N (u ++ List.ofFn v)) = N u)
    (k : ℕ) (g : (Fin k → Fin b) → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ v, |g v| ≤ C)
    (hcenter : ∀ u, (∑ v, P (u ++ List.ofFn v) * g v) = 0) :
    Tendsto (fun n : ℕ => ∑ u : Fin n → Fin b,
      |∑ v, N (List.ofFn u ++ List.ofFn v) * g v|) atTop (𝓝 0) := by
  let D (w : List (Fin b)) := N w / P w
  let S (n : ℕ) := ∑ u : Fin n → Fin b, P (List.ofFn u) * D (List.ofFn u)^2
  have hD (w : List (Fin b)) : P w * D w = N w := by
    dsimp [D]
    field_simp [(hP w).ne']
  have hDv (w : List (Fin b)) : 0 ≤ D w ∧ D w ≤ B :=
    ⟨div_nonneg (hn w) (hP w).le, (div_le_iff₀ (hP w)).mpr (hB w)⟩
  have hdiff (n j : ℕ) :
      (∑ u : Fin n → Fin b, ∑ v : Fin j → Fin b,
        P (List.ofFn u ++ List.ofFn v) * (D (List.ofFn u ++ List.ofFn v) - D (List.ofFn u))^2) =
      S (n+j) - S n := by
    rw [prefixSecondMoment_sub
      (fun (u : Fin n → Fin b) (v : Fin j → Fin b) => P (List.ofFn u ++ List.ofFn v))
      (fun u => P (List.ofFn u)) (fun u => D (List.ofFn u))
      (fun u v => D (List.ofFn u ++ List.ofFn v)) (fun _ => hpCons j _)
      (fun u => by simp only [hD]; exact hnCons j (List.ofFn u))]
    rw [show S (n+j) = _ from wordSum_split (fun w => P w * D w^2) n j]
  have hmono : Monotone S := by
    intro n m hnm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnm
    apply sub_nonneg.mp
    rw [← hdiff]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hP _).le (sq_nonneg _)
  have hbound : BddAbove (Set.range S) := by
    refine ⟨B^2, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      S n ≤ ∑ w : Fin n → Fin b, P (List.ofFn w) * B^2 :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hDv _).1 (hDv _).2 _) (hP _).le
      _ = B^2 := by rw [← Finset.sum_mul, hp₁ n, one_mul]
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
    (prefixSecondMoment_increment_tendsto_zero S hmono hbound k)
  have ht' : Tendsto (fun n => Real.sqrt (S (n+k) - S n) * C) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using ht.mul_const C
  have hpoint (n : ℕ) (u : Fin n → Fin b) :
      |∑ v, N (List.ofFn u ++ List.ofFn v) * g v| ≤
        (∑ v : Fin k → Fin b, P (List.ofFn u ++ List.ofFn v) *
          |D (List.ofFn u ++ List.ofFn v) - D (List.ofFn u)|) * C := by
    let a := List.ofFn u
    have he :
        (∑ v, N (a ++ List.ofFn v) * g v) =
          ∑ v, P (a ++ List.ofFn v) * (D (a ++ List.ofFn v) - D a) * g v := by
      simp_rw [mul_sub, sub_mul, hD, mul_right_comm _ (D a), Finset.sum_sub_distrib,
        ← Finset.sum_mul, hcenter, zero_mul, sub_zero]
    change |∑ v, N (a ++ List.ofFn v) * g v| ≤ _
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    rw [abs_mul, abs_mul, abs_of_pos (hP _)]
    exact mul_le_mul_of_nonneg_left (hg v) (mul_nonneg (hP _).le (abs_nonneg _))
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun n => ?_) ht'
  have hprob : (∑ u : Fin n → Fin b, ∑ v : Fin k → Fin b, P (List.ofFn u ++ List.ofFn v)) = 1 := by
    rw [← wordSum_split, hp₁ (n+k)]
  have hs := prefixAbsoluteMoment_le
    (fun (u : Fin n → Fin b) (v : Fin k → Fin b) => P (List.ofFn u ++ List.ofFn v))
    (fun u v => D (List.ofFn u ++ List.ofFn v) - D (List.ofFn u)) (fun _ _ => (hP _).le) hprob
  rw [hdiff] at hs
  calc
    _ ≤ _ := Finset.sum_le_sum fun u _ => hpoint n u
    _ = _ * C := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hC

end Agafonov.Algthermo.StorageGibbs
