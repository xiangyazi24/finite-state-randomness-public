module
public import Agafonov.Algthermo.Energy.ChannelIncrementVariance
@[expose] public section

/-!
# Variance under bounded replacement of return blocks

This supplies the upper variance estimate for the criterion in Theorem C.

The conditional means in the variance criterion are indexed by the
observed prefix. Bounded replacement controls the difference between
two conditional means after exposing one more coordinate. Centering
these differences gives the sequential increments used in the
channel increment variance estimate.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

private theorem replacementConditional_diff_le {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (B : Ω → ℝ) (b L K : ℝ)
    (hB : HasSum (fun x => p.mass x * B x) b)
    (hpair : ∀ x y, |B x - B y| ≤ L * (ℓ x + ℓ y) + 2 * K) (x : Ω) :
    |B x - b| ≤ L * ℓ x + (L * p.meanLength + 2 * K) := by
  let g := fun y => p.mass y * (B x - B y)
  let d := fun y => p.mass y * (L * (ℓ x + ℓ y) + 2 * K)
  let C := L * ℓ x + (L * p.meanLength + 2 * K)
  have hg : HasSum g (B x - b) := by
    simpa only [g, mul_sub, one_mul] using (p.total.mul_right (B x)).sub hB
  have hd : HasSum d C := by
    have h := (p.total.mul_right (L * ℓ x + 2 * K)).add (p.moment_summable.hasSum.mul_left L)
    change HasSum (fun y => p.mass y * (L * ℓ x + 2 * K) + L * (p.mass y * ℓ y))
      (1 * (L * ℓ x + 2 * K) + L * p.meanLength) at h
    have he : d = (fun y => p.mass y * (L * ℓ x + 2 * K) + L * (p.mass y * ℓ y)) := by
      funext y
      dsimp [d]
      ring
    rw [he]
    convert h using 1
    dsimp [C]
    ring
  have hneg : HasSum (fun y => -d y) (-C) := hd.neg
  change |B x - b| ≤ C
  rw [abs_le]
  constructor
  · calc
      -C = ∑' y, -d y := hneg.tsum_eq.symm
      _ ≤ ∑' y, g y := by
        apply hneg.summable.tsum_le_tsum _ hg.summable
        intro y
        dsimp [d, g]
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (hpair x y)).1 (p.nonneg y)
      _ = _ := hg.tsum_eq
  · calc
      B x - b = ∑' y, g y := hg.tsum_eq.symm
      _ ≤ ∑' y, d y := hg.summable.tsum_le_tsum
        (fun y => mul_le_mul_of_nonneg_left (abs_le.mp (hpair x y)).2 (p.nonneg y)) hd.summable
      _ = _ := hd.tsum_eq

private theorem replacementPotential_telescope {Ω : Type*} (A : List Ω → ℝ) (n : ℕ)
    (u xs : List Ω) (h : u.length + xs.length ≤ n) :
    channelIncrementSum (fun s x => s ++ [x])
      (fun s x => if s.length < n then A (s ++ [x]) - A s else 0) xs u =
      A (u ++ xs) - A u := by
  induction xs generalizing u with
  | nil => simp [channelIncrementSum]
  | cons x xs ih =>
      have hlt : u.length < n := by simp only [List.length_cons] at h; omega
      have hnext : (u ++ [x]).length + xs.length ≤ n := by
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega
      rw [channelIncrementSum, ite_eq_left hlt, ih (u ++ [x]) hnext,
        List.append_assoc, List.singleton_append]
      ring

/-- A conditional mean tree with bounded replacement increments has variance
at most linear in depth. The exposed-next-letter mean identity is a HasSum
at each internal node, so no conditional series is used without convergence. -/
theorem replacementVariance_of_conditionalMeans {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (hLength : Summable (fun x => p.mass x * (ℓ x) ^ 2))
    (A : List Ω → ℝ) (n : ℕ) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (havg : ∀ u : List Ω, u.length < n →
      HasSum (fun x => p.mass x * A (u ++ [x])) (A u))
    (hreplace : ∀ u : List Ω, u.length < n → ∀ x y,
      |A (u ++ [x]) - A (u ++ [y])| ≤ L * (ℓ x + ℓ y) + 2 * K) :
    Summable (fun y : Fin n → Ω =>
      plantingTupleWeight p y * (A (List.ofFn y) - A []) ^ 2) ∧
    (∑' y : Fin n → Ω, plantingTupleWeight p y * (A (List.ofFn y) - A []) ^ 2) ≤
      (n : ℝ) * ((2 * L ^ 2) * (∑' x, p.mass x * (ℓ x) ^ 2) +
        2 * (L * p.meanLength + 2 * K) ^ 2) := by
  let X := fun (u : List Ω) x => if u.length < n then A (u ++ [x]) - A u else 0
  let C := L * p.meanLength + 2 * K
  let V := (2 * L ^ 2) * (∑' x, p.mass x * (ℓ x) ^ 2) + 2 * C ^ 2
  have hC : 0 ≤ C := by
    have hmu : 0 ≤ p.meanLength :=
      tsum_nonneg fun x => mul_nonneg (p.nonneg x) (hℓ x)
    exact add_nonneg (mul_nonneg hL hmu) (mul_nonneg (by norm_num) hK)
  have hmean (u : List Ω) : HasSum (fun x => p.mass x * X u x) 0 := by
    by_cases hu : u.length < n
    · simpa only [X, ite_eq_left hu, mul_sub, one_mul, sub_self] using
        (havg u hu).sub (p.total.mul_right (A u))
    · simpa only [X, ite_eq_right hu, mul_zero] using (hasSum_zero : HasSum (fun _ : Ω => (0 : ℝ)) 0)
  have hlin (u : List Ω) (x : Ω) : |X u x| ≤ L * ℓ x + C := by
    by_cases hu : u.length < n
    · simpa only [X, ite_eq_left hu, C] using
        replacementConditional_diff_le p (fun y => A (u ++ [y])) (A u) L K
          (havg u hu) (hreplace u hu) x
    · simpa only [X, ite_eq_right hu, abs_zero] using add_nonneg (mul_nonneg hL (hℓ x)) hC
  let M := fun x => (2 * L ^ 2) * (p.mass x * (ℓ x) ^ 2) + p.mass x * (2 * C ^ 2)
  have hM : Summable M := (hLength.mul_left _).add (p.total.summable.mul_right _)
  have hMsum : (∑' x, M x) = V := by
    unfold M V
    rw [(hLength.mul_left (2 * L ^ 2)).tsum_add (p.total.summable.mul_right (2 * C ^ 2)),
      tsum_mul_left, tsum_mul_right, p.total.tsum_eq, one_mul]
  have hpoint (u : List Ω) (x : Ω) : p.mass x * (X u x) ^ 2 ≤ M x := by
    have hsq : (X u x) ^ 2 ≤ (L * ℓ x + C) ^ 2 := by
      rw [← sq_abs (X u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlin u x) 2
    have hsq' : (L * ℓ x + C) ^ 2 ≤ 2 * ((L * ℓ x) ^ 2 + C ^ 2) := by
      nlinarith [sq_nonneg (L * ℓ x - C)]
    calc
      _ ≤ p.mass x * (2 * ((L * ℓ x) ^ 2 + C ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsq.trans hsq') (p.nonneg x)
      _ = M x := by dsimp [M]; ring
  have hstep2 (u : List Ω) : Summable (fun x => p.mass x * (X u x) ^ 2) :=
    hM.of_nonneg_of_le (fun x => mul_nonneg (p.nonneg x) (sq_nonneg _)) (hpoint u)
  have hstepBound (u : List Ω) : (∑' x, p.mass x * (X u x) ^ 2) ≤ V :=
    ((hstep2 u).tsum_le_tsum (hpoint u) hM).trans_eq hMsum
  have hm := channelIncrementSum_iid_moments p hℓ (fun u x => u ++ [x]) X V
    hmean hstep2 hstepBound n []
  have htel (y : Fin n → Ω) :
      channelIncrementSum (fun u x => u ++ [x]) X (List.ofFn y) [] =
        A (List.ofFn y) - A [] := by
    simpa only [List.nil_append] using replacementPotential_telescope A n [] (List.ofFn y)
      (by simp only [List.length_nil, List.length_ofFn, zero_add, le_refl])
  simpa only [htel, V, C] using hm.2

private theorem replacementLengthBound_prefix {Ω : Type*} {ℓ : Ω → ℝ}
    {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (u : List Ω) :
    PlantingLengthBound ℓ (fun vs => F (u ++ vs)) := by
  obtain ⟨C, D, h⟩ := hF
  refine ⟨C + D * (u.map ℓ).sum, D, fun vs => ?_⟩
  simpa only [List.map_append, List.sum_append, mul_add, add_assoc] using h (u ++ vs)

private theorem replacementWeightedExpect_sub {Ω : Type*} {ℓ : Ω → ℝ}
    (s : List (PlantingLaw Ω ℓ)) (F G : List Ω → ℝ)
    (hF : PlantingLengthBound ℓ F) (hG : PlantingLengthBound ℓ G) :
    plantingWeightedExpect s (fun xs => F xs - G xs) =
      plantingWeightedExpect s F - plantingWeightedExpect s G := by
  induction s generalizing F G with
  | nil => rfl
  | cons p s ih =>
      have h1 := (plantingWeightedExpect_integrand_summable p s hF).of_norm
      have h2 := (plantingWeightedExpect_integrand_summable p s hG).of_norm
      change (∑' x, p.mass x * plantingWeightedExpect s (fun vs => F (x :: vs) - G (x :: vs))) =
        (∑' x, p.mass x * plantingWeightedExpect s (fun vs => F (x :: vs))) -
          (∑' x, p.mass x * plantingWeightedExpect s (fun vs => G (x :: vs)))
      calc
        _ = ∑' x, (p.mass x * plantingWeightedExpect s (fun vs => F (x :: vs)) -
            p.mass x * plantingWeightedExpect s (fun vs => G (x :: vs))) := by
          apply tsum_congr
          intro x
          have hFx : PlantingLengthBound ℓ (fun vs => F (x :: vs)) :=
            replacementLengthBound_prefix hF [x]
          have hGx : PlantingLengthBound ℓ (fun vs => G (x :: vs)) :=
            replacementLengthBound_prefix hG [x]
          rw [ih _ _ hFx hGx, mul_sub]
        _ = _ := h1.tsum_sub h2

/-- The countable iid replacement bound in flat tuple form. Replacing one
entry costs at most `L` times the sum of its old and new lengths, plus the
fixed additive allowance `2*K`. All expectations use the exact tuple mass. -/
theorem replacementVariance_iid {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (hLength : Summable (fun x => p.mass x * (ℓ x) ^ 2))
    (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F)
    (n : ℕ) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hreplace : ∀ (u v : List Ω) x y,
      |F (u ++ x :: v) - F (u ++ y :: v)| ≤ L * (ℓ x + ℓ y) + 2 * K) :
    let μ := ∑' y : Fin n → Ω, plantingTupleWeight p y * F (List.ofFn y)
    Summable (fun y : Fin n → Ω =>
      plantingTupleWeight p y * (F (List.ofFn y) - μ) ^ 2) ∧
    (∑' y : Fin n → Ω, plantingTupleWeight p y * (F (List.ofFn y) - μ) ^ 2) ≤
      (n : ℝ) * ((2 * L ^ 2) * (∑' x, p.mass x * (ℓ x) ^ 2) +
        2 * (L * p.meanLength + 2 * K) ^ 2) := by
  let A : List Ω → ℝ := fun u =>
    plantingWeightedExpect (List.replicate (n - u.length) p) (fun vs => F (u ++ vs))
  have hnext (u : List Ω) (x : Ω) :
      A (u ++ [x]) = plantingWeightedExpect (List.replicate (n - (u.length + 1)) p)
        (fun vs => F (u ++ x :: vs)) := by
    simp only [A, List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
  have havg (u : List Ω) (hu : u.length < n) :
      HasSum (fun x => p.mass x * A (u ++ [x])) (A u) := by
    let t := List.replicate (n - (u.length + 1)) p
    have hs := (plantingWeightedExpect_integrand_summable p t (replacementLengthBound_prefix hF u)).of_norm
    have hsum : (∑' x, p.mass x * plantingWeightedExpect t (fun vs => F (u ++ x :: vs))) = A u := by
      have hlen : n - u.length = n - (u.length + 1) + 1 := by omega
      simp only [A, hlen, List.replicate_succ, plantingWeightedExpect, t]
    have ha := hs.hasSum
    change HasSum (fun x => p.mass x * plantingWeightedExpect t (fun vs => F (u ++ x :: vs)))
      (∑' x, p.mass x * plantingWeightedExpect t (fun vs => F (u ++ x :: vs))) at ha
    rw [hsum] at ha
    simpa only [hnext, t] using ha
  have hpair (u : List Ω) (_ : u.length < n) (x y : Ω) :
      |A (u ++ [x]) - A (u ++ [y])| ≤ L * (ℓ x + ℓ y) + 2 * K := by
    let t := List.replicate (n - (u.length + 1)) p
    have hx : PlantingLengthBound ℓ (fun vs => F (u ++ x :: vs)) := by
      simpa only [List.append_assoc, List.singleton_append] using replacementLengthBound_prefix hF (u ++ [x])
    have hy : PlantingLengthBound ℓ (fun vs => F (u ++ y :: vs)) := by
      simpa only [List.append_assoc, List.singleton_append] using replacementLengthBound_prefix hF (u ++ [y])
    have hd := plantingWeightedExpect_abs_le t (fun vs => F (u ++ x :: vs) - F (u ++ y :: vs))
      (C := L * (ℓ x + ℓ y) + 2 * K) (D := 0) (fun vs => by
        simpa only [zero_mul, add_zero] using hreplace u vs x y)
    rw [hnext, hnext, ← replacementWeightedExpect_sub _ _ _ hx hy]
    simpa only [zero_mul, add_zero, t] using hd
  have hleaf (y : Fin n → Ω) : A (List.ofFn y) = F (List.ofFn y) := by
    simp only [A, List.length_ofFn, Nat.sub_self, List.replicate_zero, plantingWeightedExpect,
      List.append_nil]
  have hroot : A [] = ∑' y : Fin n → Ω, plantingTupleWeight p y * F (List.ofFn y) := by
    have h := (plantingWeightedExpect_iid_hasSum p n F hF).2.tsum_eq.symm
    simpa only [A, List.length_nil, Nat.sub_zero, List.nil_append] using h
  simpa only [hleaf, hroot] using
    replacementVariance_of_conditionalMeans p hℓ hLength A n L K hL hK havg hpair


end Agafonov.Algthermo.Energy
