import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional prefix balancing

For a sequence of finite probability spaces and uniformly bounded vectors in a
real Euclidean space, one can choose one outcome at each stage so that every
prefix discrepancy is at most twice the radius times the square root of the
prefix length. This is the finite-dimensional balancing argument in
Kamae (1973), Theorem 1, proof of the finite-word approximation, §3.2.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The probability-weighted mean of a finite family of Euclidean vectors. -/
def weightedMean
    {d : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ ω : Ω, p ω • X ω

private theorem exists_balancing_step
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (q : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ ω : Ω q, 0 < p q ω ∧
      inner ℝ z (X q ω - weightedMean (p q) (X q)) ≤ 0 := by
  classical
  have hcenter :
      (∑ ω : Ω q, p q ω • (X q ω - weightedMean (p q) (X q))) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
    simp [weightedMean, hpone q]
  have hinnerSum :
      (∑ ω : Ω q, p q ω *
        inner ℝ z (X q ω - weightedMean (p q) (X q))) = 0 := by
    calc
      (∑ ω : Ω q, p q ω *
          inner ℝ z (X q ω - weightedMean (p q) (X q))) =
        ∑ ω : Ω q,
          inner ℝ z (p q ω • (X q ω - weightedMean (p q) (X q))) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [real_inner_smul_right]
      _ = inner ℝ z (∑ ω : Ω q,
            p q ω • (X q ω - weightedMean (p q) (X q))) := by
            exact (inner_sum Finset.univ
              (fun ω => p q ω • (X q ω - weightedMean (p q) (X q))) z).symm
      _ = 0 := by rw [hcenter]; simp
  have hpositive : ∃ ω : Ω q, 0 < p q ω := by
    by_contra hnoPositive
    have hzero : ∀ ω : Ω q, p q ω = 0 := by
      intro ω
      apply le_antisymm
      · exact le_of_not_gt (fun hpos => hnoPositive ⟨ω, hpos⟩)
      · exact hp q ω
    have hsum : (∑ ω : Ω q, p q ω) = 0 := by simp [hzero]
    rw [hpone q] at hsum
    exact one_ne_zero hsum
  by_contra hbad
  let support : Finset (Ω q) :=
    Finset.univ.filter (fun ω => 0 < p q ω)
  have hsupport : support.Nonempty := by
    rcases hpositive with ⟨ω, hω⟩
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩
  have hstrict (ω : Ω q) (hω : 0 < p q ω) :
      0 < inner ℝ z (X q ω - weightedMean (p q) (X q)) := by
    by_contra hnot
    exact hbad ⟨ω, hω, le_of_not_gt hnot⟩
  let f : Ω q → ℝ := fun ω =>
    p q ω * inner ℝ z (X q ω - weightedMean (p q) (X q))
  have hsumPos : 0 < ∑ ω ∈ support, f ω := by
    apply Finset.sum_pos
    · intro ω hω
      have hpω : 0 < p q ω := (Finset.mem_filter.mp hω).2
      exact mul_pos hpω (hstrict ω hpω)
    · exact hsupport
  have hzero :
      (∑ ω ∈ Finset.univ.filter (fun ω : Ω q => ¬ 0 < p q ω), f ω) = 0 := by
    apply Finset.sum_eq_zero
    intro ω hω
    have hpnot : ¬ 0 < p q ω := (Finset.mem_filter.mp hω).2
    have hpEq : p q ω = 0 :=
      le_antisymm (le_of_not_gt hpnot) (hp q ω)
    simp [f, hpEq]
  have hdecomp :
      (∑ ω ∈ support, f ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω : Ω q => ¬ 0 < p q ω), f ω) =
      ∑ ω : Ω q, f ω := by
    change
      (∑ ω ∈ Finset.univ.filter (fun ω : Ω q => 0 < p q ω), f ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω : Ω q => ¬ 0 < p q ω), f ω) =
      ∑ ω : Ω q, f ω
    exact Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Ω q))
      (fun ω => 0 < p q ω) f
  have hsumEq : (∑ ω ∈ support, f ω) = ∑ ω : Ω q, f ω := by
    calc
      (∑ ω ∈ support, f ω) =
          (∑ ω ∈ support, f ω) +
            (∑ ω ∈ Finset.univ.filter
              (fun ω : Ω q => ¬ 0 < p q ω), f ω) := by
                rw [hzero]
                simp
      _ = ∑ ω : Ω q, f ω := hdecomp
  have hsumZero : (∑ ω ∈ support, f ω) = 0 := by
    rw [hsumEq, hinnerSum]
  exact (ne_of_gt hsumPos) hsumZero

private noncomputable def balancePick
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (q : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Ω q :=
  Classical.choose (exists_balancing_step p hp hpone X q z)

private theorem balancePick_spec
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (q : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    0 < p q (balancePick p hp hpone X q z) ∧
      inner ℝ z (X q (balancePick p hp hpone X q z) -
        weightedMean (p q) (X q)) ≤ 0 :=
  Classical.choose_spec (exists_balancing_step p hp hpone X q z)

private theorem weightedMean_norm_le
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (R : ℝ)
    (hbound : ∀ q ω, ‖X q ω‖ ≤ R)
    (q : ℕ) :
    ‖weightedMean (p q) (X q)‖ ≤ R := by
  calc
    ‖weightedMean (p q) (X q)‖ ≤
        ∑ ω : Ω q, ‖p q ω • X q ω‖ := by
      change ‖∑ ω : Ω q, p q ω • X q ω‖ ≤
        ∑ ω : Ω q, ‖p q ω • X q ω‖
      exact norm_sum_le (Finset.univ : Finset (Ω q))
        (fun ω => p q ω • X q ω)
    _ = ∑ ω : Ω q, p q ω * ‖X q ω‖ := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp q ω)]
    _ ≤ ∑ ω : Ω q, p q ω * R :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hbound q ω) (hp q ω)
    _ = R := by
      rw [← Finset.sum_mul, hpone q]
      simp

private noncomputable def balanceState
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) :=
  Nat.rec 0 (fun q z =>
    z + (X q (balancePick p hp hpone X q z) - weightedMean (p q) (X q)))

private noncomputable def balanceChoice
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (q : ℕ) : Ω q :=
  balancePick p hp hpone X q (balanceState p hp hpone X q)

private theorem balanceState_eq_sum
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (Q : ℕ) :
    balanceState p hp hpone X Q =
      ∑ q ∈ Finset.range Q,
        (X q (balanceChoice p hp hpone X q) - weightedMean (p q) (X q)) := by
  induction Q with
  | zero =>
      simp [balanceState]
  | succ Q ih =>
      change balanceState p hp hpone X Q +
          (X Q (balancePick p hp hpone X Q
            (balanceState p hp hpone X Q)) - weightedMean (p Q) (X Q)) =
        ∑ q ∈ Finset.range (Q + 1),
          (X q (balanceChoice p hp hpone X q) - weightedMean (p q) (X q))
      rw [Finset.sum_range_succ, ih]
      simp only [balanceChoice, ih]

private theorem radius_nonneg
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (R : ℝ)
    (hbound : ∀ q ω, ‖X q ω‖ ≤ R) :
    0 ≤ R := by
  obtain ⟨ω, _hω, _⟩ :=
    exists_balancing_step p hp hpone X 0 (0 : EuclideanSpace ℝ (Fin d))
  exact (norm_nonneg (X 0 ω)).trans (hbound 0 ω)

private theorem balanceState_sq_bound
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (R : ℝ)
    (hbound : ∀ q ω, ‖X q ω‖ ≤ R)
    (hR : 0 ≤ R) :
    ∀ Q : ℕ, ‖balanceState p hp hpone X Q‖ ^ 2 ≤
      4 * R ^ 2 * (Q : ℝ) := by
  intro Q
  induction Q with
  | zero =>
      simp [balanceState]
  | succ Q ih =>
      let z : EuclideanSpace ℝ (Fin d) := balanceState p hp hpone X Q
      let ω : Ω Q := balanceChoice p hp hpone X Q
      let v : EuclideanSpace ℝ (Fin d) := X Q ω - weightedMean (p Q) (X Q)
      have hinner : inner ℝ z (v) ≤ 0 := by
        dsimp [z, v, ω, balanceChoice]
        exact (balancePick_spec p hp hpone X Q
          (balanceState p hp hpone X Q)).2
      have hmean := weightedMean_norm_le p hp hpone X R hbound Q
      have hvnorm : ‖v‖ ≤ 2 * R := by
        dsimp [v]
        calc
          ‖X Q ω - weightedMean (p Q) (X Q)‖ ≤
              ‖X Q ω‖ + ‖weightedMean (p Q) (X Q)‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hbound Q ω) hmean
          _ = 2 * R := by ring
      have htwoR : 0 ≤ 2 * R := mul_nonneg zero_le_two hR
      have hvSq : ‖v‖ ^ 2 ≤ (2 * R) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg v) htwoR).2 hvnorm
      have hcross : 2 * inner ℝ z (v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos zero_le_two hinner
      have ih' : ‖z‖ ^ 2 ≤ 4 * R ^ 2 * (Q : ℝ) := by
        change ‖balanceState p hp hpone X Q‖ ^ 2 ≤
          4 * R ^ 2 * (Q : ℝ)
        exact ih
      have hstep : ‖z + v‖ ^ 2 ≤ 4 * R ^ 2 * ((Q : ℝ) + 1) := by
        calc
          ‖z + v‖ ^ 2 =
              ‖z‖ ^ 2 + 2 * inner ℝ z (v) + ‖v‖ ^ 2 :=
            norm_add_sq_real z v
          _ ≤ ‖z‖ ^ 2 + (2 * R) ^ 2 := by
            calc
              ‖z‖ ^ 2 + 2 * inner ℝ z (v) + ‖v‖ ^ 2 =
                  ‖z‖ ^ 2 + (2 * inner ℝ z (v) + ‖v‖ ^ 2) := by ring
              _ ≤ ‖z‖ ^ 2 + (0 + (2 * R) ^ 2) :=
                add_le_add_right (add_le_add hcross hvSq) _
              _ = ‖z‖ ^ 2 + (2 * R) ^ 2 := by ring
          _ = ‖z‖ ^ 2 + 4 * R ^ 2 := by ring
          _ ≤ 4 * R ^ 2 * (Q : ℝ) + 4 * R ^ 2 :=
            add_le_add_left ih' _
          _ = 4 * R ^ 2 * ((Q : ℝ) + 1) := by ring
      simpa [balanceState, z, v, ω, balanceChoice, Nat.cast_succ] using hstep

/-- For stage-dependent finite probability spaces and vectors of norm at most
R, one can choose one outcome per stage so that every prefix discrepancy is
bounded by 2 R √Q. This is the deterministic vector-balancing step in
Kamae (1973), Theorem 1, §3.2. -/
theorem exists_prefix_balanced_choices
    {d : ℕ} {Ω : ℕ → Type*} [∀ q, Fintype (Ω q)]
    (p : ∀ q, Ω q → ℝ)
    (hp : ∀ q ω, 0 ≤ p q ω)
    (hpone : ∀ q, ∑ ω : Ω q, p q ω = 1)
    (X : ∀ q, Ω q → EuclideanSpace ℝ (Fin d))
    (R : ℝ)
    (hbound : ∀ q ω, ‖X q ω‖ ≤ R) :
    ∃ choice : (q : ℕ) → Ω q,
      ∀ Q : ℕ,
        ‖∑ q ∈ Finset.range Q,
          (X q (choice q) - weightedMean (p q) (X q))‖
          ≤ 2 * R * Real.sqrt Q := by
  classical
  let choice : (q : ℕ) → Ω q := balanceChoice p hp hpone X
  refine ⟨choice, ?_⟩
  intro Q
  have hR : 0 ≤ R := radius_nonneg p hp hpone X R hbound
  have hsq := balanceState_sq_bound p hp hpone X R hbound hR Q
  have hRhs : 0 ≤ 2 * R * Real.sqrt (Q : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two hR) (Real.sqrt_nonneg _)
  have hsqR :
      4 * R ^ 2 * (Q : ℝ) = (2 * R * Real.sqrt (Q : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
    ring
  have hnorm :
      ‖balanceState p hp hpone X Q‖ ≤ 2 * R * Real.sqrt (Q : ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) hRhs).1 (by rw [← hsqR]; exact hsq)
  calc
    ‖∑ q ∈ Finset.range Q,
        (X q (choice q) - weightedMean (p q) (X q))‖ =
      ‖balanceState p hp hpone X Q‖ := by
        rw [← balanceState_eq_sum p hp hpone X Q]
    _ ≤ 2 * R * Real.sqrt (Q : ℝ) := hnorm

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.exists_prefix_balanced_choices
