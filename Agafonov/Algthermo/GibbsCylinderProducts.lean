import Agafonov.Algthermo.GibbsLikelihood
import Mathlib.Tactic.Ring

/-!
# Products of Gibbs cylinders

The elementary Gibbs estimates in *Gibbs-generic likelihood ratios*, §2,
Lemma qb(a,b), with the same multiplicative constant as the cylinder bound.
-/

namespace Agafonov.Algthermo
open MeasureTheory

/-- Positivity and the quasi-Bernoulli bound for two arbitrary finite words,
with the exact third power of the Gibbs constant. -/
def GibbsCylinderProductStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (μ : Measure (ℕ → Fin b)), IsProbabilityMeasure μ →
    ∀ (φ : (ℕ → Fin b) → ℝ) (p K : ℝ), 1 ≤ K → GibbsCylinderBound μ φ p K →
      (∀ w, 0 < cylinderProbability μ w) ∧ ∀ u v,
        let mass := cylinderProbability μ
        mass u * mass v / K ^ 3 ≤ mass (u ++ v) ∧
          mass (u ++ v) ≤ K ^ 3 * (mass u * mass v)

open scoped BigOperators

noncomputable section

/-- The potential sum along a finite initial orbit segment. -/
private def gibbsSum {b : ℕ} (φ : (ℕ → Fin b) → ℝ)
    (x : ℕ → Fin b) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, φ (tapeShift i x)

/-- The normalized exponential weight in the Gibbs cylinder estimate. -/
private def gibbsWeight {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p : ℝ)
    (x : ℕ → Fin b) (n : ℕ) : ℝ :=
  Real.exp (gibbsSum φ x n - (n : ℝ) * p)

/-- The potential sum splits at every intermediate time, as in
§2, Lemma qb(a,b). -/
private theorem gibbsSum_add {b : ℕ} (φ : (ℕ → Fin b) → ℝ)
    (x : ℕ → Fin b) (m n : ℕ) :
    gibbsSum φ x (m + n) =
      gibbsSum φ x m + gibbsSum φ (tapeShift m x) n := by
  unfold gibbsSum
  rw [Finset.sum_range_add]
  have hshift : ∀ i, tapeShift (m + i) x = tapeShift i (tapeShift m x) := by
    intro i
    funext j
    simp only [tapeShift, Nat.add_assoc]
  simp_rw [hshift]

/-- The normalized Gibbs weights multiply across a concatenation;
see §2, Lemma qb(a,b). -/
private theorem gibbsWeight_add {b : ℕ} (φ : (ℕ → Fin b) → ℝ)
    (p : ℝ) (x : ℕ → Fin b) (m n : ℕ) :
    gibbsWeight φ p x (m + n) =
      gibbsWeight φ p x m * gibbsWeight φ p (tapeShift m x) n := by
  have harg :
      gibbsSum φ x (m + n) - (↑(m + n) : ℝ) * p =
        (gibbsSum φ x m - (m : ℝ) * p) +
          (gibbsSum φ (tapeShift m x) n - (n : ℝ) * p) := by
    rw [gibbsSum_add, Nat.cast_add, add_mul]
    ring
  change Real.exp (gibbsSum φ x (m + n) - (↑(m + n) : ℝ) * p) =
    Real.exp (gibbsSum φ x m - (m : ℝ) * p) *
      Real.exp (gibbsSum φ (tapeShift m x) n - (n : ℝ) * p)
  rw [harg, Real.exp_add]

/-- The empty cylinder has probability one for a probability measure. -/
private lemma cylinderProbability_nil {b : ℕ}
    (μ : Measure (ℕ → Fin b)) (hμ : IsProbabilityMeasure μ) :
    cylinderProbability μ [] = 1 := by
  letI : IsProbabilityMeasure μ := hμ
  simp [cylinderProbability]

/-- The Gibbs estimate also holds at length zero, where its weight and
the empty-cylinder probability are both one. -/
private lemma gibbsCylinderEstimate {b : ℕ}
    (μ : Measure (ℕ → Fin b)) (φ : (ℕ → Fin b) → ℝ) (p K : ℝ)
    (hμ : IsProbabilityMeasure μ) (hK : 1 ≤ K)
    (hG : GibbsCylinderBound μ φ p K) (x : ℕ → Fin b) (n : ℕ) :
    gibbsWeight φ p x n / K ≤ cylinderProbability μ (prefixList x n) ∧
      cylinderProbability μ (prefixList x n) ≤ K * gibbsWeight φ p x n := by
  by_cases hn : 0 < n
  · exact hG x n hn
  · have hnzero : n = 0 := by omega
    subst n
    have hnil : cylinderProbability μ [] = 1 := cylinderProbability_nil μ hμ
    have hweight : gibbsWeight φ p x 0 = 1 := by
      simp [gibbsWeight, gibbsSum]
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hdiv : 1 / K ≤ 1 := by
      apply (div_le_iff₀ hKpos).2
      simpa only [one_mul] using hK
    rw [prefix_zero, hnil, hweight, mul_one]
    exact ⟨hdiv, hK⟩

/-- Positivity and the quasi-Bernoulli bound for arbitrary finite words,
with the exact third power of the Gibbs constant. -/
theorem gibbsCylinderProduct : GibbsCylinderProductStatement := by
  intro b hb μ hμ φ p K hK hG
  have hbpos : 0 < b := by omega
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let fallback : Fin b := ⟨0, hbpos⟩
  have hpositive : ∀ w, 0 < cylinderProbability μ w := by
    intro w
    let x : ℕ → Fin b := fun i => w[i]?.getD fallback
    have hw : prefixList x w.length = w := by
      apply List.ext_getElem
      · simp [prefixList]
      · intro i hi hi'
        simp [prefixList, x]
    have hest := gibbsCylinderEstimate μ φ p K hμ hK hG x w.length
    have hweight : 0 < gibbsWeight φ p x w.length := Real.exp_pos _
    have hquot : 0 < gibbsWeight φ p x w.length / K :=
      div_pos hweight hKpos
    rw [hw] at hest
    exact lt_of_lt_of_le hquot hest.1
  refine ⟨hpositive, ?_⟩
  intro u v
  change cylinderProbability μ u * cylinderProbability μ v / K ^ 3 ≤
      cylinderProbability μ (u ++ v) ∧
    cylinderProbability μ (u ++ v) ≤
      K ^ 3 * (cylinderProbability μ u * cylinderProbability μ v)
  let w := u ++ v
  let x : ℕ → Fin b := fun i => w[i]?.getD fallback
  have hw : prefixList x w.length = w := by
    apply List.ext_getElem
    · simp [prefixList]
    · intro i hi hi'
      simp [prefixList, x]
  have splitWord : prefixList x u.length ++
      prefixList (tapeShift u.length x) v.length = u ++ v := by
    unfold tapeShift
    rw [← prefix_add]
    simpa only [w, List.length_append] using hw
  let m : ℕ := u.length
  let n : ℕ := v.length
  let A : ℝ := gibbsWeight φ p x m
  let B : ℝ := gibbsWeight φ p (tapeShift m x) n
  let C : ℝ := gibbsWeight φ p x (m + n)
  have hu : prefixList x u.length = u := by
    have H := congrArg (List.take u.length) splitWord
    have L : (prefixList x u.length).length = u.length := prefix_length x u.length
    have P : (prefixList x u.length).take u.length = prefixList x u.length :=
      List.take_of_length_le L.le
    rwa [List.take_append_of_le_length L.ge, P,
      List.take_append_of_le_length le_rfl, List.take_length] at H
  have hv : prefixList (tapeShift m x) v.length = v :=
    List.append_cancel_left (hu ▸ splitWord)
  have huv : prefixList x (u.length + v.length) = u ++ v := by
    simpa only [w, List.length_append] using hw
  have hsplit : C = A * B := by
    change gibbsWeight φ p x (u.length + v.length) =
      gibbsWeight φ p x u.length *
        gibbsWeight φ p (tapeShift u.length x) v.length
    exact gibbsWeight_add φ p x u.length v.length
  have hLeftEstimate := gibbsCylinderEstimate μ φ p K hμ hK hG x u.length
  have hRightEstimate := gibbsCylinderEstimate μ φ p K hμ hK hG (tapeShift m x) v.length
  have hProductEstimate := gibbsCylinderEstimate μ φ p K hμ hK hG x (m + n)
  have hU : A / K ≤ cylinderProbability μ u ∧
      cylinderProbability μ u ≤ K * A := by
    change A / K ≤ cylinderProbability μ (prefixList x u.length) ∧
      cylinderProbability μ (prefixList x u.length) ≤ K * A at hLeftEstimate
    rw [hu] at hLeftEstimate
    exact hLeftEstimate
  have hV : B / K ≤ cylinderProbability μ v ∧
      cylinderProbability μ v ≤ K * B := by
    change B / K ≤ cylinderProbability μ (prefixList (tapeShift m x) v.length) ∧
      cylinderProbability μ (prefixList (tapeShift m x) v.length) ≤ K * B at hRightEstimate
    rw [hv] at hRightEstimate
    exact hRightEstimate
  have hUV : C / K ≤ cylinderProbability μ (u ++ v) ∧
      cylinderProbability μ (u ++ v) ≤ K * C := by
    change C / K ≤ cylinderProbability μ (prefixList x (u.length + v.length)) ∧
      cylinderProbability μ (prefixList x (u.length + v.length)) ≤ K * C at hProductEstimate
    rw [huv] at hProductEstimate
    exact hProductEstimate
  have hApos : 0 < A := Real.exp_pos _
  have hBpos : 0 < B := Real.exp_pos _
  have hcat : A * B ≤ cylinderProbability μ (u ++ v) * K := by
    have h := (div_le_iff₀ hKpos).1 hUV.1
    simpa only [hsplit] using h
  have hmul :
      cylinderProbability μ u * cylinderProbability μ v ≤ (K * A) * (K * B) :=
    mul_le_mul hU.2 hV.2 (le_of_lt (hpositive v))
      (mul_nonneg (le_of_lt hKpos) (le_of_lt hApos))
  have hprod :
      cylinderProbability μ u * cylinderProbability μ v ≤
        cylinderProbability μ (u ++ v) * K ^ 3 := by
    calc
      cylinderProbability μ u * cylinderProbability μ v ≤ (K * A) * (K * B) :=
        hmul
      _ = K ^ 2 * (A * B) := by ring
      _ ≤ K ^ 2 * (cylinderProbability μ (u ++ v) * K) :=
        mul_le_mul_of_nonneg_left hcat (sq_nonneg K)
      _ = cylinderProbability μ (u ++ v) * K ^ 3 := by ring
  have hlower :
      cylinderProbability μ u * cylinderProbability μ v / K ^ 3 ≤
        cylinderProbability μ (u ++ v) :=
    (div_le_iff₀ (pow_pos hKpos 3)).2 hprod
  have hA : A ≤ K * cylinderProbability μ u := by
    have h := (div_le_iff₀ hKpos).1 hU.1
    simpa only [mul_comm] using h
  have hB : B ≤ K * cylinderProbability μ v := by
    have h := (div_le_iff₀ hKpos).1 hV.1
    simpa only [mul_comm] using h
  have hmul' :
      A * B ≤ (K * cylinderProbability μ u) * (K * cylinderProbability μ v) :=
    mul_le_mul hA hB (le_of_lt hBpos)
      (mul_nonneg (le_of_lt hKpos) (le_of_lt (hpositive u)))
  have hupper :
      cylinderProbability μ (u ++ v) ≤
        K ^ 3 * (cylinderProbability μ u * cylinderProbability μ v) := by
    calc
      cylinderProbability μ (u ++ v) ≤ K * C := hUV.2
      _ = K * (A * B) := by rw [hsplit]
      _ ≤ K * ((K * cylinderProbability μ u) * (K * cylinderProbability μ v)) :=
        mul_le_mul_of_nonneg_left hmul' (le_of_lt hKpos)
      _ = K ^ 3 * (cylinderProbability μ u * cylinderProbability μ v) := by ring
  exact ⟨hlower, hupper⟩

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.gibbsCylinderProduct
