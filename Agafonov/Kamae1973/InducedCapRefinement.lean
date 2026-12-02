import Agafonov.Kamae1973.InducedCappedLaw

/-!
# Finite cap refinement for induced return laws

The induced cap law of a stationary binary block family is the image of
the normalized exact-return cylinder masses under coordinatewise truncation.
This establishes finite pushforward integration and compatibility of the
laws at two caps; see Kamae (1973), Lemma 4.2 and (4.24), and the finite
cylinder audit in the proof plan, section 2.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- Recap one capped gap symbol. -/
def returnRecapLetter {D : ℕ} (K : ℕ)
    (b : Fin (D + 1)) : Fin (K + 1) :=
  ⟨min b.val K, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Recap a complete finite block, coordinatewise. -/
def returnRecapBlock {D m : ℕ} (K : ℕ)
    (w : Fin m → Fin (D + 1)) : Fin m → Fin (K + 1) :=
  fun i => returnRecapLetter K (w i)

/-- Refinement commutes with truncation of positive return lengths:
applying cap D followed by cap K is the same as applying cap K directly.
Kamae (1973), Lemma 4.2 and (4.24). -/
theorem returnGapCapTuple_recap {m : ℕ} (K D : ℕ) (hKD : K ≤ D)
    (d : ReturnGapTuple m) :
    returnRecapBlock K (returnGapCapTuple D d) = returnGapCapTuple K d := by
  funext i
  apply Fin.ext
  change min (min (d i + 1) D) K = min (d i + 1) K
  rw [min_assoc, min_eq_right hKD]

/-- A function on the finite cap alphabet is uniformly bounded by the
sum of its absolute values over that alphabet.
Kamae (1973), the finite-fiber calculation in Lemma 4.2. -/
private theorem returnCapFunction_abs_le_sum
    (D m : ℕ) (f : (Fin m → Fin (D + 1)) → ℝ)
    (w : Fin m → Fin (D + 1)) :
    |f w| ≤ ∑ v : Fin m → Fin (D + 1), |f v| := by
  classical
  exact Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin m → Fin (D + 1))))
    (f := fun v => |f v|)
    (fun v _ => abs_nonneg (f v))
    (Finset.mem_univ w)

/-- Integration of an arbitrary finite-cap observable against the
exact-return probabilities is absolutely summable, since the observable
has finite range (Kamae 1973, Lemma 4.2, (4.24)). -/
theorem inducedCappedLaw_comp_summable
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (f : (Fin m → Fin (D + 1)) → ℝ) :
    Summable (fun d : ReturnGapTuple m =>
      f (returnGapCapTuple D d) * returnGapProbability μ d) := by
  classical
  let C : ℝ := ∑ w : Fin m → Fin (D + 1), |f w|
  have hsum :
      Summable (fun d : ReturnGapTuple m =>
        C * returnGapProbability μ d) :=
    (returnGapProbability_summable μ hρ m).mul_left C
  apply Summable.of_norm_bounded hsum
  intro d
  have hp : 0 ≤ returnGapProbability μ d :=
    returnGapProbability_nonneg μ hρ d
  have hf : |f (returnGapCapTuple D d)| ≤ C :=
    returnCapFunction_abs_le_sum D m f (returnGapCapTuple D d)
  calc
    ‖f (returnGapCapTuple D d) * returnGapProbability μ d‖ =
        |f (returnGapCapTuple D d)| * returnGapProbability μ d := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    _ ≤ C * returnGapProbability μ d :=
      mul_le_mul_of_nonneg_right hf hp

/-- Each exact-return probability fiber is summable: it is dominated
pointwise by the full exact-return probability law.
Kamae (1973), Lemma 4.2, finite cap fibers. -/
private theorem returnCapProbabilityFiber_summable
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (w : Fin m → Fin (D + 1)) :
    Summable (fun d : ReturnGapTuple m =>
      if returnGapCapTuple D d = w then returnGapProbability μ d else 0) := by
  classical
  apply Summable.of_norm_bounded (returnGapProbability_summable μ hρ m)
  intro d
  have hp := returnGapProbability_nonneg μ hρ d
  by_cases hd : returnGapCapTuple D d = w
  · rw [if_pos hd, Real.norm_eq_abs, abs_of_nonneg hp]
  · rw [if_neg hd, norm_zero]
    exact hp

/-- A fixed real scalar can be inserted into a summable cap fiber,
using the uniform norm bound supplied by its absolute value.
Kamae (1973), Lemma 4.2, finite-fiber summation. -/
private theorem returnCapWeightedFiber_summable
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (f : (Fin m → Fin (D + 1)) → ℝ)
    (w : Fin m → Fin (D + 1)) :
    Summable (fun d : ReturnGapTuple m =>
      if returnGapCapTuple D d = w then
        f w * returnGapProbability μ d else 0) := by
  classical
  have hsum :
      Summable (fun d : ReturnGapTuple m =>
        |f w| * returnGapProbability μ d) :=
    (returnGapProbability_summable μ hρ m).mul_left |f w|
  apply Summable.of_norm_bounded hsum
  intro d
  have hp := returnGapProbability_nonneg μ hρ d
  by_cases hd : returnGapCapTuple D d = w
  · rw [if_pos hd, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  · rw [if_neg hd, norm_zero]
    exact mul_nonneg (abs_nonneg (f w)) hp

/-- The probability mass of one finite-cap fiber is its entry in
the induced capped block law. This uses only the exported raw-law
and probability-tsum interfaces from the cap-law module.
Kamae (1973), Lemma 4.2. -/
private theorem returnCapProbabilityFiber_eq_law
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (w : Fin m → Fin (D + 1)) :
    (∑' d : ReturnGapTuple m,
      if returnGapCapTuple D d = w then returnGapProbability μ d else 0) =
        (inducedCappedLaw μ D hρ).law m w := by
  have h :
      (∑' d : ReturnGapTuple m,
        if returnGapCapTuple D d = w then returnGapProbability μ d else 0) =
          inducedCappedRaw μ D m w := by
    rw [inducedCappedRaw_eq_probability_tsum μ hρ D m w]
    refine tsum_congr (fun d => ?_)
    by_cases hd : returnGapCapTuple D d = w
    · simp [hd, returnGapCapFiber]
    · simp [hd, returnGapCapFiber]
  exact h.trans (inducedCappedLaw_law μ D hρ m w).symm

/-- Weighted integration over a cap fiber equals the finite observable
value times the corresponding cap-law mass.
Kamae (1973), Lemma 4.2, conditional cylinder summation. -/
private theorem returnCapWeightedFiber_tsum
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (f : (Fin m → Fin (D + 1)) → ℝ)
    (w : Fin m → Fin (D + 1)) :
    (∑' d : ReturnGapTuple m,
      if returnGapCapTuple D d = w then
        f w * returnGapProbability μ d else 0) =
      f w * (inducedCappedLaw μ D hρ).law m w := by
  classical
  calc
    (∑' d : ReturnGapTuple m,
      if returnGapCapTuple D d = w then
        f w * returnGapProbability μ d else 0) =
        ∑' d : ReturnGapTuple m,
          (f w * (if returnGapCapTuple D d = w then
            returnGapProbability μ d else 0)) := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple D d = w <;> simp [hd]
    _ = f w * (∑' d : ReturnGapTuple m,
          if returnGapCapTuple D d = w then
            returnGapProbability μ d else 0) := by
      rw [tsum_mul_left]
    _ = f w * (inducedCappedLaw μ D hρ).law m w := by
      rw [returnCapProbabilityFiber_eq_law μ hρ D m w]

/-- Every function on capped return words integrates identically against
the induced capped law and the pushforward of the countable exact-return
probability law (Kamae 1973, Lemma 4.2 and (4.24)). -/
theorem inducedCappedLaw_tsum_comp
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (D m : ℕ) (f : (Fin m → Fin (D + 1)) → ℝ) :
    (∑' d : ReturnGapTuple m,
        f (returnGapCapTuple D d) * returnGapProbability μ d) =
      ∑ w : Fin m → Fin (D + 1),
        f w * (inducedCappedLaw μ D hρ).law m w := by
  classical
  have hfiber (w : Fin m → Fin (D + 1)) :
      Summable (fun d : ReturnGapTuple m =>
        if returnGapCapTuple D d = w then
          f w * returnGapProbability μ d else 0) :=
    returnCapWeightedFiber_summable μ hρ D m f w
  calc
    (∑' d : ReturnGapTuple m,
      f (returnGapCapTuple D d) * returnGapProbability μ d) =
        ∑' d : ReturnGapTuple m,
          (∑ w : Fin m → Fin (D + 1),
            if returnGapCapTuple D d = w then
              f w * returnGapProbability μ d else 0) := by
      apply tsum_congr
      intro d
      simp
    _ = ∑ w : Fin m → Fin (D + 1),
          (∑' d : ReturnGapTuple m,
            if returnGapCapTuple D d = w then
              f w * returnGapProbability μ d else 0) :=
      Summable.tsum_finsetSum (fun w _ => hfiber w)
    _ = ∑ w : Fin m → Fin (D + 1),
          f w * (inducedCappedLaw μ D hρ).law m w := by
      apply Finset.sum_congr rfl
      intro w _
      exact returnCapWeightedFiber_tsum μ hρ D m f w

/-- Coarser caps are finite deterministic factors of finer caps. Every
length-m entry of the cap-K law is the sum of cap-D entries whose
coordinatewise recap is that entry (Kamae 1973, Lemma 4.2, (4.24)). -/
theorem inducedCappedLaw_cap_factor
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (K D : ℕ) (hKD : K ≤ D) (m : ℕ)
    (v : Fin m → Fin (K + 1)) :
    (inducedCappedLaw μ K hρ).law m v =
      ∑ w : Fin m → Fin (D + 1),
        if returnRecapBlock K w = v then
          (inducedCappedLaw μ D hρ).law m w else 0 := by
  classical
  let fK : (Fin m → Fin (K + 1)) → ℝ :=
    fun w => if w = v then 1 else 0
  let fD : (Fin m → Fin (D + 1)) → ℝ :=
    fun w => if returnRecapBlock K w = v then 1 else 0
  have hsmall :
      (∑' d : ReturnGapTuple m,
        fK (returnGapCapTuple K d) * returnGapProbability μ d) =
        (inducedCappedLaw μ K hρ).law m v := by
    calc
      _ = ∑ w : Fin m → Fin (K + 1),
          fK w * (inducedCappedLaw μ K hρ).law m w :=
        inducedCappedLaw_tsum_comp μ hρ K m fK
      _ = (inducedCappedLaw μ K hρ).law m v := by
        simp [fK]
  have hlarge :
      (∑' d : ReturnGapTuple m,
        fD (returnGapCapTuple D d) * returnGapProbability μ d) =
        ∑ w : Fin m → Fin (D + 1),
          if returnRecapBlock K w = v then
            (inducedCappedLaw μ D hρ).law m w else 0 := by
    calc
      _ = ∑ w : Fin m → Fin (D + 1),
          fD w * (inducedCappedLaw μ D hρ).law m w :=
        inducedCappedLaw_tsum_comp μ hρ D m fD
      _ = ∑ w : Fin m → Fin (D + 1),
          if returnRecapBlock K w = v then
            (inducedCappedLaw μ D hρ).law m w else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases h : returnRecapBlock K w = v <;> simp [fD, h]
  have hsame :
      (∑' d : ReturnGapTuple m,
        fK (returnGapCapTuple K d) * returnGapProbability μ d) =
      (∑' d : ReturnGapTuple m,
        fD (returnGapCapTuple D d) * returnGapProbability μ d) := by
    apply tsum_congr
    intro d
    have hrecap := returnGapCapTuple_recap K D hKD d
    have hfun :
        fK (returnGapCapTuple K d) =
          fD (returnGapCapTuple D d) := by
      simp only [fK, fD]
      rw [hrecap]
    rw [hfun]
  exact hsmall.symm.trans (hsame.trans hlarge)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnGapCapTuple_recap
#print axioms Agafonov.Kamae1973.inducedCappedLaw_comp_summable
#print axioms Agafonov.Kamae1973.inducedCappedLaw_tsum_comp
#print axioms Agafonov.Kamae1973.inducedCappedLaw_cap_factor
