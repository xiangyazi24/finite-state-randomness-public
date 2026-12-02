import Agafonov.NivenEquivalence
import Agafonov.MatrixNormality.UniformWordConcentration
import Agafonov.MatrixNormality.WordProbBasics


/-!
# Aligned blocks of a normal sequence

Bienvenu–Cifuentes–Gimbert (2026), Theorem 7, aligned-block step. For a fixed
normal sequence and block length L, the fraction of the first K aligned
length-L blocks that fail a word property P tends to the uniform probability
that a length-L word fails P; no independence of the blocks is used, only
the blocking characterization of normality.
-/

namespace Agafonov


open Filter Topology
open scoped BigOperators


/-- Count the first K aligned length-L blocks that fail the event P.
This is the deterministic aligned-block statistic in the proof of
Bienvenu–Cifuentes–Gimbert, Theorem 7. -/
noncomputable def tSevenAlignedBadCount {q : ℕ}
    (X : ℕ → Fin q) (L : ℕ)
    (P : List (Fin q) → Prop) (K : ℕ) : ℕ := by
  classical
  exact ((Finset.range K).filter (fun j =>
    ¬ P (prefixList (fun i => X (j * L + i)) L))).card


/-- For a normal stream, the frequency of aligned length-L blocks failing
an arbitrary list-word event tends to the uniform probability of its
complement. No independence of the aligned blocks is assumed.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7, aligned-block step. -/
theorem tSeven_aligned_bad_frequency {q : ℕ}
    (hq : 0 < q) (X : ℕ → Fin q) (hX : IsNormal X)
    (L : ℕ) (hL : 0 < L) (P : List (Fin q) → Prop) :
    Tendsto
      (fun K : ℕ => (tSevenAlignedBadCount X L P K : ℝ) / (K : ℝ))
      atTop
      (𝓝 (1 - wordProb L
        (fun z : Fin L → Fin q => P (List.ofFn z)))) := by
  classical
  let α : LetterDistribution q := LetterDistribution.uniform q hq
  let F : List (Fin q) → ℝ := fun w => if ¬ P w then 1 else 0
  have hnormal : IsWeightedNormal α X :=
    (isWeightedNormal_uniform_iff hq X).2 hX
  have hblocking : IsWeightedBlockingNormal α X :=
    (isWeightedNormal_iff_blocking α X).mp hnormal
  have haverage := hblocking.windowAverage_tendsto L hL F
  have hsum :
      (∑ z : Fin L → Fin q,
        if ¬ P (List.ofFn z) then (1 : ℝ) else 0) =
      ((Finset.univ.filter
        (fun z : Fin L → Fin q => ¬ P (List.ofFn z))).card : ℝ) := by
    rw [Finset.sum_boole]
  have hprob :
      (∑ z : Fin L → Fin q,
        α.wordMass (List.ofFn z) * F (List.ofFn z)) =
      1 - wordProb L
        (fun z : Fin L → Fin q => P (List.ofFn z)) := by
    calc
      (∑ z : Fin L → Fin q,
        α.wordMass (List.ofFn z) * F (List.ofFn z)) =
          wordProb L
            (fun z : Fin L → Fin q => ¬ P (List.ofFn z)) := by
        calc
          (∑ z : Fin L → Fin q,
            α.wordMass (List.ofFn z) * F (List.ofFn z)) =
              ((q : ℝ) ^ L)⁻¹ *
                ∑ z : Fin L → Fin q,
                  (if ¬ P (List.ofFn z) then (1 : ℝ) else 0) := by
            simp only [α, LetterDistribution.uniform_wordMass,
              List.length_ofFn, F]
            rw [← Finset.mul_sum]
          _ = wordProb L
                (fun z : Fin L → Fin q => ¬ P (List.ofFn z)) := by
            rw [hsum]
            simp [wordProb, div_eq_mul_inv, mul_comm]
            left
            convert rfl
      _ = 1 - wordProb L
            (fun z : Fin L → Fin q => P (List.ofFn z)) :=
        wordProb_not hq (fun z : Fin L → Fin q => P (List.ofFn z))
  rw [hprob] at haverage
  have hcountNat (K : ℕ) :
      tSevenAlignedBadCount X L P K =
        ∑ j ∈ Finset.range K,
          if ¬ P (prefixList (fun i => X (j * L + i)) L) then 1 else 0 := by
    unfold tSevenAlignedBadCount
    convert Finset.card_filter _ _
  have hcount (K : ℕ) :
      (tSevenAlignedBadCount X L P K : ℝ) =
        ∑ j ∈ Finset.range K,
          F (prefixList (fun i => X (j * L + i)) L) := by
    rw [hcountNat K, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : P (prefixList (fun i => X (j * L + i)) L) <;> simp [h, F]
  simpa only [hcount] using haverage


/-- Any strict upper budget for the limiting bad-block probability is
eventually an upper bound for every sufficiently long aligned prefix.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7, aligned-block step. -/
theorem tSeven_aligned_bad_eventually_le {q : ℕ}
    (hq : 0 < q) (X : ℕ → Fin q) (hX : IsNormal X)
    (L : ℕ) (hL : 0 < L) (P : List (Fin q) → Prop)
    (p : ℝ)
    (hp : 1 - wordProb L
      (fun z : Fin L → Fin q => P (List.ofFn z)) < p) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (tSevenAlignedBadCount X L P K : ℝ) ≤ p * (K : ℝ) := by
  have hlim := tSeven_aligned_bad_frequency hq X hX L hL P
  let b : ℝ := 1 - wordProb L
    (fun z : Fin L → Fin q => P (List.ofFn z))
  have hε : 0 < (p - b) / 2 := by
    dsimp [b]
    linarith
  obtain ⟨K₁, hK₁⟩ :=
    Metric.tendsto_atTop.mp hlim ((p - b) / 2) hε
  refine ⟨max K₁ 1, ?_⟩
  intro K hK
  have hK₁' : K₁ ≤ K :=
    le_trans (le_max_left K₁ 1) hK
  have hKpos : 0 < K :=
    lt_of_lt_of_le (by decide : 0 < (1 : ℕ))
      (le_trans (le_max_right K₁ 1) hK)
  have hdist :
      |(tSevenAlignedBadCount X L P K : ℝ) / (K : ℝ) - b| <
        (p - b) / 2 := by
    simpa only [Real.dist_eq] using hK₁ K hK₁'
  have hratio :
      (tSevenAlignedBadCount X L P K : ℝ) / (K : ℝ) < p := by
    have hupper := (abs_lt.mp hdist).2
    linarith
  have hKr : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast hKpos
  have hmul :
      (tSevenAlignedBadCount X L P K : ℝ) < p * (K : ℝ) :=
    (div_lt_iff₀ hKr).mp hratio
  exact le_of_lt hmul


#print axioms tSeven_aligned_bad_frequency
#print axioms tSeven_aligned_bad_eventually_le


end Agafonov
