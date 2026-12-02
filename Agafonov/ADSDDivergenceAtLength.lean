import Agafonov.ADSDRelativeBlockKL
import Agafonov.ADSDRelativePinsker
import Agafonov.ADSDKLFaceContinuity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Fixed-length support-aware divergence criterion

For a fixed block length, convergence of the empirical block law is
equivalent to vanishing upper block divergence when the input stream
uses only letters in the support of the reference law. The reverse
implication needs no support assumption. This is the corrected
fixed-length form of Lemma II.1(1)--(2) of Huang, Lutz, Mayordomo,
and Stull, *Asymptotic Divergences and Strong Dichotomy* (2021).
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

private theorem ADSD_atLength_stepBlockCount_zero_of_supported {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (k : ℕ)
    (w : Fin k → Fin b) (hw : α.wordMass (List.ofFn w) = 0)
    (n : ℕ) :
    stepBlockCount S (List.ofFn w) k 0 n = 0 := by
  classical
  unfold stepBlockCount
  apply Finset.sum_eq_zero
  intro j _hj
  have hnot :
      prefixList (fun t => S (j * k + t)) k ≠ List.ofFn w := by
    intro hmatch
    have heq : (fun r : Fin k => S (j * k + r.val)) = w := by
      apply List.ofFn_injective
      simpa only [prefixList] using hmatch
    have hpositive : 0 < α.wordMass (List.ofFn w) := by
      rw [α.wordMass_ofFn]
      apply Finset.prod_pos
      intro r _hr
      rw [← congrFun heq r]
      exact hS (j * k + r.val)
    exact (ne_of_gt hpositive) hw
  simp [blockIndicator, hnot]

/-- Supported input streams have empirical block laws confined to the
support face of the reference block law. -/
private theorem ADSD_atLength_empirical_face {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (k : ℕ) :
    ∀ᶠ n in atTop,
      ∀ i : Fin (Fintype.card (Fin k → Fin b)),
        (α.blockLaw k).prob i = 0 →
          (empiricalBlockLaw S k n).prob i = 0 := by
  apply Filter.Eventually.of_forall
  intro n i hi
  have hword :
      α.wordMass (List.ofFn (blockWordEquiv b k i)) = 0 := hi
  have hcount := ADSD_atLength_stepBlockCount_zero_of_supported α S hS k
    (blockWordEquiv b k i) hword (n + 1)
  change
    (stepBlockCount S
      (List.ofFn (blockWordEquiv b k i)) k 0 (n + 1) : ℝ) /
        (n + 1) = 0
  rw [hcount]
  simp

private noncomputable def ADSD_atLength_empirical_distance {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b) (k n : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin k → Fin b)),
    |(empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i|

private theorem ADSD_atLength_empirical_distance_nonneg {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b) (k n : ℕ) :
    0 ≤ ADSD_atLength_empirical_distance S α k n := by
  unfold ADSD_atLength_empirical_distance
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

/-- A zero fixed-length upper divergence forces the empirical block law
to converge in total variation. This direction does not require support. -/
private theorem ADSD_atLength_empirical_distance_tendsto_zero {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b) (k : ℕ)
    (hdiv : upperBlockDivergence S α k = 0) :
    Tendsto (fun n : ℕ => ADSD_atLength_empirical_distance S α k n)
      atTop (𝓝 (0 : ℝ)) := by
  have hkl : Tendsto (blockKL S α k) atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply tendsto_of_le_liminf_of_limsup_le bot_le
    change upperBlockDivergence S α k ≤ 0
    exact hdiv.le
  have hfinite : ENNReal.ofReal (2 * Real.log 2) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hproduct : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (2 * Real.log 2) * blockKL S α k n)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have hmul := ENNReal.Tendsto.const_mul hkl (Or.inr hfinite)
    simpa only [mul_zero] using hmul
  have hsq : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal
          ((ADSD_atLength_empirical_distance S α k n) ^ 2))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hproduct
    · intro n
      exact bot_le
    · intro n
      change ENNReal.ofReal
          ((∑ i : Fin (Fintype.card (Fin k → Fin b)),
            |(empiricalBlockLaw S k n).prob i -
              (α.blockLaw k).prob i|) ^ 2) ≤
          ENNReal.ofReal (2 * Real.log 2) *
            (empiricalBlockLaw S k n).klBits (α.blockLaw k)
      exact ADSD_KL_pinsker_extended
        (empiricalBlockLaw S k n) (α.blockLaw k)
  have hreal : Tendsto
      (fun n : ℕ =>
        (ENNReal.ofReal
          ((ADSD_atLength_empirical_distance S α k n) ^ 2)).toReal)
      atTop (𝓝 (0 : ℝ)) :=
    (ENNReal.tendsto_toReal_zero_iff
      (f := fun n : ℕ =>
        ENNReal.ofReal
          ((ADSD_atLength_empirical_distance S α k n) ^ 2))
      (hf := fun _ => ENNReal.ofReal_ne_top)).2 hsq
  have hsqReal : Tendsto
      (fun n : ℕ => (ADSD_atLength_empirical_distance S α k n) ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have hpoint (n : ℕ) :
        (ENNReal.ofReal
          ((ADSD_atLength_empirical_distance S α k n) ^ 2)).toReal =
          (ADSD_atLength_empirical_distance S α k n) ^ 2 :=
      ENNReal.toReal_ofReal (sq_nonneg _)
    simpa only [hpoint] using hreal
  have hsqrt : Tendsto
      (fun n : ℕ =>
        Real.sqrt ((ADSD_atLength_empirical_distance S α k n) ^ 2))
      atTop (𝓝 (Real.sqrt (0 : ℝ))) :=
    (Real.continuous_sqrt.tendsto 0).comp hsqReal
  have hpoint (n : ℕ) :
      Real.sqrt ((ADSD_atLength_empirical_distance S α k n) ^ 2) =
        ADSD_atLength_empirical_distance S α k n :=
    Real.sqrt_sq (ADSD_atLength_empirical_distance_nonneg S α k n)
  simpa only [hpoint, Real.sqrt_zero] using hsqrt

private theorem ADSD_atLength_empirical_coordinate_tendsto {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b) (k : ℕ)
    (hdiv : upperBlockDivergence S α k = 0)
    (i : Fin (Fintype.card (Fin k → Fin b))) :
    Tendsto
      (fun n : ℕ =>
        (empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i)
      atTop (𝓝 (0 : ℝ)) := by
  have hdist := ADSD_atLength_empirical_distance_tendsto_zero S α k hdiv
  have habs : Tendsto
      (fun n : ℕ =>
        |(empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i|)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hdist
    · intro n
      exact abs_nonneg _
    · intro n
      change
        |(empiricalBlockLaw S k n).prob i -
          (α.blockLaw k).prob i| ≤
          ∑ j : Fin (Fintype.card (Fin k → Fin b)),
            |(empiricalBlockLaw S k n).prob j -
              (α.blockLaw k).prob j|
      exact Finset.single_le_sum
        (f := fun j : Fin (Fintype.card (Fin k → Fin b)) =>
          |(empiricalBlockLaw S k n).prob j - (α.blockLaw k).prob j|)
        (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using habs)

/-- Vanishing fixed-length upper divergence implies aligned normality,
even when the reference distribution has zero coordinates. This is the
reverse implication in the corrected fixed-length form of Lemma II.1. -/
theorem ADSD_normalAt_of_upperBlockDivergence_eq_zero {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) (k : ℕ)
    (hdiv : upperBlockDivergence S α k = 0) :
    ADSDNormalAt α S k := by
  intro i
  have hdiff := ADSD_atLength_empirical_coordinate_tendsto S α k hdiv i
  simpa only [sub_add_cancel, zero_add] using
    hdiff.add_const ((α.blockLaw k).prob i)

/-- Supported aligned normality implies vanishing fixed-length upper
divergence by continuity of KL on the support face. The support condition
is the correction required by erratum E01 to Lemma II.1. -/
theorem ADSD_upperBlockDivergence_eq_zero_of_normalAt_supported {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) (k : ℕ)
    (hS : ADSDSupported α S) (hnormal : ADSDNormalAt α S k) :
    upperBlockDivergence S α k = 0 := by
  have hface := ADSD_atLength_empirical_face α S hS k
  have hkl := ADSD_KL_moving_tendsto_zero_of_face
    (α.blockLaw k)
    (fun n : ℕ => empiricalBlockLaw S k n)
    (fun _ : ℕ => α.blockLaw k)
    hnormal (fun _ => tendsto_const_nhds) hface
  change limsup
    (fun n : ℕ =>
      (empiricalBlockLaw S k n).klBits (α.blockLaw k))
    atTop = 0
  exact hkl.limsup_eq

/-- For every fixed block length, aligned normality is equivalent to
vanishing upper block divergence when the input stream is supported by
the reference law. No full-support assumption on the reference law is
needed. This is the corrected Lemma II.1(1)--(2) of Huang, Lutz,
Mayordomo, and Stull, *Asymptotic Divergences and Strong Dichotomy*
(2021), with the support hypothesis from erratum E01. -/
theorem ADSD_normalAt_iff_upperBlockDivergence_eq_zero_of_supported
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b) (k : ℕ)
    (hS : ADSDSupported α S) :
    ADSDNormalAt α S k ↔ upperBlockDivergence S α k = 0 := by
  constructor
  · exact ADSD_upperBlockDivergence_eq_zero_of_normalAt_supported
      α S k hS
  · exact ADSD_normalAt_of_upperBlockDivergence_eq_zero α S k

end Agafonov

#print axioms Agafonov.ADSD_normalAt_of_upperBlockDivergence_eq_zero
#print axioms Agafonov.ADSD_upperBlockDivergence_eq_zero_of_normalAt_supported
#print axioms Agafonov.ADSD_normalAt_iff_upperBlockDivergence_eq_zero_of_supported

