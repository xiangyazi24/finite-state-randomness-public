import Agafonov.Wall1949.WallOVTopGapMetric
import Agafonov.Wall1949.WallOVMetricInteger
import Agafonov.Wall1949.WallOVMetricBase
import Agafonov.Wall1949.WallOVProductLimit
import Agafonov.Wall1949.WallOVFourierSample
import Agafonov.Wall1949.WallOVSampleTranslation

/-!
# Integer translation can destroy membership in Wall's Class V

Parts A through D of the Riesz product argument give a single base satisfying
the three metric properties. A common sample for the centered characters at
that base and every positive integer harmonic gives the coefficient.
-/

noncomputable section
namespace Agafonov.Wall1949

open MeasureTheory Set Filter
open scoped Topology

private abbrev SampleTest := Bool ⊕ (ℕ ⊕ (ℕ × ℕ))

private def frequency (β : ℝ) : SampleTest → ℕ → ℝ
  | .inl _, n => β^n
  | .inr (.inl k), n => ((k+2 : ℕ) : ℝ) * β^n
  | .inr (.inr (b,k)), n => ((k+1 : ℕ) : ℝ) * ((b+2 : ℕ) : ℝ)^n

private def center : SampleTest → ℂ
  | .inl _ => 1/4
  | .inr _ => 0

private def phase (β : ℝ) : SampleTest → ℕ → ℂ
  | .inl false, _ => 1
  | .inl true, n => char (β^n) (-1)
  | .inr (.inl k), n => char (((k+2 : ℕ) : ℝ)*β^n) (-1)
  | .inr (.inr _), _ => 1

private theorem all_test_envelopes {β : ℝ} {W : FourierWitness β} {J0 : ℕ}
    (hβ : β ∈ G) (hW : ProductExpansion β J0 W)
    (hr : RelativeSeparation β) (hi : IntegerDifferenceSeparation β) (i : SampleTest) :
    FourierEnvelope W (frequency β i) (center i) := by
  rcases i with v | k | ⟨b,k⟩
  · exact resonance_envelope hβ hW
  · have hfreq : frequency β (.inr (.inl k)) =
        fun n => ((k+2 : ℕ) : ℝ) * β^n := by funext n; rfl
    rw [hfreq]
    change FourierEnvelope W _ 0
    simpa only [Int.cast_natCast] using
      higher_envelope hβ ⟨J0,hW⟩ hr ((k+2 : ℕ) : ℤ) (by change 2 ≤ k+2; omega)
  · have hfreq : frequency β (.inr (.inr (b,k))) =
        fun n => ((k+1 : ℕ) : ℝ) * ((b+2 : ℕ) : ℝ)^n := by funext n; rfl
    rw [hfreq]
    change FourierEnvelope W _ 0
    simpa only [Int.cast_natCast] using
      integer_envelope hβ ⟨J0,hW⟩ hi (b+2) (by omega) ((k+1 : ℕ) : ℤ) (by positivity)

/-- Wall's Class V admits a pointwise counterexample to translation by one. -/
theorem classV_integer_translation_counterexample :
    ∃ R : WallRealBaseFamily, ∃ x : ℝ,
      x ∈ Ioo (0 : ℝ) 1 ∧ WallClassV R x ∧ ¬ WallClassV R (x+1) := by
  letI : IsProbabilityMeasure (volume.restrict G) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    norm_num [G]⟩
  have hall : ∀ᵐ β ∂(volume.restrict G), β ∈ G ∧ WallUD (fun n : ℕ => β^n) ∧
      RelativeSeparation β ∧ IntegerDifferenceSeparation β := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, metric_base_powers,
      metric_relative_separation_of_ae_finitePositiveTopGap ae_finitePositiveTopGap,
      metric_integer_separation] with β hb hu hr hi
    exact ⟨hb, hu, hr, hi⟩
  obtain ⟨β, hb, hu, hr, hi⟩ := hall.exists
  obtain ⟨J0, W, hW⟩ := exists_finite_product_limit β hb
  obtain ⟨code, hcode⟩ := exists_surjective_nat SampleTest
  have hc (i : ℕ) : ‖center (code i)‖ ≤ 1 := by
    cases code i <;> norm_num [center, norm_div]
  have ha (i n : ℕ) : ‖phase β (code i) n‖ ≤ 1 := by
    rcases code i with (_ | _) | k | ⟨b,k⟩ <;> simp [phase, norm_char]
  obtain ⟨y, hy, havg⟩ := exists_fourier_sample W (fun i => frequency β (code i))
    (fun i => center (code i)) (fun i => phase β (code i)) hc ha
    (fun i => all_test_envelopes hb hW hr hi (code i))
  have htest (t : SampleTest) : CharacterMean (fun n =>
      phase β t n * (char (frequency β t n) y - center t)) 0 := by
    obtain ⟨i,rfl⟩ := hcode t
    exact havg i
  apply translated_sample_counterexample β y hb hy hu
  · simpa [phase, frequency, center] using htest (.inl false)
  · exact htest (.inl true)
  · intro k hk
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    simpa only [phase, frequency, center, sub_zero] using htest (.inr (.inl j))
  · intro b hb' k hk
    obtain ⟨c,rfl⟩ : ∃ c, b = c+2 := ⟨b-2, by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    simpa only [phase, frequency, center, sub_zero, one_mul] using htest (.inr (.inr (c,j)))

/-- Universal closure of Wall's Class V under integer translation fails. -/
theorem not_classV_integer_translation_closed :
    ¬ (∀ (R : WallRealBaseFamily) (x : ℝ), WallClassV R x →
      ∀ k : ℤ, WallClassV R (x + (k : ℝ))) := by
  obtain ⟨R,x,_,hx,hfail⟩ := classV_integer_translation_counterexample
  intro h
  apply hfail
  simpa using h R x hx 1

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.classV_integer_translation_counterexample
#print axioms Agafonov.Wall1949.not_classV_integer_translation_closed

#check Agafonov.Wall1949.classV_integer_translation_counterexample
#check Agafonov.Wall1949.not_classV_integer_translation_closed
