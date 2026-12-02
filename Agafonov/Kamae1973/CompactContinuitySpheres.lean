import Agafonov.Kamae1973.CompactBernoulliNormality
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Countably many positive-mass metric spheres

The finite-measure exceptional-radii argument used to select continuity balls
in Kamae (1973), compact-metric reduction, Section 3.1.
-/

namespace Agafonov.Kamae1973

open MeasureTheory

/-- Only countably many spheres around a fixed center have positive probability.
This is the exceptional-radii step in Kamae (1973), compact-metric reduction,
Section 3.1. -/
theorem countable_positive_sphere_radii
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (x : X) :
    Set.Countable {r : ℝ | 0 < P (Metric.sphere x r)} := by
  have hdist : Measurable (fun y : X => dist y x) :=
    (continuous_id.dist continuous_const).measurable
  change Set.Countable {r : ℝ | 0 < P {y : X | dist y x = r}}
  exact Measure.countable_meas_level_set_pos (μ := P) hdist

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.countable_positive_sphere_radii
