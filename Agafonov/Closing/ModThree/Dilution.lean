module
public import Agafonov.Closing.ModThree.LowerBound
public import Agafonov.Closing.ModThree.Projection
public import Agafonov.Closing.ModThree.UniformConstant
@[expose] public section

/-!
# A counterexample to rational dilution closure in AC⁰

Dai, Lathrop, Lutz and Mayordomo (2004), Lemma 6.6. The all-one sequence
is logspace-uniform AC⁰. Its one-third dilution would compute MOD3 by
a restriction of every even-length circuit.
-/

namespace Agafonov.FSD

open Agafonov.Closing.ModThree

/-- The one-third dilution of the all-one sequence is a counterexample
to the printed version of Lemma 6.6. -/
theorem dilutionACZeroCounterexample_holds : dilutionACZeroCounterexampleStatement :=
  ⟨allOne_uniform, fun h => modThreeLowerBound_holds (modThree_of_diluted_nonuniform h)⟩

/-- Refutation of the literal rational dilution closure claim. -/
theorem not_dilutionACZero_holds : ¬ dilutionACZeroStatement := by
  intro h
  obtain ⟨hinput, hbad⟩ := dilutionACZeroCounterexample_holds
  obtain ⟨F, hb, hr, _⟩ := h (1 / 3) (fun _ => true) (by norm_num) (by norm_num) hinput
  exact hbad ⟨F, hb, hr⟩

end Agafonov.FSD
