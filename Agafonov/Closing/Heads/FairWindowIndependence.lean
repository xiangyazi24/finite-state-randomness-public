import Agafonov.Closing.Heads.FairRootCylinders
import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent word tests on disjoint flag windows

For the lag occupancy estimate of *Selection-based multi-head
Kamae–Weiss* (§3.7.2), each residue class gives deterministic,
disjoint windows of flags. An injective joint address map lets
their separate finite-word tests be evaluated under product law.
-/

namespace Agafonov.Closing.Heads

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- Injectively addressed finite rows of the root tape have a product
of the corresponding finite uniform-word laws. -/
theorem fairRoot_map_windows {I : Type*} {n : ℕ} (L : Fin n → ℕ)
    (addr : (i : Fin n) → Fin (L i) → I)
    (hinj : Function.Injective (fun p : (i : Fin n) × Fin (L i) => addr p.1 p.2)) :
    (fairRootLaw I).map (fun z i j => z (addr i j)) =
      Measure.infinitePi (fun i => fairRootLaw (Fin (L i))) := by
  let f (z : I → Fin 2) (p : (i : Fin n) × Fin (L i)) := z (addr p.1 p.2)
  let e := MeasurableEquiv.piCurry (fun i (_ : Fin (L i)) => Fin 2)
  have hcomp : (fun z : I → Fin 2 => fun i j => z (addr i j)) = e ∘ f := by
    funext z i j
    rfl
  rw [hcomp,← Measure.map_map e.measurable (measurable_pi_lambda _ (fun p =>
    measurable_pi_apply (addr p.1 p.2)))]
  unfold fairRootLaw f
  rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
  unfold e
  exact Measure.infinitePi_map_piCurry (fun (i : Fin n) (_ : Fin (L i)) => fairRootBit)

/-- Disjoint deterministic windows give product probabilities for
any prescribed vector of Boolean test results. -/
theorem fairRoot_window_test_product {I : Type*} {n : ℕ} (L : Fin n → ℕ)
    (addr : (i : Fin n) → Fin (L i) → I)
    (hinj : Function.Injective (fun p : (i : Fin n) × Fin (L i) => addr p.1 p.2))
    (test : (i : Fin n) → (Fin (L i) → Fin 2) → Bool) (w : Fin n → Bool) :
    fairRootLaw I {z | (fun i => test i (fun j => z (addr i j))) = w} =
      ∏ i, fairRootLaw (Fin (L i)) {u | test i u = w i} := by
  let X (z : I → Fin 2) (i : Fin n) (j : Fin (L i)) := z (addr i j)
  let T (u : (i : Fin n) → Fin (L i) → Fin 2) (i : Fin n) := test i (u i)
  have hmX : Measurable X := measurable_pi_lambda _ (fun i =>
    measurable_pi_lambda _ (fun j => measurable_pi_apply (addr i j)))
  have hm (i : Fin n) : Measurable (test i) := measurable_of_countable _
  letI (i : Fin n) : IsProbabilityMeasure ((fairRootLaw (Fin (L i))).map (test i)) :=
    Measure.isProbabilityMeasure_map (hm i).aemeasurable
  have hmT : Measurable T := measurable_pi_lambda _ (fun i => (hm i).comp (measurable_pi_apply i))
  have h : (fairRootLaw I).map (T ∘ X) =
      Measure.infinitePi (fun i => (fairRootLaw (Fin (L i))).map (test i)) := by
    rw [← Measure.map_map hmT hmX, show (fairRootLaw I).map X = _ from
      fairRoot_map_windows L addr hinj]
    exact Measure.infinitePi_map_pi _ hm
  calc
    _ = ((fairRootLaw I).map (T ∘ X)) {w} :=
      (Measure.map_apply (hmT.comp hmX) (measurableSet_singleton w)).symm
    _ = _ := by
      rw [h,Measure.infinitePi_singleton_of_fintype]
      apply Finset.prod_congr rfl
      intro i _
      exact Measure.map_apply (hm i) (measurableSet_singleton (w i))

end
end Agafonov.Closing.Heads
