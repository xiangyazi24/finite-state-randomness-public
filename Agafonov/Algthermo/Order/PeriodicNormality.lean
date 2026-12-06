module
public import Agafonov.Algthermo.Order.PeriodicGroups
public import Agafonov.Algthermo.Order.AffineGroupNormality
@[expose] public section

/-!
# Joint normality of the periodic group sampler

Item 7, Lemma X uses one realization satisfying all affine cylinder limits.
The countable intersection uses the strong law for the queried labels.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

/-- With null-kernel biases, almost every sampled tape is jointly normal
at the original order. -/
theorem ae_periodicTape_atOrder {b P : ℕ} [Nonempty (Fin b)]
    (hP : 0 < P) (o : ℕ) (S : Finset (Fin P)) (hS : S.Nonempty)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hb : ∀ a, |d a| ≤ 1)
    {h : Option ℕ} (v : ℕ → ℝ) (hv : NullKernel h v) (hV : ∀ t, |v t| ≤ 1) :
    let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hV m)).toMeasure
    ∀ᵐ z ∂Measure.infinitePi p, AtOrder h (periodicTape hP o z) := by
  classical
  dsimp only
  let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hV m)).toMeasure
  let : ∀ m : ℕ, IsProbabilityMeasure (p m) := fun m => PMF.toMeasure.isProbabilityMeasure _
  obtain ⟨F, hF, hFcard⟩ := periodicLabel_finite_fibers hP o
  exact ae_groupedTape_atOrder p (periodicLabel P o)
    (fun t a => a (periodicSlot hP o t)) F (P + o) hF hFcard h
    (fun _ _ f hf hs w => periodic_cylinder_mean hP o S hS d hd hb v hv hV f hf hs w)

end

end Agafonov.Algthermo.Order
