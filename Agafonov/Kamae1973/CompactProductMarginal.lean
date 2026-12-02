import Agafonov.Kamae1973.CompactBernoulliNormality

/-!
# Finite-prefix marginals of the Bernoulli product measure

For a compact metric alphabet, the distribution of the first r coordinates
under the countable Bernoulli product measure is the r-fold product measure.
This is the cylinder-function marginal identity used in Kamae (1973),
Section 1, pp. 121–124.
-/

namespace Agafonov.Kamae1973

open MeasureTheory

/-- The integers in Finset.range r are canonically indexed by Fin r.
This identifies the finite restriction of a sequence with its initial word. -/
private def prefixIndexEquiv (r : ℕ) :
    ↥(Finset.range r) ≃ Fin r where
  toFun i := ⟨i.val, Finset.mem_range.mp i.property⟩
  invFun j := ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  left_inv := by
    intro i
    apply Subtype.ext
    rfl
  right_inv := by
    intro j
    apply Fin.ext
    rfl

/-- The first r coordinates are a measurable function of the whole sequence. -/
private theorem measurable_prefix
    {X : Type*} [MeasurableSpace X] (r : ℕ) :
    Measurable (fun ω : ℕ → X => fun j : Fin r => ω j.val) := by
  exact measurable_pi_iff.mpr
    (fun j : Fin r => measurable_pi_apply j.val)

/-- The finite prefix of the countable Bernoulli product has precisely the
finite product law. This is the measure-level cylinder identity in
Kamae (1973), Section 1, pp. 121–124. -/
private theorem infinitePi_map_prefix
    {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (r : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => P)).map
        (fun ω : ℕ → X => fun j : Fin r => ω j.val) =
      Measure.pi (fun _ : Fin r => P) := by
  let e : ↥(Finset.range r) ≃ Fin r := prefixIndexEquiv r
  have hfactor :
      (fun ω : ℕ → X => fun j : Fin r => ω j.val) =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e) ∘
          (Finset.range r).restrict := by
    funext ω j
    rfl
  calc
    (Measure.infinitePi (fun _ : ℕ => P)).map
        (fun ω : ℕ → X => fun j : Fin r => ω j.val) =
      (Measure.infinitePi (fun _ : ℕ => P)).map
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e) ∘
          (Finset.range r).restrict) := by
        rw [hfactor]
    _ = ((Measure.infinitePi (fun _ : ℕ => P)).map
          (Finset.range r).restrict).map
          (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e) := by
        rw [Measure.map_map]
        all_goals fun_prop
    _ = (Measure.pi (fun _ : ↥(Finset.range r) => P)).map
          (MeasurableEquiv.piCongrLeft (fun _ : Fin r => X) e) := by
        rw [Measure.infinitePi_map_restrict]
    _ = Measure.pi (fun _ : Fin r => P) := by
        simpa using
          (Measure.pi_map_piCongrLeft e (fun _ : Fin r => P))

/-- Integration of a continuous finite-prefix observable under the infinite
Bernoulli product is integration under its finite-dimensional marginal.
This is the cylinder-function reduction in Kamae (1973), Section 1,
pp. 121–124. -/
theorem integral_infinitePi_prefix
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (r : ℕ) (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    (∫ ω : ℕ → X, F (fun j : Fin r => ω j.val) ∂
        (Measure.infinitePi (fun _ : ℕ => P))) =
      ∫ w : Fin r → X, F w ∂
        (Measure.pi (fun _ : Fin r => P)) := by
  calc
    (∫ ω : ℕ → X, F (fun j : Fin r => ω j.val) ∂
        (Measure.infinitePi (fun _ : ℕ => P))) =
      ∫ w : Fin r → X, F w ∂
        ((Measure.infinitePi (fun _ : ℕ => P)).map
          (fun ω : ℕ → X => fun j : Fin r => ω j.val)) := by
        exact (integral_map_of_stronglyMeasurable
          (measurable_prefix r) hF.stronglyMeasurable).symm
    _ = ∫ w : Fin r → X, F w ∂
          (Measure.pi (fun _ : Fin r => P)) := by
        rw [infinitePi_map_prefix P r]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.integral_infinitePi_prefix
