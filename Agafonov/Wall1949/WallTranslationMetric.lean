import Agafonov.Wall1949.WallMetricPowers
import Agafonov.Wall1949.WallFourierConverse
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integer translation of Wall-uniform orbits

Wall's *Normal Numbers* (1949), Section 2, remark on adding an integer.
For an integer radix the fractional parts of `(x + k) r ^ n` and `x r ^ n`
agree term by term, so uniform distribution is unchanged. For a real base
`ρ`, uniform distribution transfers from `x ρ ^ n` to `(x + k) ρ ^ n` when
`k ρ ^ n` approaches the integers (Weyl criterion and a Cesàro mean), and
this gives the Class V translation for families of such bases. For every
countable family, almost every real has all its integer translates in
Class V. Universal pointwise Class V translation is not asserted here.
-/

open Filter Topology MeasureTheory
open scoped BigOperators

namespace Agafonov.Wall1949

/-- Equality of the fractional parts at every observation gives the
same closed empirical distribution functions and hence the same uniform
distribution predicate. Wall (1949), Section 2, translation remark. -/
private theorem wallUD_congr_fract (f g : ℕ → ℝ)
    (hfg : ∀ n : ℕ, Int.fract (f n) = Int.fract (g n)) :
    WallUD f ↔ WallUD g := by
  have hc (N : ℕ) (t : ℝ) : wallCDFCount f N t = wallCDFCount g N t := by
    unfold wallCDFCount
    congr 1
    apply Finset.filter_congr
    intro j _
    simp only [hfg (j + 1)]
  have hfun (t : ℝ) :
      (fun N : ℕ => (wallCDFCount f N t : ℝ) / (N : ℝ)) =
      (fun N : ℕ => (wallCDFCount g N t : ℝ) / (N : ℝ)) := by
    funext N
    rw [hc N t]
  constructor
  · intro hf t ht ht'
    rw [← hfun t]
    exact hf t ht ht'
  · intro hg t ht ht'
    rw [hfun t]
    exact hg t ht ht'

/-- Translating by an integer does not change the fractional digits of
any orbit in an integer base, including bases zero and one.
Wall (1949), Section 2, lines 45–46. -/
theorem wallUD_add_integer_for_integer_base
    (r : ℕ) (x : ℝ) (k : ℤ) :
    WallUD (fun n : ℕ => (x + (k : ℝ)) * (r : ℝ) ^ n) ↔
      WallUD (fun n : ℕ => x * (r : ℝ) ^ n) := by
  apply wallUD_congr_fract
  intro n
  have harg :
      (x + (k : ℝ)) * (r : ℝ) ^ n =
        x * (r : ℝ) ^ n +
          (((k * ((r ^ n : ℕ) : ℤ) : ℤ) : ℝ)) := by
    push_cast
    ring
  rw [harg, Int.fract_add_intCast]

/-- The integer displacement k times rho to the nth power approaches
integers as the exponent tends to infinity. Wall (1949), Section 2,
restricted pointwise translation criterion. -/
def WallShiftAsymptoticallyIntegral (ρ : ℝ) (k : ℤ) : Prop :=
  ∃ z : ℕ → ℤ,
    Filter.Tendsto
      (fun n : ℕ => (k : ℝ) * ρ ^ n - (z n : ℝ))
      Filter.atTop (nhds 0)

/-- The integral-frequency character used in Wall's Fourier test.
Wall (1949), Section 2, Weyl criterion. -/
private noncomputable def wallTranslationCharacter (h : ℤ) (y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (y : ℂ))

/-- Fourier characters turn addition into multiplication.
Wall (1949), Section 2. -/
private theorem wallTranslationCharacter_add
    (h : ℤ) (s t : ℝ) :
    wallTranslationCharacter h (s + t) =
      wallTranslationCharacter h s * wallTranslationCharacter h t := by
  have harg :
      2 * Real.pi * Complex.I * (h : ℂ) * ((s + t : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (h : ℂ) * (s : ℂ) +
          2 * Real.pi * Complex.I * (h : ℂ) * (t : ℂ) := by
    push_cast
    ring
  unfold wallTranslationCharacter
  rw [harg, Complex.exp_add]

/-- A Fourier character is one at every integer.
Wall (1949), Section 2, Weyl criterion. -/
private theorem wallTranslationCharacter_int
    (h z : ℤ) :
    wallTranslationCharacter h (z : ℝ) = 1 := by
  have harg :
      2 * Real.pi * Complex.I * (h : ℂ) * ((z : ℝ) : ℂ) =
        (((h * z : ℤ) : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold wallTranslationCharacter
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I (h * z)

/-- The integral-frequency Fourier character has unit modulus.
Wall (1949), Section 2. -/
private theorem wallTranslationCharacter_norm
    (h : ℤ) (y : ℝ) :
    ‖wallTranslationCharacter h y‖ = 1 := by
  have harg :
      2 * Real.pi * Complex.I * (h : ℂ) * (y : ℂ) =
        ((2 * Real.pi * (h : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold wallTranslationCharacter
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Fourier characters are continuous in the real argument.
Wall (1949), Section 2. -/
private theorem wallTranslationCharacter_continuous
    (h : ℤ) :
    Continuous (wallTranslationCharacter h) := by
  unfold wallTranslationCharacter
  fun_prop

/-- The character equals one at the origin. -/
private theorem wallTranslationCharacter_zero (h : ℤ) :
    wallTranslationCharacter h 0 = 1 := by
  simp [wallTranslationCharacter]

/-- A vanishing real phase perturbation produces a vanishing complex
character difference even when the unperturbed phase is unbounded.
Wall (1949), Section 2, metric translation argument. -/
private theorem wallTranslationCharacter_difference_tendsto
    (h : ℤ) (v d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        wallTranslationCharacter h (v n + d n) -
          wallTranslationCharacter h (v n))
      atTop (𝓝 0) := by
  have hchar :
      Tendsto (fun n : ℕ => wallTranslationCharacter h (d n))
        atTop (𝓝 (wallTranslationCharacter h 0)) :=
    ((wallTranslationCharacter_continuous h).tendsto 0).comp hd
  have hperturb :
      Tendsto
        (fun n : ℕ => wallTranslationCharacter h (d n) - (1 : ℂ))
        atTop (𝓝 0) := by
    have h1 := hchar.sub (tendsto_const_nhds (x := (1 : ℂ)))
    rwa [wallTranslationCharacter_zero, sub_self] at h1
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hperturb
  have heq (n : ℕ) :
      ‖wallTranslationCharacter h (v n + d n) -
          wallTranslationCharacter h (v n)‖ =
        ‖wallTranslationCharacter h (d n) - 1‖ := by
    calc
      ‖wallTranslationCharacter h (v n + d n) -
          wallTranslationCharacter h (v n)‖ =
          ‖wallTranslationCharacter h (v n) *
            (wallTranslationCharacter h (d n) - 1)‖ := by
            rw [wallTranslationCharacter_add]
            congr 1
            ring
      _ = ‖wallTranslationCharacter h (d n) - 1‖ := by
        rw [norm_mul, wallTranslationCharacter_norm, one_mul]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact hnorm.congr' (Eventually.of_forall (fun n => (heq n).symm))

/-- Cesaro means of a complex sequence converging to zero converge
to zero. This is the real-scalar Cesaro theorem rewritten using the
complex division of Wall's normalization. Wall (1949), Section 2. -/
private theorem wallTranslation_cesaro_zero
    (u : ℕ → ℂ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, u j) / (N : ℂ))
      atTop (𝓝 0) := by
  have hfun (N : ℕ) :
      (∑ j ∈ Finset.range N, u j) / (N : ℂ) =
        ((N : ℝ)⁻¹) • (∑ j ∈ Finset.range N, u j) := by
    calc
      (∑ j ∈ Finset.range N, u j) / (N : ℂ) =
          (N : ℂ)⁻¹ * (∑ j ∈ Finset.range N, u j) := by
            rw [div_eq_mul_inv]
            ac_rfl
      _ = ((N : ℝ)⁻¹) • (∑ j ∈ Finset.range N, u j) := by
        simp only [Complex.real_smul, Complex.ofReal_inv,
          Complex.ofReal_natCast]
  exact hu.cesaro_smul.congr'
    (Eventually.of_forall (fun N => (hfun N).symm))

/-- An asymptotically integral displacement leaves vanishing Fourier
averages unchanged. The proof uses the one-based observation
convention and Cesaro averaging. Wall (1949), Section 2. -/
private theorem wallTranslation_mode_stable
    (ρ x : ℝ) (k h : ℤ) (z : ℕ → ℤ)
    (hz : Tendsto
      (fun n : ℕ => (k : ℝ) * ρ ^ n - (z n : ℝ))
      atTop (𝓝 0))
    (hmode : Tendsto
      (fun N : ℕ =>
        wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ))
      atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        wallWeylSum (fun n : ℕ => (x + (k : ℝ)) * ρ ^ n) h N /
          (N : ℂ))
      atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n => x * ρ ^ (n + 1)
  let d : ℕ → ℝ := fun n =>
    (k : ℝ) * ρ ^ (n + 1) - (z (n + 1) : ℝ)
  let u : ℕ → ℂ := fun n =>
    wallTranslationCharacter h ((x + (k : ℝ)) * ρ ^ (n + 1)) -
      wallTranslationCharacter h (x * ρ ^ (n + 1))
  have hd : Tendsto d atTop (𝓝 0) :=
    hz.comp (tendsto_add_atTop_nat 1)
  have hterm (n : ℕ) :
      u n =
        wallTranslationCharacter h (v n + d n) -
          wallTranslationCharacter h (v n) := by
    have harg :
        (x + (k : ℝ)) * ρ ^ (n + 1) =
          (v n + d n) + (z (n + 1) : ℝ) := by
      dsimp [v, d]
      ring
    change
      wallTranslationCharacter h ((x + (k : ℝ)) * ρ ^ (n + 1)) -
          wallTranslationCharacter h (x * ρ ^ (n + 1)) =
        wallTranslationCharacter h (v n + d n) -
          wallTranslationCharacter h (v n)
    rw [harg, wallTranslationCharacter_add,
      wallTranslationCharacter_int, mul_one]
  have hu : Tendsto u atTop (𝓝 0) :=
    (wallTranslationCharacter_difference_tendsto h v d hd).congr'
      (Eventually.of_forall (fun n => (hterm n).symm))
  have hcesaro := wallTranslation_cesaro_zero u hu
  have hsum (N : ℕ) :
      wallWeylSum (fun n : ℕ => (x + (k : ℝ)) * ρ ^ n) h N =
        wallWeylSum (fun n : ℕ => x * ρ ^ n) h N +
          ∑ j ∈ Finset.range N, u j := by
    unfold wallWeylSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [u, wallTranslationCharacter]
    ring
  have hfun (N : ℕ) :
      wallWeylSum (fun n : ℕ => (x + (k : ℝ)) * ρ ^ n) h N /
          (N : ℂ) =
        wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ) +
          (∑ j ∈ Finset.range N, u j) / (N : ℂ) := by
    rw [hsum N, add_div]
  have hsumLimit :
      Tendsto
        (fun N : ℕ =>
          wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ) +
            (∑ j ∈ Finset.range N, u j) / (N : ℂ))
        atTop (𝓝 0) := by
    simpa only [add_zero] using hmode.add hcesaro
  exact hsumLimit.congr'
    (Eventually.of_forall (fun N => (hfun N).symm))

/-- Integer translation preserves uniform distribution of an
exponential-power orbit when the translated displacement approaches
an integer sequence. Wall (1949), Section 2, translation remark. -/
theorem wallUD_add_integer_of_asymptotically_integral
    (ρ x : ℝ) (k : ℤ) (h : WallShiftAsymptoticallyIntegral ρ k)
    (hx : WallUD (fun n : ℕ => x * ρ ^ n)) :
    WallUD (fun n : ℕ => (x + (k : ℝ)) * ρ ^ n) := by
  obtain ⟨z, hz⟩ := h
  apply (wallUD_iff_weyl _).2
  intro mode hmode
  exact wallTranslation_mode_stable ρ x k mode z hz
    ((wallUD_iff_weyl _).1 hx mode hmode)

/-- Pointwise integer translation of Class V under the explicit
asymptotically integral displacement hypothesis for every member
of the base family. Wall (1949), Section 2, restricted form. -/
theorem wall_classV_add_integer_of_asymptotically_integral
    (R : WallRealBaseFamily) (x : ℝ) (k : ℤ)
    (h : ∀ ρ ∈ R.carrier, WallShiftAsymptoticallyIntegral ρ k)
    (hx : WallClassV R x) :
    WallClassV R (x + (k : ℝ)) := by
  intro ρ hρ
  exact wallUD_add_integer_of_asymptotically_integral ρ x k
    (h ρ hρ) (hx ρ hρ)

/-- For any fixed countable admissible family, almost every real
coefficient has all its integer translates in Class V. This is an
almost-everywhere assertion, not universal pointwise invariance.
Wall (1949), Section 2, metric theorem and translation remark. -/
theorem wall_classV_integer_translate_ae (R : WallRealBaseFamily) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∀ k : ℤ, WallClassV R (x + (k : ℝ)) := by
  have hmetric : ∀ᵐ y ∂MeasureTheory.volume, WallClassV R y :=
    wallMetric_countable_ae_UD R.carrier R.countable R.gt_one
  have hshift (k : ℤ) :
      ∀ᵐ x ∂MeasureTheory.volume,
        WallClassV R (x + (k : ℝ)) := by
    have hpreserve : MeasurePreserving
        (fun x : ℝ => x + (k : ℝ))
        (MeasureTheory.volume : Measure ℝ) MeasureTheory.volume :=
      measurePreserving_add_right MeasureTheory.volume (k : ℝ)
    exact hpreserve.quasiMeasurePreserving.ae hmetric
  exact ae_all_iff.2 hshift

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallUD_add_integer_for_integer_base
#print axioms Agafonov.Wall1949.WallShiftAsymptoticallyIntegral
#print axioms Agafonov.Wall1949.wallUD_add_integer_of_asymptotically_integral
#print axioms Agafonov.Wall1949.wall_classV_add_integer_of_asymptotically_integral
#print axioms Agafonov.Wall1949.wall_classV_integer_translate_ae
