import Agafonov.Wall1949.WallOVNonresonance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Summable Fourier covariance bounds

The resonant and nonresonant estimates in Wall (1949), Part Two,
items B and C, give summable envelopes for centered Fourier probes.
-/

noncomputable section

namespace Agafonov.Wall1949

open MeasureTheory Filter
open scoped ComplexConjugate

/-- A summable envelope for centered two-point Fourier probes. -/
def FourierEnvelope {β : ℝ} (W : FourierWitness β) (f : ℕ → ℝ) (c : ℂ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ m n : ℕ, 1 ≤ m → m < n →
      ‖W.F (f n - f m) - conj c * W.F (f n) - c * W.F (-(f m)) + c * conj c‖ ≤
        e m + e (n - m)

/-- Fourier limits retain the conjugation symmetry of real measures. -/
theorem fourierWitness_neg {β : ℝ} (W : FourierWitness β) (t : ℝ) :
    W.F (-t) = conj (W.F t) := by
  have hchar (y : ℝ) : char (-t) y = conj (char t y) := by
    unfold char
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, Complex.ofReal_neg]
    ring
  have hp (j : ℕ) : probChar (W.μ j) (-t) = conj (probChar (W.μ j) t) := by
    simp only [probChar, hchar, integral_conj]
  exact tendsto_nhds_unique (W.tends (-t))
    ((Complex.continuous_conj.tendsto _).comp (W.tends t) |>.congr' (Eventually.of_forall fun j => (hp j).symm))

private def initialRows (D : ℕ) (j : ℕ) : ℝ := if j < D then 1 else 0

private theorem initialRows_nonneg (D j : ℕ) : 0 ≤ initialRows D j := by
  unfold initialRows
  split_ifs <;> norm_num

private theorem initialRows_summable (D : ℕ) : Summable (initialRows D) := by
  apply summable_of_ne_finset_zero (s := Finset.range D)
  intro j hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [initialRows, not_lt.mpr hj]

private theorem zero_envelope_of_gap_estimate {β : ℝ} (W : FourierWitness β)
    (f : ℕ → ℝ) (D : ℕ) (C θ : ℝ) (hC : 0 ≤ C) (hθ : 0 < θ) (hθone : θ < 1)
    (hbound : ∀ m n : ℕ, 1 ≤ m → m < n → D ≤ n - m →
      ‖W.F (f n - f m)‖ ≤ C * θ ^ n) :
    FourierEnvelope W f 0 := by
  let e := fun j => C * θ ^ j + initialRows D j
  refine ⟨e, fun j => add_nonneg (by positivity) (initialRows_nonneg D j), ?_, ?_⟩
  · exact ((summable_geometric_of_lt_one hθ.le hθone).mul_left C).add
      (initialRows_summable D)
  · intro m n hm hmn
    simp only [map_zero, zero_mul, sub_zero, add_zero]
    by_cases hD : D ≤ n - m
    · have hle : θ ^ n ≤ θ ^ m := pow_le_pow_of_le_one hθ.le hθone.le hmn.le
      have he : C * θ ^ n ≤ e m := by
        dsimp [e]
        nlinarith [initialRows_nonneg D m]
      exact (hbound m n hm hmn hD).trans (he.trans (le_add_of_nonneg_right (by
        dsimp [e]; exact add_nonneg (by positivity) (initialRows_nonneg D (n-m)))))
    · have hrow : initialRows D (n - m) = 1 := by simp [initialRows, lt_of_not_ge hD]
      have hn := norm_fourier_le_one W (f n - f m)
      dsimp [e]
      rw [hrow]
      nlinarith [initialRows_nonneg D m, mul_nonneg hC (pow_nonneg hθ.le m),
        mul_nonneg hC (pow_nonneg hθ.le (n-m))]

/-- The higher harmonics have a summable centered envelope. -/
theorem higher_envelope {β : ℝ} {W : FourierWitness β}
    (hβ : β ∈ G) (hprod : GoodProduct W) (hrel : RelativeSeparation β)
    (h : ℤ) (hh : 2 ≤ h.natAbs) :
    FourierEnvelope W (fun n => (h : ℝ) * β ^ n) 0 := by
  obtain ⟨D, C, η, hC, hη, hηone, _hsingle, hpair⟩ :=
    higher_estimates W hβ hprod hrel h hh
  apply zero_envelope_of_gap_estimate W _ D C η hC hη hηone
  intro m n _hm hmn hD
  simpa only [← mul_sub] using hpair m n hmn hD

/-- Integer-base probes have a summable centered envelope. -/
theorem integer_envelope {β : ℝ} {W : FourierWitness β}
    (hβ : β ∈ G) (hprod : GoodProduct W) (hsep : IntegerDifferenceSeparation β)
    (b : ℕ) (hb : 2 ≤ b) (h : ℤ) (hh : h ≠ 0) :
    FourierEnvelope W (fun n => (h : ℝ) * (b : ℝ) ^ n) 0 := by
  obtain ⟨C, θ, hC, hθ, hθone, hpair⟩ := integer_estimates W hβ hprod hsep b hb h hh
  apply zero_envelope_of_gap_estimate W _ 0 C θ hC hθ hθone
  intro m n hm hmn _hD
  simpa only [← mul_sub] using hpair m n hm hmn

/-- The resonant first harmonic has a summable centered envelope. -/
theorem resonance_envelope {β : ℝ} {W : FourierWitness β} {J0 : ℕ}
    (hβ : β ∈ G) (hW : ProductExpansion β J0 W) :
    FourierEnvelope W (fun n => β ^ n) (1 / 4) := by
  obtain ⟨C, η, hC, hη, hηone, hsingle, hpair⟩ := resonant_estimates hβ hW
  let e := fun j => 2 * C * η ^ j + 2 * initialRows J0 j
  have hepos (j : ℕ) : 0 ≤ e j := by
    dsimp [e]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (initialRows_nonneg J0 j))
  refine ⟨e, hepos, ?_, ?_⟩
  · exact ((summable_geometric_of_lt_one hη.le hηone).mul_left (2*C)).add
      ((initialRows_summable J0).mul_left 2)
  · intro m n _hm hmn
    have hnorm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    have hconj : conj (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [hconj]
    by_cases hJ : J0 ≤ m
    · have hnJ : J0 ≤ n := hJ.trans hmn.le
      have hnegative : ‖W.F (-(β ^ m)) - (1 / 4 : ℂ)‖ ≤ C * η ^ m := by
        rw [fourierWitness_neg]
        have he : conj (W.F (β ^ m)) - (1 / 4 : ℂ) =
            conj (W.F (β ^ m) - (1 / 4 : ℂ)) := by rw [map_sub, hconj]
        rw [he, Complex.norm_conj]
        exact hsingle m hJ
      have hηnm : η ^ n ≤ η ^ m := pow_le_pow_of_le_one hη.le hηone.le hmn.le
      have heq :
          W.F (β ^ n - β ^ m) - (1 / 4 : ℂ) * W.F (β ^ n) -
            (1 / 4 : ℂ) * W.F (-(β ^ m)) + (1 / 4 : ℂ) * (1 / 4 : ℂ) =
          (W.F (β ^ n - β ^ m) - (1 / 16 : ℂ)) -
            (1 / 4 : ℂ) * (W.F (β ^ n) - (1 / 4 : ℂ)) -
            (1 / 4 : ℂ) * (W.F (-(β ^ m)) - (1 / 4 : ℂ)) := by ring
      rw [heq]
      have htriangle := norm_sub_le
        ((W.F (β ^ n - β ^ m) - (1 / 16 : ℂ)) -
          (1 / 4 : ℂ) * (W.F (β ^ n) - (1 / 4 : ℂ)))
        ((1 / 4 : ℂ) * (W.F (-(β ^ m)) - (1 / 4 : ℂ)))
      have hinner := norm_sub_le (W.F (β ^ n - β ^ m) - (1 / 16 : ℂ))
        ((1 / 4 : ℂ) * (W.F (β ^ n) - (1 / 4 : ℂ)))
      rw [norm_mul, hnorm] at htriangle hinner
      have hearly := initialRows_nonneg J0 m
      have hgeom := mul_le_mul_of_nonneg_left hηnm hC
      have hem : 2 * C * η ^ m ≤ e m := by
        dsimp [e]
        linarith
      have hb := hpair m n hJ hmn
      have hs := hsingle n hnJ
      have htotal :
          ‖(W.F (β ^ n - β ^ m) - (1 / 16 : ℂ)) -
            (1 / 4 : ℂ) * (W.F (β ^ n) - (1 / 4 : ℂ)) -
            (1 / 4 : ℂ) * (W.F (-(β ^ m)) - (1 / 4 : ℂ))‖ ≤ e m := by
        nlinarith [mul_nonneg hC (pow_nonneg hη.le m)]
      exact htotal.trans (le_add_of_nonneg_right (hepos (n-m)))
    · have hrow : initialRows J0 m = 1 := by simp [initialRows, lt_of_not_ge hJ]
      have hearly : 2 ≤ e m := by
        dsimp [e]
        rw [hrow]
        nlinarith [mul_nonneg hC (pow_nonneg hη.le m)]
      have hfirst := norm_fourier_le_one W (β ^ n - β ^ m)
      have hn := norm_fourier_le_one W (β ^ n)
      have hm := norm_fourier_le_one W (-(β ^ m))
      have htriangle := norm_add_le
        (W.F (β ^ n - β ^ m) - (1 / 4 : ℂ) * W.F (β ^ n) -
          (1 / 4 : ℂ) * W.F (-(β ^ m))) ((1 / 4 : ℂ) * (1 / 4 : ℂ))
      have hmiddle := norm_sub_le
        (W.F (β ^ n - β ^ m) - (1 / 4 : ℂ) * W.F (β ^ n))
        ((1 / 4 : ℂ) * W.F (-(β ^ m)))
      have hinner := norm_sub_le (W.F (β ^ n - β ^ m)) ((1 / 4 : ℂ) * W.F (β ^ n))
      simp only [norm_mul, hnorm] at htriangle hmiddle hinner
      linarith [hepos (n-m)]

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.higher_envelope
#print axioms Agafonov.Wall1949.integer_envelope
#print axioms Agafonov.Wall1949.fourierWitness_neg
#print axioms Agafonov.Wall1949.resonance_envelope
