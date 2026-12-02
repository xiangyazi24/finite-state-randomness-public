import Agafonov.Wall1949.WallFourierCriterion
import Agafonov.Wall1949.WallTrigApprox
import Agafonov.Wall1949.WallPeriodicRamps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weyl's criterion, converse half and equivalence

Wall's *Normal Numbers* (1949), Section 2, quotes Weyl's criterion. This
module proves the converse: if every nonzero integer exponential sum
`wallWeylSum f h N` is `o(N)`, then Cesàro means of every continuous
one-periodic function converge to its integral (via uniform approximation by
trigonometric polynomials), and the interval frequencies converge (via the
periodic ramp sandwich), so `WallUD f`. Together with the forward half this
gives `wallUD_iff_weyl`.
-/

open Filter Topology MeasureTheory
open scoped BigOperators Interval

namespace Agafonov.Wall1949

/-- The constant Fourier character has Cesàro average one.
Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_zero_average (f : ℕ → ℝ) :
    Tendsto (fun N : ℕ => wallWeylSum f 0 N / (N : ℂ))
      atTop (𝓝 1) := by
  have hsum (N : ℕ) : wallWeylSum f 0 N = (N : ℂ) := by
    simp [wallWeylSum]
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [hsum]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))

/-- Weyl's hypothesis determines the limit of every integer Fourier
character, including the constant character.
Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_character_average
    (f : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        atTop (𝓝 0))
    (h : ℤ) :
    Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
      atTop (𝓝 (if h = 0 then (1 : ℂ) else 0)) := by
  by_cases hh : h = 0
  · subst h
    simpa using wallWeyl_zero_average f
  · simpa [hh] using hweyl h hh

/-- The integral over a fundamental period of an integral Fourier
character equals one in frequency zero and zero otherwise.
Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_character_integral (h : ℤ) :
    (∫ u in (0 : ℝ)..1,
      Complex.exp
        (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))) =
      if h = 0 then (1 : ℂ) else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [intervalIntegral.integral_const]
  · rw [if_neg hh]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)
    have hpi : (Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) hpi)
          Complex.I_ne_zero) hhC
    have hexp : Complex.exp c = 1 := by
      have heq : c = (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]
        ring
      rw [heq]
      simpa only [] using Complex.exp_int_mul_two_pi_mul_I h
    change (∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ))) = 0
    rw [integral_exp_mul_complex hc]
    simp [hexp]

/-- A finite trigonometric polynomial in integer frequencies.
Wall (1949), Section 2, quoted Weyl criterion. -/
private noncomputable def wallWeyl_polynomial
    (s : Finset ℤ) (a : ℤ → ℂ) (u : ℝ) : ℂ :=
  ∑ h ∈ s,
    a h * Complex.exp
      (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))

/-- The trigonometric polynomial used in the density argument
is continuous. Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_polynomial_continuous
    (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (wallWeyl_polynomial s a) := by
  unfold wallWeyl_polynomial
  fun_prop

/-- Exchange of the two finite sums in a trigonometric-polynomial
Cesàro average. Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_polynomial_average_eq
    (f : ℕ → ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      wallWeyl_polynomial s a (f (j + 1))) / (N : ℂ) =
      ∑ h ∈ s, a h * (wallWeylSum f h N / (N : ℂ)) := by
  classical
  calc
    (∑ j ∈ Finset.range N,
        wallWeyl_polynomial s a (f (j + 1))) / (N : ℂ) =
      (∑ h ∈ s, a h * wallWeylSum f h N) / (N : ℂ) := by
        congr 1
        calc
          (∑ j ∈ Finset.range N,
            wallWeyl_polynomial s a (f (j + 1))) =
              ∑ h ∈ s, ∑ j ∈ Finset.range N,
                a h * Complex.exp
                  (2 * Real.pi * Complex.I * (h : ℂ) *
                    (f (j + 1) : ℂ)) := by
                      simp only [wallWeyl_polynomial]
                      rw [Finset.sum_comm]
          _ = ∑ h ∈ s, a h * wallWeylSum f h N := by
            apply Finset.sum_congr rfl
            intro h _
            rw [← Finset.mul_sum]
            rfl
    _ = ∑ h ∈ s, a h * (wallWeylSum f h N / (N : ℂ)) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      rw [div_eq_mul_inv]
      ring

/-- The integral of a finite trigonometric polynomial is
its constant-frequency coefficient.
Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_polynomial_integral
    (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ u in (0 : ℝ)..1, wallWeyl_polynomial s a u) =
      ∑ h ∈ s, a h * (if h = 0 then (1 : ℂ) else 0) := by
  classical
  have hint (h : ℤ) :
      IntervalIntegrable
        (fun u : ℝ => a h *
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ)))
        volume 0 1 := by
    have hc : Continuous
        (fun u : ℝ => a h *
          Complex.exp
            (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))) := by
      fun_prop
    exact hc.intervalIntegrable 0 1
  unfold wallWeyl_polynomial
  rw [intervalIntegral.integral_finsetSum (fun h _ => hint h)]
  simp_rw [intervalIntegral.integral_const_mul,
    wallWeyl_character_integral]

/-- Weyl's Fourier hypothesis gives the correct Cesàro limit
for every finite trigonometric polynomial.
Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_polynomial_average_tendsto
    (f : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        atTop (𝓝 0))
    (s : Finset ℤ) (a : ℤ → ℂ) :
    Tendsto
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N,
          wallWeyl_polynomial s a (f (j + 1))) / (N : ℂ))
      atTop
      (𝓝 (∫ u in (0 : ℝ)..1, wallWeyl_polynomial s a u)) := by
  have hsum :
      Tendsto
        (fun N : ℕ =>
          ∑ h ∈ s, a h * (wallWeylSum f h N / (N : ℂ)))
        atTop
        (𝓝 (∑ h ∈ s,
          a h * (if h = 0 then (1 : ℂ) else 0))) :=
    tendsto_finsetSum s (fun h _ =>
      (wallWeyl_character_average f hweyl h).const_mul (a h))
  rw [wallWeyl_polynomial_integral]
  exact hsum.congr' (.of_forall
    (fun N => (wallWeyl_polynomial_average_eq f s a N).symm))

/-- A uniform approximation changes the empirical average by
at most its supremum error. Wall (1949), Section 2, Weyl criterion. -/
private theorem wallWeyl_average_error
    (f : ℕ → ℝ) (g p : ℝ → ℂ) (η : ℝ)
    (hbound : ∀ u : ℝ, ‖g u - p u‖ ≤ η)
    (N : ℕ) (hN : 0 < N) :
    ‖(∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ) -
      (∑ j ∈ Finset.range N, p (f (j + 1))) / (N : ℂ)‖ ≤ η := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterms :
      ‖∑ j ∈ Finset.range N,
          (g (f (j + 1)) - p (f (j + 1)))‖ ≤
        (N : ℝ) * η := by
    calc
      _ ≤ ∑ j ∈ Finset.range N,
            ‖g (f (j + 1)) - p (f (j + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, η := by
        apply Finset.sum_le_sum
        intro j _
        exact hbound (f (j + 1))
      _ = (N : ℝ) * η := by simp
  calc
    ‖(∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ) -
        (∑ j ∈ Finset.range N, p (f (j + 1))) / (N : ℂ)‖ =
      ‖∑ j ∈ Finset.range N,
        (g (f (j + 1)) - p (f (j + 1)))‖ / (N : ℝ) := by
          rw [← sub_div, ← Finset.sum_sub_distrib,
            norm_div, Complex.norm_natCast]
    _ ≤ ((N : ℝ) * η) / (N : ℝ) :=
      div_le_div_of_nonneg_right hterms hNpos.le
    _ = η := by field_simp [ne_of_gt hNpos]

/-- A uniform approximation changes the one-period integral
by at most its supremum error.
Wall (1949), Section 2, Weyl criterion. -/
private theorem wallWeyl_integral_error
    (g p : ℝ → ℂ) (hg : Continuous g) (hp : Continuous p)
    (η : ℝ) (hbound : ∀ u : ℝ, ‖g u - p u‖ ≤ η) :
    ‖(∫ u in (0 : ℝ)..1, g u) -
      (∫ u in (0 : ℝ)..1, p u)‖ ≤ η := by
  have hi : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable 0 1
  have hj : IntervalIntegrable p volume 0 1 :=
    hp.intervalIntegrable 0 1
  calc
    ‖(∫ u in (0 : ℝ)..1, g u) -
        (∫ u in (0 : ℝ)..1, p u)‖ =
      ‖∫ u in (0 : ℝ)..1, (g u - p u)‖ := by
        rw [intervalIntegral.integral_sub hi hj]
    _ ≤ η * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun u _ => hbound u)
    _ = η := by simp

/-- Weyl's character hypothesis implies convergence of Cesàro
averages of every continuous one-periodic complex test function.
Wall (1949), Section 2, quoted Weyl criterion. -/
theorem wallWeyl_continuous_average (f : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        Filter.atTop (nhds 0))
    (g : ℝ → ℂ) (hg : Continuous g) (hper : Function.Periodic g 1) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, g u)) := by
  let I : ℂ := ∫ u in (0 : ℝ)..1, g u
  let B : ℕ → ℂ := fun N =>
    (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ)
  change Tendsto B atTop (𝓝 I)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨s, a, happ⟩ :=
    wall_periodic_trig_approx g hg hper η hη
  let p : ℝ → ℂ := wallWeyl_polynomial s a
  let J : ℂ := ∫ u in (0 : ℝ)..1, p u
  let A : ℕ → ℂ := fun N =>
    (∑ j ∈ Finset.range N, p (f (j + 1))) / (N : ℂ)
  have hp : Continuous p := wallWeyl_polynomial_continuous s a
  have hbound (u : ℝ) : ‖g u - p u‖ ≤ η := happ u
  have hpoly : Tendsto A atTop (𝓝 J) := by
    simpa only [A, J, p] using
      (wallWeyl_polynomial_average_tendsto f hweyl s a)
  have hint : ‖J - I‖ ≤ η := by
    rw [norm_sub_rev]
    exact wallWeyl_integral_error g p hg hp η hbound
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpoly η hη
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hnlarge : N₀ ≤ N := (Nat.le_max_left _ _).trans hN
  have hnpos : 0 < N :=
    lt_of_lt_of_le (by decide : 0 < 1)
      ((Nat.le_max_right _ _).trans hN)
  have havg : ‖B N - A N‖ ≤ η :=
    wallWeyl_average_error f g p η hbound N hnpos
  have hnear : ‖A N - J‖ < η := by
    simpa only [dist_eq_norm] using hN₀ N hnlarge
  have htriangle :
      ‖B N - I‖ ≤ ‖B N - A N‖ +
        (‖A N - J‖ + ‖J - I‖) := by
    calc
      ‖B N - I‖ =
          ‖(B N - A N) + ((A N - J) + (J - I))‖ := by
            congr 1
            abel
      _ ≤ ‖B N - A N‖ +
          ‖(A N - J) + (J - I)‖ := norm_add_le _ _
      _ ≤ ‖B N - A N‖ +
          (‖A N - J‖ + ‖J - I‖) :=
            add_le_add_right (norm_add_le _ _) _
  change dist (B N) I < ε
  rw [dist_eq_norm]
  dsimp [η] at havg hnear hint
  linarith [htriangle, havg, hnear, hint]

/-- The real-valued form of the continuous averaging theorem follows
by taking real parts of its complex statement.
Wall (1949), Section 2, converse Weyl criterion. -/
private theorem wallWeyl_real_continuous_average (f : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        atTop (𝓝 0))
    (g : ℝ → ℝ) (hg : Continuous g) (hper : Function.Periodic g 1) :
    Tendsto
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℝ))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, g u)) := by
  have hp : Function.Periodic (fun u : ℝ => (g u : ℂ)) 1 := by
    intro u
    exact congrArg (fun x : ℝ => (x : ℂ)) (hper u)
  have hc : Tendsto
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, (g (f (j + 1)) : ℂ)) / (N : ℂ))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, (g u : ℂ))) :=
    wallWeyl_continuous_average f hweyl
      (fun u : ℝ => (g u : ℂ))
      (Complex.continuous_ofReal.comp hg) hp
  have hreal :
      Tendsto
        (fun N : ℕ =>
          ((∑ j ∈ Finset.range N, (g (f (j + 1)) : ℂ)) /
            (N : ℂ)).re)
        atTop (𝓝 (∫ u in (0 : ℝ)..1, (g u : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hc
  have heq (N : ℕ) :
      ((∑ j ∈ Finset.range N, (g (f (j + 1)) : ℂ)) /
        (N : ℂ)).re =
      (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℝ) := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hfun :
      (fun N : ℕ =>
        ((∑ j ∈ Finset.range N, (g (f (j + 1)) : ℂ)) /
          (N : ℂ)).re) =
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℝ)) := by
    funext N
    exact heq N
  rw [hfun, intervalIntegral.integral_ofReal,
    Complex.ofReal_re] at hreal
  exact hreal

/-- The half-open interval count is precisely the sum of its real
indicator over Wall's one-based observations.
Wall (1949), Section 2, converse Weyl criterion. -/
private theorem wallWeyl_interval_count_indicator
    (f : ℕ → ℝ) (N : ℕ) (u v : ℝ) :
    (wallIntervalCount f N u v : ℝ) =
      ∑ j ∈ Finset.range N,
        if u ≤ Int.fract (f (j + 1)) ∧
            Int.fract (f (j + 1)) < v then (1 : ℝ) else 0 := by
  classical
  unfold wallIntervalCount
  rw [Finset.natCast_card_filter]

/-- A pair of periodic ramps, together with their limiting averages,
squeezes a half-open interval frequency to its interval length.
Wall (1949), Section 2, converse Weyl criterion. -/
private theorem wallWeyl_interval_frequency (f : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        atTop (𝓝 0))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        (wallIntervalCount f N u v : ℝ) / (N : ℝ))
      atTop (𝓝 (v - u)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨gl, gu, hgl, hgu, hpl, hpu, hlow, hupp, hintl, hintu⟩ :=
    wall_interval_ramp_sandwich u v η hu huv hv hη
  have htendl :=
    wallWeyl_real_continuous_average f hweyl gl hgl hpl
  have htendu :=
    wallWeyl_real_continuous_average f hweyl gu hgu hpu
  obtain ⟨Nl, hNl⟩ := Metric.tendsto_atTop.mp htendl η hη
  obtain ⟨Nu, hNu⟩ := Metric.tendsto_atTop.mp htendu η hη
  refine ⟨max Nl Nu, ?_⟩
  intro N hN
  have hNlN : Nl ≤ N := (Nat.le_max_left _ _).trans hN
  have hNuN : Nu ≤ N := (Nat.le_max_right _ _).trans hN
  have hdistl :
      |(∑ j ∈ Finset.range N, gl (f (j + 1))) / (N : ℝ) -
        (∫ y in (0 : ℝ)..1, gl y)| < η := by
    simpa only [Real.dist_eq] using hNl N hNlN
  have hdistu :
      |(∑ j ∈ Finset.range N, gu (f (j + 1))) / (N : ℝ) -
        (∫ y in (0 : ℝ)..1, gu y)| < η := by
    simpa only [Real.dist_eq] using hNu N hNuN
  have hsuml :
      (∑ j ∈ Finset.range N, gl (f (j + 1))) ≤
        (wallIntervalCount f N u v : ℝ) := by
    rw [wallWeyl_interval_count_indicator]
    apply Finset.sum_le_sum
    intro j _
    exact hlow (f (j + 1))
  have hsumu :
      (wallIntervalCount f N u v : ℝ) ≤
        ∑ j ∈ Finset.range N, gu (f (j + 1)) := by
    rw [wallWeyl_interval_count_indicator]
    apply Finset.sum_le_sum
    intro j _
    exact hupp (f (j + 1))
  have hboundl :
      (∑ j ∈ Finset.range N, gl (f (j + 1))) / (N : ℝ) ≤
        (wallIntervalCount f N u v : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right hsuml (Nat.cast_nonneg N)
  have hboundu :
      (wallIntervalCount f N u v : ℝ) / (N : ℝ) ≤
        (∑ j ∈ Finset.range N, gu (f (j + 1))) / (N : ℝ) :=
    div_le_div_of_nonneg_right hsumu (Nat.cast_nonneg N)
  change dist ((wallIntervalCount f N u v : ℝ) / (N : ℝ))
    (v - u) < ε
  rw [Real.dist_eq, abs_lt]
  dsimp [η] at hdistl hdistu hintl hintu
  constructor
  · linarith [(abs_lt.mp hdistl).1]
  · linarith [(abs_lt.mp hdistu).2]

/-- The nonzero integer Fourier character criterion implies
Wall's distribution-function definition of uniform distribution.
Wall (1949), Section 2, quoted Weyl criterion. -/
theorem wallUD_of_weyl (f : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        Filter.atTop (nhds 0)) :
    WallUD f := by
  apply (wallUD_iff_intervalUD f).2
  intro u v hu huv hv
  exact wallWeyl_interval_frequency f hweyl u v hu huv hv

/-- Weyl's criterion: Wall uniform distribution is equivalent to
vanishing of every nonconstant integer Fourier character average.
Wall (1949), Section 2, lines 32–35. -/
theorem wallUD_iff_weyl (f : ℕ → ℝ) :
    WallUD f ↔ ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
        Filter.atTop (nhds 0) := by
  constructor
  · intro hf h hh
    exact wallUD_weyl_forward f hf h hh
  · exact wallUD_of_weyl f

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallWeyl_continuous_average
#print axioms Agafonov.Wall1949.wallUD_of_weyl
#print axioms Agafonov.Wall1949.wallUD_iff_weyl
