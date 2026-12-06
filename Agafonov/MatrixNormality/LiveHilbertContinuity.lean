module
public import Agafonov.MatrixNormality.HilbertProjectiveMetric
public import Agafonov.MatrixNormality.StableCapitalGeometry
public import Agafonov.MatrixNormality.CaseTwoLiveDecay
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Hilbert continuity of live capital

Bienvenu–Cifuentes–Gimbert, *Characterizing normality via automata and
random matrix products* (2026), Proposition 32(d), pp. 25–26.

For two positive rows on the same nonempty support and with equal mass,
the Hilbert distance bounds the difference of live capital. The
argument gives the stronger factor one for every nonnegative distance
allowance; in particular it implies the paper's factor three without
a small-distance hypothesis.
-/

namespace Agafonov

open scoped BigOperators

private theorem liveHilbert_support_nonneg {m : ℕ}
    {E : Finset (Fin m)} {u : Fin m → ℝ}
    (hu : HasPosSupport E u) : NonnegRow u := by
  intro i
  by_cases hi : i ∈ E
  · exact (hu.1 i hi).le
  · simp [hu.2 i hi]

private theorem liveHilbert_mass_pos {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    0 < RowMass u := by
  change 0 < ∑ i : Fin m, u i
  rw [Finset.sum_pos_iff_of_nonneg]
  · obtain ⟨i, hi⟩ := hE
    exact ⟨i, Finset.mem_univ i, hu.1 i hi⟩
  · intro i _
    exact liveHilbert_support_nonneg hu i

private theorem liveHilbert_coordinate_lower {m : ℕ}
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hMass : RowMass u = RowMass v)
    (ε : ℝ) (hD : HilbertDist E u v ≤ ε) :
    ∀ i : Fin m, (1 - ε) * v i ≤ u i := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (u i / v i)
  let A : ℝ := E.sup' hE f
  let B : ℝ := E.inf' hE f
  have hOsc : HilbertDist E u v = A - B := by
    change (if he : E.Nonempty then
      E.sup' he f - E.inf' he f else 0) = A - B
    simp only [dite_eq_left hE]
    rfl
  have hCoords (i : Fin m) :
      Real.exp B * v i ≤ u i ∧
        u i ≤ Real.exp A * v i := by
    by_cases hi : i ∈ E
    · have hui : 0 < u i := hu.1 i hi
      have hvi : 0 < v i := hv.1 i hi
      have hlo : Real.exp B ≤ u i / v i := by
        have hh : B ≤ f i := Finset.inf'_le f hi
        have he := Real.exp_le_exp.mpr hh
        simpa only [f, Real.exp_log (div_pos hui hvi)] using he
      have hhi : u i / v i ≤ Real.exp A := by
        have hh : f i ≤ A := Finset.le_sup' f hi
        have he := Real.exp_le_exp.mpr hh
        simpa only [f, Real.exp_log (div_pos hui hvi)] using he
      exact ⟨(le_div_iff₀ hvi).mp hlo,
        (div_le_iff₀ hvi).mp hhi⟩
    · rw [hu.2 i hi, hv.2 i hi]
      exact ⟨by simp, by simp⟩
  have hVpos : 0 < RowMass v :=
    liveHilbert_mass_pos E hE v hv
  have hMassUpper :
      RowMass u ≤ Real.exp A * RowMass v := by
    change (∑ i : Fin m, u i) ≤
      Real.exp A * (∑ i : Fin m, v i)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hCoords i).2)
  have hExpA : (1 : ℝ) ≤ Real.exp A := by
    have hh : RowMass v ≤ Real.exp A * RowMass v := by
      calc
        RowMass v = RowMass u := hMass.symm
        _ ≤ Real.exp A * RowMass v := hMassUpper
    have hh' : (1 : ℝ) * RowMass v ≤
        Real.exp A * RowMass v := by
      simpa only [one_mul] using hh
    exact (mul_le_mul_iff_of_pos_right hVpos).mp hh'
  have hAnonneg : 0 ≤ A := by
    apply (Real.exp_le_exp).mp
    simpa only [Real.exp_zero] using hExpA
  have hBbound : -ε ≤ B := by
    have hh : A - B ≤ ε := hOsc ▸ hD
    linarith
  have hFactor : 1 - ε ≤ Real.exp B := by
    calc
      1 - ε ≤ Real.exp (-ε) := Real.one_sub_le_exp_neg ε
      _ ≤ Real.exp B := Real.exp_le_exp.mpr hBbound
  intro i
  have hvi : 0 ≤ v i := liveHilbert_support_nonneg hv i
  exact (mul_le_mul_of_nonneg_right hFactor hvi).trans (hCoords i).1

private theorem liveHilbert_le_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    rowLive M u ≤ RowMass u := by
  let s : Fin m → ℝ := maxStableSubvector M u hu
  have hs : StableRow M s :=
    ((stableMax_exists M u hu).choose_spec).1
  have hMassNonneg : 0 ≤ RowMass s := by
    change 0 ≤ ∑ i : Fin m, s i
    exact Finset.sum_nonneg (fun i _ => hs.1 i)
  have hLive : rowLive M u = RowMass u - RowMass s := by
    rw [rowLive_eq_residualMass M u hu]
    change (∑ i : Fin m, (u i - s i)) =
      (∑ i : Fin m, u i) - ∑ i : Fin m, s i
    rw [Finset.sum_sub_distrib]
  linarith

private theorem liveHilbert_one_sided {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) (hu : NonnegRow u) (hv : NonnegRow v)
    (hMass : RowMass u = RowMass v)
    (ε : ℝ) (hε : 0 ≤ ε) (hεOne : ε ≤ 1)
    (hCoords : ∀ i, (1 - ε) * v i ≤ u i) :
    rowLive M u - rowLive M v ≤ ε * RowMass u := by
  let s : Fin m → ℝ := maxStableSubvector M v hv
  have hs := (stableMax_exists M v hv).choose_spec
  have hc : 0 ≤ 1 - ε := sub_nonneg.mpr hεOne
  have hDom (i : Fin m) : (1 - ε) * s i ≤ u i := by
    calc
      (1 - ε) * s i ≤ (1 - ε) * v i :=
        mul_le_mul_of_nonneg_left (hs.2.1 i) hc
      _ ≤ u i := hCoords i
  have hBound :=
    caseTwo_live_le_of_stable_domination
      M u s hu hs.1 (1 - ε) hc hDom
  have hLiveV : rowLive M v = RowMass v - RowMass s := by
    rw [rowLive_eq_residualMass M v hv]
    change (∑ i : Fin m, (v i - s i)) =
      (∑ i : Fin m, v i) - ∑ i : Fin m, s i
    rw [Finset.sum_sub_distrib]
  have hsMass : RowMass s ≤ RowMass u := by
    calc
      RowMass s ≤ RowMass v :=
        Finset.sum_le_sum (fun i _ => hs.2.1 i)
      _ = RowMass u := hMass.symm
  calc
    rowLive M u - rowLive M v ≤
        (RowMass u - (1 - ε) * RowMass s) - rowLive M v :=
      sub_le_sub_right hBound _
    _ = ε * RowMass s := by
      rw [hLiveV, hMass]
      ring
    _ ≤ ε * RowMass u :=
      mul_le_mul_of_nonneg_left hsMass hε

private theorem liveHilbert_one_lipschitz {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hMass : RowMass u = RowMass v)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hD : HilbertDist E u v ≤ ε) :
    |rowLive M u - rowLive M v| ≤ ε * RowMass u := by
  have huNonneg : NonnegRow u := liveHilbert_support_nonneg hu
  have hvNonneg : NonnegRow v := liveHilbert_support_nonneg hv
  have hMassNonneg : 0 ≤ RowMass u := by
    change 0 ≤ ∑ i : Fin m, u i
    exact Finset.sum_nonneg (fun i _ => huNonneg i)
  by_cases hSmall : ε ≤ 1
  · have hDomU : ∀ i, (1 - ε) * v i ≤ u i :=
      liveHilbert_coordinate_lower E hE u v hu hv hMass ε hD
    have hDsym : HilbertDist E v u ≤ ε := by
      rw [← hilbert_symm E u v hu hv]
      exact hD
    have hDomV : ∀ i, (1 - ε) * u i ≤ v i :=
      liveHilbert_coordinate_lower E hE v u hv hu hMass.symm ε hDsym
    have hUpper :=
      liveHilbert_one_sided M u v huNonneg hvNonneg
        hMass ε hε hSmall hDomU
    have hLower :=
      liveHilbert_one_sided M v u hvNonneg huNonneg
        hMass.symm ε hε hSmall hDomV
    have hLower' :
        rowLive M v - rowLive M u ≤ ε * RowMass u := by
      rw [← hMass] at hLower
      exact hLower
    exact abs_le.mpr ⟨by linarith, hUpper⟩
  · have hBig : 1 ≤ ε :=
      le_of_lt (lt_of_not_ge hSmall)
    have hUlo : 0 ≤ rowLive M u :=
      rowLive_nonneg M u huNonneg
    have hVlo : 0 ≤ rowLive M v :=
      rowLive_nonneg M v hvNonneg
    have hUhi : rowLive M u ≤ RowMass u :=
      liveHilbert_le_mass M u huNonneg
    have hVhi : rowLive M v ≤ RowMass u := by
      calc
        rowLive M v ≤ RowMass v := liveHilbert_le_mass M v hvNonneg
        _ = RowMass u := hMass.symm
    have hBound :
        |rowLive M u - rowLive M v| ≤ RowMass u :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |rowLive M u - rowLive M v| ≤ RowMass u := hBound
      _ = (1 : ℝ) * RowMass u := (one_mul _).symm
      _ ≤ ε * RowMass u :=
        mul_le_mul_of_nonneg_right hBig hMassNonneg

/-- Hilbert continuity of live capital at equal mass: for rows with the same
positive support and the same mass, the live capitals differ by at most
`ε` times the mass when their Hilbert distance is at most `ε`. This is
Proposition 32(d), pp. 25–26, of Bienvenu–Cifuentes–Gimbert (2026), in a
stronger form: the paper prints the factor `3 ε` (for small `ε`), and the
factor `ε` here holds for every `ε ≥ 0`. -/
theorem rowLive_hilbert_lipschitz
    {q m : ℕ} (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hMass : RowMass u = RowMass v)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hD : HilbertDist E u v ≤ ε) :
    |rowLive M u - rowLive M v| ≤ ε * RowMass u :=
  liveHilbert_one_lipschitz M E hE u v hu hv hMass ε hε hD

end Agafonov
