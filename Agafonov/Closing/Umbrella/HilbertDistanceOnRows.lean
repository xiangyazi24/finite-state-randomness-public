module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Hilbert distance on a common finite support

Bienvenu–Cifuentes–Gimbert, Definition 10 and Lemma 11.
-/

namespace Agafonov
open scoped BigOperators

/-- Positive on the prescribed finite support and zero elsewhere. -/
def HasPosSupport {m : ℕ} (E : Finset (Fin m)) (u : Fin m → ℝ) : Prop :=
  (∀ i ∈ E, 0 < u i) ∧ (∀ i ∉ E, u i = 0)

private theorem HasPosSupport.nonneg {m : ℕ} {E : Finset (Fin m)}
    {u : Fin m → ℝ} (hu : HasPosSupport E u) (i : Fin m) :
    0 ≤ u i := by
  classical
  by_cases hi : i ∈ E
  · exact (hu.1 i hi).le
  · simp [hu.2 i hi]

/-- Oscillation of a finite function, set to zero for an empty set. -/
noncomputable def finOsc {ι : Type*} (E : Finset ι) (f : ι → ℝ) : ℝ := by
  classical
  exact if hE : E.Nonempty then E.sup' hE f - E.inf' hE f else 0

private theorem finOsc_nonneg {ι : Type*} (E : Finset ι)
    (hE : E.Nonempty) (f : ι → ℝ) : 0 ≤ finOsc E f := by
  classical
  obtain ⟨i, hi⟩ := hE
  have hE' : E.Nonempty := ⟨i, hi⟩
  have hmax := Finset.le_sup' f hi
  have hmin := Finset.inf'_le f hi
  simpa only [finOsc, dite_eq_left hE'] using
    (sub_nonneg.mpr (hmin.trans hmax))

/-- Oscillation is bounded exactly when every pairwise difference is bounded.
Bienvenu–Cifuentes–Gimbert, Definition 10 and Lemma 11. -/
theorem finOsc_pairwise {ι : Type*} (E : Finset ι)
    (hE : E.Nonempty) (f : ι → ℝ) (C : ℝ) :
    finOsc E f ≤ C ↔
      ∀ i ∈ E, ∀ j ∈ E, f i - f j ≤ C := by
  classical
  constructor
  · intro h i hi j hj
    have hi' := Finset.le_sup' f hi
    have hj' := Finset.inf'_le f hj
    simp only [finOsc, dite_eq_left hE] at h
    linarith
  · intro h
    have hbelow (i : ι) (hi : i ∈ E) :
        f i - C ≤ E.inf' hE f := by
      apply Finset.le_inf' hE f
      intro j hj
      linarith [h i hi j hj]
    have habove : E.sup' hE f ≤ E.inf' hE f + C := by
      apply Finset.sup'_le hE f
      intro i hi
      linarith [hbelow i hi]
    simp only [finOsc, dite_eq_left hE]
    linarith [habove]

private theorem finOsc_congr {ι : Type*} (E : Finset ι)
    (f g : ι → ℝ) (h : ∀ i ∈ E, f i = g i) :
    finOsc E f = finOsc E g := by
  classical
  by_cases hE : E.Nonempty
  · have hs : E.sup' hE f = E.sup' hE g :=
      Finset.sup'_congr hE rfl h
    have hi : E.inf' hE f = E.inf' hE g :=
      Finset.inf'_congr hE rfl h
    simp only [finOsc, dite_eq_left hE, hs, hi]
  · simp [finOsc, hE]

private theorem finOsc_neg {ι : Type*} (E : Finset ι) (f : ι → ℝ) :
    finOsc E (fun i => -f i) = finOsc E f := by
  classical
  by_cases hE : E.Nonempty
  · apply le_antisymm
    · apply (finOsc_pairwise E hE (fun i => -f i) _).2
      intro i hi j hj
      have h := (finOsc_pairwise E hE f _).1 le_rfl j hj i hi
      linarith
    · apply (finOsc_pairwise E hE f _).2
      intro i hi j hj
      have h := (finOsc_pairwise E hE (fun i => -f i) _).1 le_rfl j hj i hi
      linarith
  · simp [finOsc, hE]

private theorem finOsc_add_le {ι : Type*} (E : Finset ι)
    (f g : ι → ℝ) :
    finOsc E (fun i => f i + g i) ≤ finOsc E f + finOsc E g := by
  classical
  by_cases hE : E.Nonempty
  · apply (finOsc_pairwise E hE (fun i => f i + g i) _).2
    intro i hi j hj
    have hf := (finOsc_pairwise E hE f _).1 le_rfl i hi j hj
    have hg := (finOsc_pairwise E hE g _).1 le_rfl i hi j hj
    linarith
  · simp [finOsc, hE]

private theorem finOsc_add_const {ι : Type*} (E : Finset ι)
    (f : ι → ℝ) (c : ℝ) :
    finOsc E (fun i => f i + c) = finOsc E f := by
  classical
  by_cases hE : E.Nonempty
  · apply le_antisymm
    · apply (finOsc_pairwise E hE (fun i => f i + c) _).2
      intro i hi j hj
      have h := (finOsc_pairwise E hE f _).1 le_rfl i hi j hj
      linarith
    · apply (finOsc_pairwise E hE f _).2
      intro i hi j hj
      have h := (finOsc_pairwise E hE (fun i => f i + c) _).1 le_rfl i hi j hj
      linarith
  · simp [finOsc, hE]

private theorem finOsc_const {ι : Type*} (E : Finset ι) (c : ℝ) :
    finOsc E (fun _ => c) = 0 := by
  classical
  by_cases hE : E.Nonempty
  · apply le_antisymm
    · apply (finOsc_pairwise E hE (fun _ => c) 0).2
      intro i _ j _
      simp
    · exact finOsc_nonneg E hE _
  · simp [finOsc, hE]

/-- Definition 10: the oscillation of logarithmic coordinate ratios. -/
noncomputable def HilbertDist {m : ℕ} (E : Finset (Fin m))
    (u v : Fin m → ℝ) : ℝ :=
  finOsc E (fun i => Real.log (u i / v i))

/-- Hilbert's distance is nonnegative on every nonempty index set, for arbitrary vectors. -/
theorem hilbert_nonneg {m : ℕ} (E : Finset (Fin m))
    (hE : E.Nonempty) (u v : Fin m → ℝ) :
    0 ≤ HilbertDist E u v :=
  finOsc_nonneg E hE _

/-- Symmetry of the positive-support Hilbert projective distance. -/
theorem hilbert_symm {m : ℕ} (E : Finset (Fin m))
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v) :
    HilbertDist E u v = HilbertDist E v u := by
  have hlog : ∀ i ∈ E,
      Real.log (v i / u i) = -Real.log (u i / v i) := by
    intro i hi
    rw [Real.log_div (hv.1 i hi).ne' (hu.1 i hi).ne',
      Real.log_div (hu.1 i hi).ne' (hv.1 i hi).ne']
    ring
  calc
    HilbertDist E u v =
        finOsc E (fun i => Real.log (u i / v i)) := rfl
    _ = finOsc E (fun i => -Real.log (u i / v i)) :=
      (finOsc_neg E _).symm
    _ = finOsc E (fun i => Real.log (v i / u i)) :=
      finOsc_congr E _ _ (fun i hi => (hlog i hi).symm)
    _ = HilbertDist E v u := rfl

/-- Triangle inequality of the positive-support Hilbert pseudometric. -/
theorem hilbert_triangle {m : ℕ} (E : Finset (Fin m))
    (u v w : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (hw : HasPosSupport E w) :
    HilbertDist E u w ≤ HilbertDist E u v + HilbertDist E v w := by
  have hlog : ∀ i ∈ E,
      Real.log (u i / w i) =
        Real.log (u i / v i) + Real.log (v i / w i) := by
    intro i hi
    rw [Real.log_div (hu.1 i hi).ne' (hw.1 i hi).ne',
      Real.log_div (hu.1 i hi).ne' (hv.1 i hi).ne',
      Real.log_div (hv.1 i hi).ne' (hw.1 i hi).ne']
    ring
  calc
    HilbertDist E u w =
        finOsc E (fun i =>
          Real.log (u i / v i) + Real.log (v i / w i)) :=
      finOsc_congr E _ _ hlog
    _ ≤ finOsc E (fun i => Real.log (u i / v i)) +
        finOsc E (fun i => Real.log (v i / w i)) :=
      finOsc_add_le E _ _
    _ = HilbertDist E u v + HilbertDist E v w := rfl

/-- Invariance under independent positive scalings of the two rows. -/
theorem hilbert_scale {m : ℕ} (E : Finset (Fin m))
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    HilbertDist E (fun i => c * u i) (fun i => d * v i) =
      HilbertDist E u v := by
  have hlog : ∀ i ∈ E,
      Real.log ((c * u i) / (d * v i)) =
        Real.log (u i / v i) + Real.log (c / d) := by
    intro i hi
    have huc := hu.1 i hi
    have hvd := hv.1 i hi
    calc
      Real.log ((c * u i) / (d * v i)) =
          (Real.log c + Real.log (u i)) -
            (Real.log d + Real.log (v i)) := by
        rw [Real.log_div (mul_ne_zero hc.ne' huc.ne')
          (mul_ne_zero hd.ne' hvd.ne'),
          Real.log_mul hc.ne' huc.ne', Real.log_mul hd.ne' hvd.ne']
      _ = Real.log (u i / v i) + Real.log (c / d) := by
        rw [Real.log_div huc.ne' hvd.ne', Real.log_div hc.ne' hd.ne']
        ring
  calc
    HilbertDist E (fun i => c * u i) (fun i => d * v i) =
        finOsc E (fun i =>
          Real.log (u i / v i) + Real.log (c / d)) :=
      finOsc_congr E _ _ hlog
    _ = finOsc E (fun i => Real.log (u i / v i)) :=
      finOsc_add_const E _ _
    _ = HilbertDist E u v := rfl

/-- Zero self-distance of a positive row (Definition 10). -/
theorem hilbert_self {m : ℕ} (E : Finset (Fin m))
    (u : Fin m → ℝ)
    (hu : HasPosSupport E u) :
    HilbertDist E u u = 0 := by
  calc
    HilbertDist E u u = finOsc E (fun _ => (0 : ℝ)) :=
      finOsc_congr E _ _ (by
        intro i hi
        rw [div_self (hu.1 i hi).ne', Real.log_one])
    _ = 0 := finOsc_const E 0


/-- Two positive masses satisfy a local logarithmic difference bound. -/
private theorem sub_le_mul_log_div (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  have hinv : (x / y)⁻¹ = y / x := by
    field_simp [hx.ne', hy.ne']
  rw [hinv] at hlog
  have h := mul_le_mul_of_nonneg_left hlog hx.le
  have heq : x * (1 - y / x) = x - y := by
    field_simp [hx.ne']
  rw [heq] at h
  exact h

private theorem exists_supported_ge {m : ℕ} (E : Finset (Fin m))
    (hE : E.Nonempty) (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (huOne : ∑ i, u i = 1) (hvOne : ∑ i, v i = 1) :
    ∃ i ∈ E, v i ≤ u i := by
  classical
  by_contra hh
  have hlt : ∀ i ∈ E, u i < v i := by
    intro i hi
    have hn : ¬ v i ≤ u i := by
      intro hle
      exact hh ⟨i, hi, hle⟩
    exact lt_of_not_ge hn
  have hsum : (∑ i, u i) < ∑ i, v i := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ E
      · exact (hlt i hi).le
      · rw [hu.2 i hi, hv.2 i hi]
    · obtain ⟨i, hi⟩ := hE
      exact ⟨i, Finset.mem_univ _, hlt i hi⟩
  rw [huOne, hvOne] at hsum
  exact (lt_irrefl (1 : ℝ)) hsum

/-- Lemma 11: the sum of absolute coordinate differences between two
positive unit rows is bounded by their Hilbert distance. -/
theorem hilbert_lone_le {m : ℕ} (E : Finset (Fin m))
    (hE : E.Nonempty) (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (huOne : ∑ i, u i = 1) (hvOne : ∑ i, v i = 1) :
    (∑ i, |u i - v i|) ≤ HilbertDist E u v := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (u i / v i)
  let A : ℝ := E.sup' hE f
  let B : ℝ := E.inf' hE f
  obtain ⟨iA, hiA, hAi⟩ :=
    exists_supported_ge E hE u v hu hv huOne hvOne
  obtain ⟨iB, hiB, hBi⟩ :=
    exists_supported_ge E hE v u hv hu hvOne huOne
  have hA : 0 ≤ A := by
    have hrat : 1 ≤ u iA / v iA :=
      (one_le_div (hv.1 iA hiA)).mpr hAi
    have hl : 0 ≤ f iA := Real.log_nonneg hrat
    exact hl.trans (Finset.le_sup' f hiA)
  have hB : B ≤ 0 := by
    have hrat : u iB / v iB ≤ 1 :=
      (div_le_one (hv.1 iB hiB)).mpr hBi
    have hl : f iB ≤ 0 :=
      Real.log_nonpos (div_pos (hu.1 iB hiB) (hv.1 iB hiB)).le hrat
    exact (Finset.inf'_le f hiB).trans hl
  let P : Finset (Fin m) := Finset.univ.filter (fun i => v i ≤ u i)
  let N : Finset (Fin m) := Finset.univ.filter (fun i => ¬ v i ≤ u i)
  have hp (i : Fin m) (hi : v i ≤ u i) :
      |u i - v i| ≤ A * u i := by
    by_cases he : i ∈ E
    · have hstep := sub_le_mul_log_div (u i) (v i) (hu.1 i he) (hv.1 i he)
      have hbound : f i ≤ A := Finset.le_sup' f he
      have hmul := mul_le_mul_of_nonneg_left hbound (hu.1 i he).le
      rw [abs_of_nonneg (sub_nonneg.mpr hi)]
      dsimp [f] at hmul
      nlinarith
    · simp [hu.2 i he, hv.2 i he]
  have hn (i : Fin m) (hi : ¬ v i ≤ u i) :
      |u i - v i| ≤ (-B) * v i := by
    have hlt : u i < v i := lt_of_not_ge hi
    have he : i ∈ E := by
      by_contra h
      have hu0 := hu.2 i h
      have hv0 := hv.2 i h
      simp [hu0, hv0] at hlt
    have hstep := sub_le_mul_log_div (v i) (u i) (hv.1 i he) (hu.1 i he)
    have hbound : B ≤ f i := Finset.inf'_le f he
    have hlog : Real.log (v i / u i) = -f i := by
      dsimp [f]
      rw [Real.log_div (hv.1 i he).ne' (hu.1 i he).ne',
        Real.log_div (hu.1 i he).ne' (hv.1 i he).ne']
      ring
    have hmul := mul_le_mul_of_nonneg_left
      (show Real.log (v i / u i) ≤ -B by rw [hlog]; linarith)
      (hv.1 i he).le
    rw [abs_of_neg (sub_neg.mpr hlt)]
    nlinarith
  have hpSum :
      (∑ i ∈ P, |u i - v i|) ≤ A * ∑ i ∈ P, u i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hp i (Finset.mem_filter.mp hi).2
  have hnSum :
      (∑ i ∈ N, |u i - v i|) ≤ (-B) * ∑ i ∈ N, v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hn i (Finset.mem_filter.mp hi).2
  have hpMass : (∑ i ∈ P, u i) ≤ 1 := by
    calc
      _ ≤ ∑ i : Fin m, u i :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => hu.nonneg i)
      _ = 1 := huOne
  have hnMass : (∑ i ∈ N, v i) ≤ 1 := by
    calc
      _ ≤ ∑ i : Fin m, v i :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => hv.nonneg i)
      _ = 1 := hvOne
  have hsplit :
      (∑ i ∈ P, |u i - v i|) + (∑ i ∈ N, |u i - v i|) =
        ∑ i : Fin m, |u i - v i| := by
    exact Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin m))
      (fun i => v i ≤ u i) (fun i => |u i - v i|)
  have htotal :
      (∑ i : Fin m, |u i - v i|) ≤ A - B := by
    rw [← hsplit]
    calc
      _ ≤ A * (∑ i ∈ P, u i) + (-B) * (∑ i ∈ N, v i) :=
        add_le_add hpSum hnSum
      _ ≤ A * 1 + (-B) * 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hpMass hA)
          (mul_le_mul_of_nonneg_left hnMass (neg_nonneg.mpr hB))
      _ = A - B := by ring
  change (∑ i : Fin m, |u i - v i|) ≤ finOsc E f
  simpa only [finOsc, dite_eq_left hE, A, B] using htotal

end Agafonov
