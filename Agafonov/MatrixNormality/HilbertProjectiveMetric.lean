import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hilbert projective metric for finite nonnegative rows

Definition 10, Lemmas 11–12 and Theorem 13 of Bienvenu–Cifuentes–Gimbert,
*Characterizing normality via automata and random matrix products* (arXiv:2604.12457v1).

The support-indexed Hilbert distance `HilbertDist E u v` is the oscillation of `log (u i / v i)`
over `i ∈ E`. It is a pseudometric on vectors with positive support `E`, is invariant under
positive rescaling, dominates the `ℓ¹` distance of probability vectors, does not increase under
multiplication by a nonnegative matrix, and contracts by the explicit factor `1 - a / (2 * b)`
under a rectangular matrix whose entries lie in `[a, b]` with `0 < a`.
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
private noncomputable def finOsc {ι : Type*} (E : Finset ι) (f : ι → ℝ) : ℝ := by
  classical
  exact if hE : E.Nonempty then E.sup' hE f - E.inf' hE f else 0

private theorem finOsc_nonneg {ι : Type*} (E : Finset ι)
    (hE : E.Nonempty) (f : ι → ℝ) : 0 ≤ finOsc E f := by
  classical
  obtain ⟨i, hi⟩ := hE
  have hE' : E.Nonempty := ⟨i, hi⟩
  have hmax := Finset.le_sup' f hi
  have hmin := Finset.inf'_le f hi
  simpa only [finOsc, dif_pos hE'] using
    (sub_nonneg.mpr (hmin.trans hmax))

private theorem finOsc_pairwise {ι : Type*} (E : Finset ι)
    (hE : E.Nonempty) (f : ι → ℝ) (C : ℝ) :
    finOsc E f ≤ C ↔
      ∀ i ∈ E, ∀ j ∈ E, f i - f j ≤ C := by
  classical
  constructor
  · intro h i hi j hj
    have hi' := Finset.le_sup' f hi
    have hj' := Finset.inf'_le f hj
    simp only [finOsc, dif_pos hE] at h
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
    simp only [finOsc, dif_pos hE]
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
    simp only [finOsc, dif_pos hE, hs, hi]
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
  simpa only [finOsc, dif_pos hE, A, B] using htotal

/-- Lemma 12: a positive output coordinate is reached from a positive
input coordinate through a positive matrix entry. -/
theorem row_support_vecMul {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 ≤ u i)
    (j : Fin n) :
    0 < Matrix.vecMul u M j ↔
      ∃ i, 0 < u i ∧ 0 < M i j := by
  classical
  change 0 < (∑ i, u i * M i j) ↔ _
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      rcases (mul_pos_iff.mp hi) with h | h
      · exact ⟨i, h.1, h.2⟩
      · exact False.elim ((not_lt_of_ge (hu i)) h.1)
    · rintro ⟨i, hui, hMi⟩
      exact ⟨i, mul_pos hui hMi⟩
  · intro i _
    exact mul_nonneg (hu i) (hM i j)


/-- The logarithmic ratio of any two positive matrix outputs lies
between the extreme input logarithmic ratios (Lemma 12). -/
private theorem vecMul_log_ratio_bounds {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (j : Fin n)
    (huj : 0 < Matrix.vecMul u M j)
    (hvj : 0 < Matrix.vecMul v M j) :
    E.inf' hE (fun i => Real.log (u i / v i)) ≤
      Real.log (Matrix.vecMul u M j / Matrix.vecMul v M j) ∧
    Real.log (Matrix.vecMul u M j / Matrix.vecMul v M j) ≤
      E.sup' hE (fun i => Real.log (u i / v i)) := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (u i / v i)
  let A : ℝ := E.sup' hE f
  let B : ℝ := E.inf' hE f
  have hupper_coord (i : Fin m) :
      u i ≤ Real.exp A * v i := by
    by_cases hi : i ∈ E
    · have hlog : f i ≤ A := Finset.le_sup' f hi
      have he := Real.exp_le_exp.mpr hlog
      dsimp [f] at he
      rw [Real.exp_log (div_pos (hu.1 i hi) (hv.1 i hi))] at he
      exact (div_le_iff₀ (hv.1 i hi)).mp he
    · simp [hu.2 i hi, hv.2 i hi]
  have hlower_coord (i : Fin m) :
      Real.exp B * v i ≤ u i := by
    by_cases hi : i ∈ E
    · have hlog : B ≤ f i := Finset.inf'_le f hi
      have he := Real.exp_le_exp.mpr hlog
      dsimp [f] at he
      rw [Real.exp_log (div_pos (hu.1 i hi) (hv.1 i hi))] at he
      exact (le_div_iff₀ (hv.1 i hi)).mp he
    · simp [hu.2 i hi, hv.2 i hi]
  have hupper :
      Matrix.vecMul u M j ≤
        Real.exp A * Matrix.vecMul v M j := by
    change (∑ i : Fin m, u i * M i j) ≤
      Real.exp A * (∑ i : Fin m, v i * M i j)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hupper_coord i) (hM i j)
  have hlower :
      Real.exp B * Matrix.vecMul v M j ≤
        Matrix.vecMul u M j := by
    change Real.exp B * (∑ i : Fin m, v i * M i j) ≤
      ∑ i : Fin m, u i * M i j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hlower_coord i) (hM i j)
  have hratioUpper :
      Matrix.vecMul u M j / Matrix.vecMul v M j ≤ Real.exp A :=
    (div_le_iff₀ hvj).mpr hupper
  have hratioLower :
      Real.exp B ≤ Matrix.vecMul u M j / Matrix.vecMul v M j :=
    (le_div_iff₀ hvj).mpr hlower
  constructor
  · calc
      E.inf' hE (fun i => Real.log (u i / v i)) =
          Real.log (Real.exp B) := by simp [B, f]
      _ ≤ Real.log (Matrix.vecMul u M j / Matrix.vecMul v M j) :=
        Real.log_le_log (Real.exp_pos B) hratioLower
  · calc
      Real.log (Matrix.vecMul u M j / Matrix.vecMul v M j) ≤
          Real.log (Real.exp A) :=
        Real.log_le_log (div_pos huj hvj) hratioUpper
      _ = E.sup' hE (fun i => Real.log (u i / v i)) := by simp [A, f]

/-- Lemma 12: a nonnegative rectangular matrix cannot increase the
Hilbert distance of rows with a common surviving support. -/
theorem hilbert_vecMul_nonexpansive {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (F : Finset (Fin n)) (hF : F.Nonempty)
    (u v : Fin m → ℝ)
    (hu : HasPosSupport E u) (hv : HasPosSupport E v)
    (huM : HasPosSupport F (Matrix.vecMul u M))
    (hvM : HasPosSupport F (Matrix.vecMul v M)) :
    HilbertDist F (Matrix.vecMul u M) (Matrix.vecMul v M) ≤
      HilbertDist E u v := by
  classical
  change finOsc F (fun j =>
    Real.log (Matrix.vecMul u M j / Matrix.vecMul v M j)) ≤
      finOsc E (fun i => Real.log (u i / v i))
  apply (finOsc_pairwise F hF _ _).2
  intro j hj k hk
  obtain ⟨_, hjUpper⟩ :=
    vecMul_log_ratio_bounds M hM E hE u v hu hv j
      (huM.1 j hj) (hvM.1 j hj)
  obtain ⟨hkLower, _⟩ :=
    vecMul_log_ratio_bounds M hM E hE u v hu hv k
      (huM.1 k hk) (hvM.1 k hk)
  have hdist :
      finOsc E (fun i => Real.log (u i / v i)) =
        E.sup' hE (fun i => Real.log (u i / v i)) -
          E.inf' hE (fun i => Real.log (u i / v i)) := by
    simp [finOsc, hE]
  rw [hdist]
  linarith


/-- A common nonnegative mass in two finite probability rows reduces
the oscillation of every linear statistic by the remaining mass. -/
private theorem common_mass_osc_le {r : ℕ} (hr : 0 < r)
    (h p q w : Fin r → ℝ) (δ : ℝ)
    (hp : ∀ i, δ * w i ≤ p i)
    (hq : ∀ i, δ * w i ≤ q i)
    (hps : ∑ i, p i = 1)
    (hqs : ∑ i, q i = 1)
    (hws : ∑ i, w i = 1) :
    (∑ i, p i * h i) - (∑ i, q i * h i) ≤
      (1 - δ) * finOsc Finset.univ h := by
  classical
  have hE : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let H : ℝ := (Finset.univ : Finset (Fin r)).sup' hE h
  let L : ℝ := (Finset.univ : Finset (Fin r)).inf' hE h
  have hpsum : (∑ i, (p i - δ * w i)) = 1 - δ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hps, hws, mul_one]
  have hqsum : (∑ i, (q i - δ * w i)) = 1 - δ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hqs, hws, mul_one]
  have hupper :
      (∑ i, (p i - δ * w i) * h i) ≤ (1 - δ) * H := by
    calc
      _ ≤ ∑ i, (p i - δ * w i) * H := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' h (Finset.mem_univ i))
          (sub_nonneg.mpr (hp i))
      _ = (1 - δ) * H := by
        rw [← Finset.sum_mul, hpsum]
  have hlower :
      (1 - δ) * L ≤ ∑ i, (q i - δ * w i) * h i := by
    calc
      _ = ∑ i, (q i - δ * w i) * L := by
        rw [← Finset.sum_mul, hqsum]
      _ ≤ ∑ i, (q i - δ * w i) * h i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.inf'_le h (Finset.mem_univ i))
          (sub_nonneg.mpr (hq i))
  have hosc : finOsc (Finset.univ : Finset (Fin r)) h = H - L := by
    simp [finOsc, hE, H, L]
  calc
    (∑ i, p i * h i) - (∑ i, q i * h i) =
        (∑ i, (p i - δ * w i) * h i) -
          (∑ i, (q i - δ * w i) * h i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    _ ≤ (1 - δ) * H - (1 - δ) * L := sub_le_sub hupper hlower
    _ = (1 - δ) * finOsc (Finset.univ : Finset (Fin r)) h := by
      rw [hosc]
      ring


/-- The derivative of the logarithmic ratio of two strictly positive
matrix outputs contracts the input Hilbert oscillation.
The common-mass estimate yields the coefficient from Theorem 13. -/
private theorem positive_rectangular_pair_deriv_bound {r s : ℕ}
    (hr : 0 < r) (B : Matrix (Fin r) (Fin s) ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hB : ∀ i j, a ≤ B i j ∧ B i j ≤ b)
    (u v : Fin r → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (j k : Fin s) (t : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ =>
      Real.log (∑ i : Fin r,
        (B i j * (u i * Real.exp (x * Real.log (v i / u i))))) -
      Real.log (∑ i : Fin r,
        (B i k * (u i * Real.exp (x * Real.log (v i / u i)))))) t ∧
    deriv (fun x : ℝ =>
      Real.log (∑ i : Fin r,
        (B i j * (u i * Real.exp (x * Real.log (v i / u i))))) -
      Real.log (∑ i : Fin r,
        (B i k * (u i * Real.exp (x * Real.log (v i / u i)))))) t ≤
      (1 - a / (2 * b)) * HilbertDist Finset.univ u v := by
  classical
  have hb : 0 < b := ha.trans_le hab
  let h : Fin r → ℝ := fun i => Real.log (v i / u i)
  let z : ℝ → Fin r → ℝ :=
    fun x i => u i * Real.exp (x * h i)
  let Z : ℝ → ℝ := fun x => ∑ i : Fin r, z x i
  let L : ℝ → Fin s → ℝ :=
    fun x j => ∑ i : Fin r, (B i j * z x i)
  let δ : ℝ := a / (2 * b)
  let p : ℝ → Fin s → Fin r → ℝ :=
    fun x j i => B i j * z x i / L x j
  let q : ℝ → Fin r → ℝ :=
    fun x i => z x i / Z x
  have hzpos (x : ℝ) (i : Fin r) : 0 < z x i :=
    mul_pos (hu i) (Real.exp_pos _)
  have hZpos (x : ℝ) : 0 < Z x := by
    change 0 < ∑ i : Fin r, z x i
    rw [Finset.sum_pos_iff_of_nonneg]
    · exact ⟨⟨0, hr⟩, Finset.mem_univ _, hzpos x ⟨0, hr⟩⟩
    · intro i _
      exact (hzpos x i).le
  have hLpos (x : ℝ) (j : Fin s) : 0 < L x j := by
    change 0 < ∑ i : Fin r, (B i j * z x i)
    rw [Finset.sum_pos_iff_of_nonneg]
    · refine ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
      exact mul_pos (ha.trans_le (hB _ j).1) (hzpos x _)
    · intro i _
      exact mul_nonneg (ha.trans_le (hB i j).1).le (hzpos x i).le
  have hLupper (x : ℝ) (j : Fin s) : L x j ≤ b * Z x := by
    change (∑ i : Fin r, B i j * z x i) ≤
      b * (∑ i : Fin r, z x i)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hB i j).2 (hzpos x i).le
  have hpSum (x : ℝ) (j : Fin s) : ∑ i, p x j i = 1 := by
    change (∑ i : Fin r, (B i j * z x i) / L x j) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change L x j * (L x j)⁻¹ = 1
    exact mul_inv_cancel₀ (hLpos x j).ne'
  have hqSum (x : ℝ) : ∑ i, q x i = 1 := by
    change (∑ i : Fin r, z x i / Z x) = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change Z x * (Z x)⁻¹ = 1
    exact mul_inv_cancel₀ (hZpos x).ne'
  have hminor (x : ℝ) (j : Fin s) (i : Fin r) :
      δ * q x i ≤ p x j i := by
    have hZ := hZpos x
    have hL := hLpos x j
    have hz := hzpos x i
    have hweighted :
        a * L x j ≤ b * B i j * Z x := by
      calc
        a * L x j ≤ a * (b * Z x) :=
          mul_le_mul_of_nonneg_left (hLupper x j) ha.le
        _ = b * (a * Z x) := by ring
        _ ≤ b * (B i j * Z x) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hB i j).1 hZ.le) hb.le
        _ = b * B i j * Z x := by ring
    have hwpos : 0 ≤ b * B i j * Z x :=
      mul_nonneg (mul_nonneg hb.le (ha.trans_le (hB i j).1).le) hZ.le
    have hw : a * L x j ≤ (2 * b) * B i j * Z x := by
      nlinarith [hweighted, hwpos]
    have hcross := mul_le_mul_of_nonneg_right hw hz.le
    have hden : 0 < (2 * b) * Z x := by positivity
    calc
      δ * q x i = (a * z x i) / ((2 * b) * Z x) := by
        dsimp [δ, q]
        field_simp [hb.ne', hZ.ne']
      _ ≤ (B i j * z x i) / L x j := by
        apply (div_le_div_iff₀ hden hL).mpr
        nlinarith [hcross]
      _ = p x j i := rfl
  have hzderiv (i : Fin r) (x : ℝ) :
      HasDerivAt (fun y : ℝ => z y i) (z x i * h i) x := by
    have hlin : HasDerivAt (fun y : ℝ => y * h i) (h i) x :=
      hasDerivAt_mul_const (h i)
    simpa only [z, mul_assoc] using
      (hlin.exp.const_mul (u i))
  have hLderiv (x : ℝ) (j : Fin s) :
      HasDerivAt (fun y : ℝ => L y j)
        (∑ i : Fin r, B i j * z x i * h i) x := by
    simpa only [L, mul_assoc] using
      (HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) =>
        (hzderiv i x).const_mul (B i j)))
  have hscore (x : ℝ) (j : Fin s) :
      (∑ i : Fin r, p x j i * h i) =
        (∑ i : Fin r, B i j * z x i * h i) / L x j := by
    calc
      _ = ∑ i : Fin r, (B i j * z x i * h i) * (L x j)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [p]
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [← Finset.sum_mul, div_eq_mul_inv]
  have hFderiv (x : ℝ) (j : Fin s) :
      HasDerivAt (fun y : ℝ => Real.log (L y j))
        (∑ i : Fin r, p x j i * h i) x := by
    rw [hscore x j]
    exact (hLderiv x j).log (hLpos x j).ne'
  have hD : HasDerivAt
      (fun y : ℝ => Real.log (L y j) - Real.log (L y k))
      ((∑ i : Fin r, p t j i * h i) -
        (∑ i : Fin r, p t k i * h i)) t :=
    (hFderiv t j).sub (hFderiv t k)
  have hSuppU : HasPosSupport (Finset.univ : Finset (Fin r)) u :=
    ⟨fun i _ => hu i, by simp⟩
  have hSuppV : HasPosSupport (Finset.univ : Finset (Fin r)) v :=
    ⟨fun i _ => hv i, by simp⟩
  have hUnivR : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hInput :
      finOsc (Finset.univ : Finset (Fin r)) h =
        HilbertDist Finset.univ u v := by
    calc
      _ = HilbertDist Finset.univ v u := rfl
      _ = HilbertDist Finset.univ u v :=
        hilbert_symm _ v u hSuppV hSuppU
  have hstat :=
    common_mass_osc_le hr h (p t j) (p t k) (q t) δ
      (hminor t j) (hminor t k)
      (hpSum t j) (hpSum t k) (hqSum t)
  change (∑ i : Fin r, p t j i * h i) -
      (∑ i : Fin r, p t k i * h i) ≤
      (1 - δ) * finOsc Finset.univ h at hstat
  rw [hInput] at hstat
  have hEql :
      (fun x : ℝ =>
        Real.log (∑ i : Fin r,
          (B i j * (u i * Real.exp (x * Real.log (v i / u i))))) -
        Real.log (∑ i : Fin r,
          (B i k * (u i * Real.exp (x * Real.log (v i / u i)))))) =
      (fun x : ℝ => Real.log (L x j) - Real.log (L x k)) := rfl
  constructor
  · rw [hEql]
    exact hD.differentiableAt
  · rw [hEql, hD.deriv]
    exact hstat


/-- Theorem 13: a strictly positive rectangular matrix is a strict
Hilbert-projective contraction, with explicit coefficient 1 - a/(2b).
The proof uses only finite log-sum differentiation and common mass. -/
theorem positive_rectangular_contraction {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (B : Matrix (Fin r) (Fin s) ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hB : ∀ i j, a ≤ B i j ∧ B i j ≤ b)
    (u v : Fin r → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    HilbertDist Finset.univ (Matrix.vecMul u B) (Matrix.vecMul v B) ≤
      (1 - a / (2 * b)) * HilbertDist Finset.univ u v := by
  classical
  let F : Fin s → ℝ → ℝ := fun j x =>
    Real.log (∑ i : Fin r,
      (B i j * (u i * Real.exp (x * Real.log (v i / u i)))))
  have hzero (j : Fin s) :
      F j 0 = Real.log (Matrix.vecMul u B j) := by
    change
      Real.log (∑ i : Fin r,
        (B i j * (u i * Real.exp (0 * Real.log (v i / u i))))) =
      Real.log (∑ i : Fin r, u i * B i j)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [zero_mul, Real.exp_zero, mul_one]
    ring
  have hone (j : Fin s) :
      F j 1 = Real.log (Matrix.vecMul v B j) := by
    change
      Real.log (∑ i : Fin r,
        (B i j * (u i * Real.exp (1 * Real.log (v i / u i))))) =
      Real.log (∑ i : Fin r, v i * B i j)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [one_mul, Real.exp_log (div_pos (hv i) (hu i))]
    field_simp [(hu i).ne']
  have houtU (j : Fin s) : 0 < Matrix.vecMul u B j := by
    apply (row_support_vecMul B u
      (fun i j => (ha.trans_le (hB i j).1).le)
      (fun i => (hu i).le) j).mpr
    exact ⟨⟨0, hr⟩, hu _, ha.trans_le (hB _ j).1⟩
  have houtV (j : Fin s) : 0 < Matrix.vecMul v B j := by
    apply (row_support_vecMul B v
      (fun i j => (ha.trans_le (hB i j).1).le)
      (fun i => (hv i).le) j).mpr
    exact ⟨⟨0, hr⟩, hv _, ha.trans_le (hB _ j).1⟩
  have hsupU :
      HasPosSupport (Finset.univ : Finset (Fin s)) (Matrix.vecMul u B) :=
    ⟨fun i _ => houtU i, by simp⟩
  have hsupV :
      HasPosSupport (Finset.univ : Finset (Fin s)) (Matrix.vecMul v B) :=
    ⟨fun i _ => houtV i, by simp⟩
  have hmean (j k : Fin s) :
      (F j 1 - F k 1) - (F j 0 - F k 0) ≤
        (1 - a / (2 * b)) * HilbertDist Finset.univ u v := by
    have hdiff : Differentiable ℝ (fun x => F j x - F k x) :=
      fun t => (positive_rectangular_pair_deriv_bound
        hr B a b ha hab hB u v hu hv j k t).1
    have hbnd : ∀ t : ℝ,
        deriv (fun x => F j x - F k x) t ≤
          (1 - a / (2 * b)) * HilbertDist Finset.univ u v :=
      fun t => (positive_rectangular_pair_deriv_bound
        hr B a b ha hab hB u v hu hv j k t).2
    simpa only [sub_zero, mul_one] using
      (image_sub_le_mul_sub_of_deriv_le hdiff hbnd
        (show (0 : ℝ) ≤ 1 by norm_num))
  have hreverse :
      HilbertDist Finset.univ (Matrix.vecMul v B) (Matrix.vecMul u B) ≤
        (1 - a / (2 * b)) * HilbertDist Finset.univ u v := by
    change finOsc (Finset.univ : Finset (Fin s))
      (fun j => Real.log (Matrix.vecMul v B j / Matrix.vecMul u B j)) ≤ _
    have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    apply (finOsc_pairwise _ hne _ _).2
    intro j _ k _
    have h := hmean j k
    rw [hone j, hone k, hzero j, hzero k] at h
    have hj :
        Real.log (Matrix.vecMul v B j / Matrix.vecMul u B j) =
          Real.log (Matrix.vecMul v B j) -
            Real.log (Matrix.vecMul u B j) :=
      Real.log_div (houtV j).ne' (houtU j).ne'
    have hk :
        Real.log (Matrix.vecMul v B k / Matrix.vecMul u B k) =
          Real.log (Matrix.vecMul v B k) -
            Real.log (Matrix.vecMul u B k) :=
      Real.log_div (houtV k).ne' (houtU k).ne'
    rw [hj, hk]
    linarith
  have hUnivS : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hsym :
      HilbertDist Finset.univ (Matrix.vecMul u B) (Matrix.vecMul v B) =
        HilbertDist Finset.univ (Matrix.vecMul v B) (Matrix.vecMul u B) :=
    hilbert_symm _ _ _ hsupU hsupV
  rw [hsym]
  exact hreverse


end Agafonov

#print axioms Agafonov.hilbert_nonneg
#print axioms Agafonov.hilbert_symm
#print axioms Agafonov.hilbert_triangle
#print axioms Agafonov.hilbert_scale
#print axioms Agafonov.hilbert_lone_le
#print axioms Agafonov.hilbert_self
#print axioms Agafonov.row_support_vecMul
#print axioms Agafonov.hilbert_vecMul_nonexpansive
#print axioms Agafonov.positive_rectangular_contraction
