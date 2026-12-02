import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.HilbertProjectiveMetric
import Agafonov.MatrixNormality.SupportAutomaton
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Risk continuity on an exact positive-support stratum

Bienvenu–Cifuentes–Gimbert (2026), Lemma 24, restricted to rows
with fixed exact positive support. Zero products and zero-letter
successors are treated separately from the logarithmic formula.
-/

namespace Agafonov

open scoped BigOperators

private theorem riskCont_nonneg {m : ℕ}
    {F : Finset (Fin m)} {u : Fin m → ℝ}
    (hu : HasPosSupport F u) : NonnegRow u := by
  intro i
  by_cases hi : i ∈ F
  · exact (hu.1 i hi).le
  · rw [hu.2 i hi]

private theorem riskCont_rowSupport_eq {m : ℕ}
    {F : Finset (Fin m)} {u : Fin m → ℝ}
    (hu : HasPosSupport F u) :
    rowSupport u = F := by
  classical
  ext i
  simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    by_contra hnot
    rw [hu.2 i hnot] at hi
    exact (lt_irrefl (0 : ℝ)) hi
  · intro hi
    exact hu.1 i hi

private theorem riskCont_wordMatrix_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) :
    ∀ (w : List (Fin q)) (i j : Fin m),
      0 ≤ wordMatrixList M w i j := by
  intro w
  induction w with
  | nil =>
      intro i j
      change 0 ≤ (1 : Matrix (Fin m) (Fin m) ℝ) i j
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
  | cons a w ih =>
      intro i j
      change 0 ≤ (M a * wordMatrixList M w) i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg
        (fun k _ => mul_nonneg (hM a i k) (ih k j))

private theorem riskCont_action_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (u : Fin m → ℝ) (hu : NonnegRow u)
    (w : List (Fin q)) :
    NonnegRow (Matrix.vecMul u (wordMatrixList M w)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, u i * wordMatrixList M w i j
  exact Finset.sum_nonneg
    (fun i _ => mul_nonneg (hu i)
      (riskCont_wordMatrix_nonneg M hM w i j))

private theorem riskCont_mass_zero_iff {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    RowMass u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hc :
        ∀ i : Fin m, u i = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hu i)).mp h
      exact fun i => hz i (Finset.mem_univ i)
    funext i
    exact hc i
  · rintro rfl
    simp [RowMass]

private theorem riskCont_support_empty_iff {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    rowSupport u = ∅ ↔ RowMass u = 0 := by
  rw [riskCont_mass_zero_iff u hu]
  constructor
  · intro he
    funext i
    have hn : ¬ 0 < u i := by
      intro hp
      have hi : i ∈ rowSupport u := by
        simpa [rowSupport] using hp
      rw [he] at hi
      exact Finset.notMem_empty i hi
    exact le_antisymm (le_of_not_gt hn) (hu i)
  · rintro rfl
    simp [rowSupport]

private theorem riskCont_mass_nonneg {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    0 ≤ RowMass u :=
  Finset.sum_nonneg (fun i _ => hu i)

/-- The word action of nonnegative matrices preserves equality of
exact positive supports, including the extinction branch.
Bienvenu–Cifuentes–Gimbert (2026), Lemma 24. -/
theorem riskCont_same_support {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y)
    (w : List (Fin q)) :
    rowSupport (Matrix.vecMul y (wordMatrixList M w)) =
        rowSupport (Matrix.vecMul x (wordMatrixList M w)) ∧
      (RowMass (Matrix.vecMul y (wordMatrixList M w)) = 0 ↔
        RowMass (Matrix.vecMul x (wordMatrixList M w)) = 0) := by
  have hxs := riskCont_rowSupport_eq hx
  have hys := riskCont_rowSupport_eq hy
  have hxw := supportSelector_run_rowSupport M hM x
    (riskCont_nonneg hx) w
  have hyw := supportSelector_run_rowSupport M hM y
    (riskCont_nonneg hy) w
  have hsame :
      rowSupport (Matrix.vecMul y (wordMatrixList M w)) =
        rowSupport (Matrix.vecMul x (wordMatrixList M w)) := by
    calc
      _ = (supportSelector M).run (rowSupport y) w := hyw.symm
      _ = (supportSelector M).run F w := by rw [hys]
      _ = (supportSelector M).run (rowSupport x) w := by rw [hxs]
      _ = _ := hxw
  refine ⟨hsame, ?_⟩
  have hxy : NonnegRow (Matrix.vecMul x (wordMatrixList M w)) :=
    riskCont_action_nonneg M hM x (riskCont_nonneg hx) w
  have hyy : NonnegRow (Matrix.vecMul y (wordMatrixList M w)) :=
    riskCont_action_nonneg M hM y (riskCont_nonneg hy) w
  rw [← riskCont_support_empty_iff _ hyy,
    ← riskCont_support_empty_iff _ hxy, hsame]

/-- Nonnegative matrix multiplication preserves coordinatewise scalar
bounds when the result is measured by total row mass. -/
private theorem riskCont_mass_action_le {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (u v : Fin m → ℝ) (c : ℝ)
    (h : ∀ i, u i ≤ c * v i) :
    RowMass (Matrix.vecMul u W) ≤ c * RowMass (Matrix.vecMul v W) := by
  have hmass (t : Fin m → ℝ) :
      RowMass (Matrix.vecMul t W) =
        ∑ i : Fin m, t i * ∑ j : Fin m, W i j := by
    simp only [RowMass, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hmass, hmass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 ≤ ∑ j : Fin m, W i j :=
    Finset.sum_nonneg (fun j _ => hW i j)
  calc
    u i * ∑ j : Fin m, W i j ≤
      (c * v i) * ∑ j : Fin m, W i j :=
        mul_le_mul_of_nonneg_right (h i) hi
    _ = c * (v i * ∑ j : Fin m, W i j) := by ring

private theorem riskCont_support_nonempty_mass_pos {m : ℕ}
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (u : Fin m → ℝ) (hu : HasPosSupport F u) :
    0 < RowMass u := by
  change 0 < ∑ i : Fin m, u i
  rw [Finset.sum_pos_iff_of_nonneg]
  · obtain ⟨i, hi⟩ := hF
    exact ⟨i, Finset.mem_univ i, hu.1 i hi⟩
  · intro i _
    exact riskCont_nonneg hu i

private theorem riskCont_log_extrema {m : ℕ}
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y) :
    ∃ A B : ℝ,
      HilbertDist F y x = A - B ∧
      (∀ i, Real.exp B * x i ≤ y i ∧ y i ≤ Real.exp A * x i) := by
  classical
  let f : Fin m → ℝ := fun i => Real.log (y i / x i)
  let A : ℝ := F.sup' hF f
  let B : ℝ := F.inf' hF f
  have hD : HilbertDist F y x = A - B := by
    change (if h : F.Nonempty then
      F.sup' h f - F.inf' h f else 0) = A - B
    (simp only [dif_pos hF]; rfl)
  refine ⟨A, B, hD, ?_⟩
  intro i
  by_cases hi : i ∈ F
  · have hxi : 0 < x i := hx.1 i hi
    have hyi : 0 < y i := hy.1 i hi
    have hlo : Real.exp B ≤ y i / x i := by
      have hh : B ≤ f i := Finset.inf'_le f hi
      have he := Real.exp_le_exp.mpr hh
      simpa only [f, Real.exp_log (div_pos hyi hxi)] using he
    have hhi : y i / x i ≤ Real.exp A := by
      have hh : f i ≤ A := Finset.le_sup' f hi
      have he := Real.exp_le_exp.mpr hh
      simpa only [f, Real.exp_log (div_pos hyi hxi)] using he
    exact ⟨(le_div_iff₀ hxi).mp hlo, (div_le_iff₀ hxi).mp hhi⟩
  · rw [hx.2 i hi, hy.2 i hi]
    exact ⟨by simp, by simp⟩

/-- Positive input rows with the same support satisfy projective
scalar bounds for the masses of all surviving word actions.
The coefficients are the extrema of input log-coordinate ratios. -/
private theorem riskCont_mass_log_bounds {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x y : Fin m → ℝ) (A B : ℝ)
    (hcoords : ∀ i, Real.exp B * x i ≤ y i ∧
      y i ≤ Real.exp A * x i)
    (w : List (Fin q))
    (hpos : 0 < RowMass (Matrix.vecMul x (wordMatrixList M w))) :
    B ≤ Real.log
      (RowMass (Matrix.vecMul y (wordMatrixList M w)) /
        RowMass (Matrix.vecMul x (wordMatrixList M w))) ∧
    Real.log
      (RowMass (Matrix.vecMul y (wordMatrixList M w)) /
        RowMass (Matrix.vecMul x (wordMatrixList M w))) ≤ A := by
  let W := wordMatrixList M w
  let X := RowMass (Matrix.vecMul x W)
  let Y := RowMass (Matrix.vecMul y W)
  have hW : ∀ i j, 0 ≤ W i j :=
    riskCont_wordMatrix_nonneg M hM w
  have hlow' : Real.exp B * X ≤ Y := by
    have h := riskCont_mass_action_le W hW
      (fun i => Real.exp B * x i) y 1
      (by intro i; simpa using (hcoords i).1)
    change RowMass (Matrix.vecMul (Real.exp B • x) W) ≤
      1 * RowMass (Matrix.vecMul y W) at h
    rw [Matrix.smul_vecMul, one_mul] at h
    simpa [X, Y, RowMass, Finset.mul_sum] using h
  have hhi : Y ≤ Real.exp A * X := by
    have h := riskCont_mass_action_le W hW y x (Real.exp A)
      (fun i => (hcoords i).2)
    exact h
  have hYpos : 0 < Y :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos B) hpos) hlow'
  have hratioLow : Real.exp B ≤ Y / X :=
    (le_div_iff₀ hpos).mpr hlow'
  have hratioHi : Y / X ≤ Real.exp A :=
    (div_le_iff₀ hpos).mpr hhi
  constructor
  · have h := Real.log_le_log (Real.exp_pos B) hratioLow
    simpa only [Real.log_exp] using h
  · have h := Real.log_le_log (div_pos hYpos hpos) hratioHi
    simpa only [Real.log_exp] using h



/-- A fixed positive-support stratum has projective control of every
surviving word action. The common factor is the ratio of initial
row masses, and the multiplicative error is bounded by the Hilbert
distance. Bienvenu–Cifuentes–Gimbert (2026), Lemma 24. -/
theorem riskCont_mass_ratio {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y)
    (w : List (Fin q))
    (hxw : 0 < RowMass (Matrix.vecMul x (wordMatrixList M w))) :
    let c := RowMass y / RowMass x
    let D := HilbertDist F y x
    c * Real.exp (-D) ≤
      RowMass (Matrix.vecMul y (wordMatrixList M w)) /
        RowMass (Matrix.vecMul x (wordMatrixList M w)) ∧
    RowMass (Matrix.vecMul y (wordMatrixList M w)) /
      RowMass (Matrix.vecMul x (wordMatrixList M w)) ≤
        c * Real.exp D := by
  classical
  obtain ⟨A, B, hD, hcoords⟩ :=
    riskCont_log_extrema F hF x y hx hy
  let c : ℝ := RowMass y / RowMass x
  let D : ℝ := HilbertDist F y x
  let R : ℝ :=
    RowMass (Matrix.vecMul y (wordMatrixList M w)) /
      RowMass (Matrix.vecMul x (wordMatrixList M w))
  have hxp : 0 < RowMass x :=
    riskCont_support_nonempty_mass_pos F hF x hx
  have hyp : 0 < RowMass y :=
    riskCont_support_nonempty_mass_pos F hF y hy
  have hcpos : 0 < c := div_pos hyp hxp
  have hyy : NonnegRow (Matrix.vecMul y (wordMatrixList M w)) :=
    riskCont_action_nonneg M hM y (riskCont_nonneg hy) w
  have hsame := (riskCont_same_support M hM F x y hx hy w).2
  have hyw : 0 < RowMass (Matrix.vecMul y (wordMatrixList M w)) := by
    have hn : RowMass (Matrix.vecMul y (wordMatrixList M w)) ≠ 0 := by
      intro hz
      have hz' := hsame.mp hz
      exact (ne_of_gt hxw) hz'
    exact lt_of_le_of_ne (riskCont_mass_nonneg _ hyy) hn.symm
  have hRpos : 0 < R := div_pos hyw hxw
  have hword := riskCont_mass_log_bounds M hM x y A B hcoords w hxw
  have hroot :
      B ≤ Real.log c ∧ Real.log c ≤ A := by
    have he := riskCont_mass_log_bounds M hM x y A B hcoords
      [] (by simpa [wordMatrixList] using hxp)
    simpa only [wordMatrixList, List.map_nil, List.prod_nil,
      Matrix.vecMul_one, c] using he
  have hlow : Real.log c - D ≤ Real.log R := by
    change Real.log c - HilbertDist F y x ≤ Real.log R
    rw [hD]
    dsimp [R]
    linarith [hroot.2, hword.1]
  have hhigh : Real.log R ≤ Real.log c + D := by
    change Real.log R ≤ Real.log c + HilbertDist F y x
    rw [hD]
    dsimp [R]
    linarith [hroot.1, hword.2]
  constructor
  · calc
      c * Real.exp (-D) = Real.exp (Real.log c - D) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hcpos]
      _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr hlow
      _ = R := Real.exp_log hRpos
  · calc
      R = Real.exp (Real.log R) := (Real.exp_log hRpos).symm
      _ ≤ Real.exp (Real.log c + D) := Real.exp_le_exp.mpr hhigh
      _ = c * Real.exp D := by rw [Real.exp_add, Real.exp_log hcpos]



private theorem riskCont_action_snoc {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) :
    Matrix.vecMul (Matrix.vecMul u (wordMatrixList M w)) (M a) =
      Matrix.vecMul u (wordMatrixList M (w ++ [a])) := by
  have hw : wordMatrixList M (w ++ [a]) =
      wordMatrixList M w * M a := by
    simp [wordMatrixList, List.map_append, List.prod_append]
  rw [hw, Matrix.vecMul_vecMul]

private theorem riskCont_mass_log_difference {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y)
    (A B : ℝ)
    (hcoords : ∀ i, Real.exp B * x i ≤ y i ∧
      y i ≤ Real.exp A * x i)
    (w : List (Fin q))
    (hxw : 0 < RowMass (Matrix.vecMul x (wordMatrixList M w))) :
    B ≤ Real.log (RowMass (Matrix.vecMul y (wordMatrixList M w))) -
        Real.log (RowMass (Matrix.vecMul x (wordMatrixList M w))) ∧
    Real.log (RowMass (Matrix.vecMul y (wordMatrixList M w))) -
        Real.log (RowMass (Matrix.vecMul x (wordMatrixList M w))) ≤ A := by
  have hb := riskCont_mass_log_bounds M hM x y A B hcoords w hxw
  have hyy : NonnegRow (Matrix.vecMul y (wordMatrixList M w)) :=
    riskCont_action_nonneg M hM y (riskCont_nonneg hy) w
  have hzero := (riskCont_same_support M hM F x y hx hy w).2
  have hyw : 0 < RowMass (Matrix.vecMul y (wordMatrixList M w)) := by
    have hn : RowMass (Matrix.vecMul y (wordMatrixList M w)) ≠ 0 :=
      fun hz => (ne_of_gt hxw) (hzero.mp hz)
    exact lt_of_le_of_ne (riskCont_mass_nonneg _ hyy) hn.symm
  rw [Real.log_div hyw.ne' hxw.ne'] at hb
  exact hb

private noncomputable def riskCont_logGap {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) : ℝ :=
  Real.log (RowMass u) -
    (q : ℝ)⁻¹ * ∑ a : Fin q,
      Real.log (RowMass (Matrix.vecMul u (M a)))

private theorem riskCont_min_lipschitz (A B D : ℝ)
    (hD : 0 ≤ D)
    (hAB : A - B ≤ D) (hBA : B - A ≤ D) :
    |min 1 A - min 1 B| ≤ D := by
  have hab : min 1 A ≤ min 1 B + D := by
    rcases le_total 1 B with hb | hb
    · rw [min_eq_left hb]
      exact (min_le_left (1 : ℝ) A).trans (le_add_of_nonneg_right hD)
    · rw [min_eq_right hb]
      exact (min_le_right (1 : ℝ) A).trans (by linarith)
  have hba : min 1 B ≤ min 1 A + D := by
    rcases le_total 1 A with ha | ha
    · rw [min_eq_left ha]
      exact (min_le_left (1 : ℝ) B).trans (le_add_of_nonneg_right hD)
    · rw [min_eq_right ha]
      exact (min_le_right (1 : ℝ) B).trans (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem riskCont_gap_diff_bound {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y)
    (A B : ℝ)
    (hcoords : ∀ i, Real.exp B * x i ≤ y i ∧
      y i ≤ Real.exp A * x i)
    (w : List (Fin q))
    (hxw : 0 < RowMass (Matrix.vecMul x (wordMatrixList M w)))
    (hchildren : ∀ a : Fin q,
      0 < RowMass
        (Matrix.vecMul x (wordMatrixList M (w ++ [a])))) :
    -(A - B) ≤
      riskCont_logGap M (Matrix.vecMul y (wordMatrixList M w)) -
        riskCont_logGap M (Matrix.vecMul x (wordMatrixList M w)) ∧
    riskCont_logGap M (Matrix.vecMul y (wordMatrixList M w)) -
      riskCont_logGap M (Matrix.vecMul x (wordMatrixList M w)) ≤ A - B := by
  let ux : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
  let uy : Fin m → ℝ := Matrix.vecMul y (wordMatrixList M w)
  let p : ℝ := Real.log (RowMass uy) - Real.log (RowMass ux)
  let t : Fin q → ℝ := fun a =>
    Real.log (RowMass (Matrix.vecMul uy (M a))) -
      Real.log (RowMass (Matrix.vecMul ux (M a)))
  have hp : B ≤ p ∧ p ≤ A :=
    riskCont_mass_log_difference M hM F x y hx hy A B hcoords w hxw
  have ht (a : Fin q) : B ≤ t a ∧ t a ≤ A := by
    have hh := riskCont_mass_log_difference M hM F x y hx hy
      A B hcoords (w ++ [a]) (hchildren a)
    simpa only [t, ux, uy, riskCont_action_snoc] using hh
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqR.ne'
  have hsLow : (q : ℝ) * B ≤ ∑ a : Fin q, t a := by
    calc
      (q : ℝ) * B = ∑ _a : Fin q, B := by simp [nsmul_eq_mul]
      _ ≤ ∑ a : Fin q, t a :=
        Finset.sum_le_sum (fun a _ => (ht a).1)
  have hsHigh : (∑ a : Fin q, t a) ≤ (q : ℝ) * A := by
    calc
      (∑ a : Fin q, t a) ≤ ∑ _a : Fin q, A :=
        Finset.sum_le_sum (fun a _ => (ht a).2)
      _ = (q : ℝ) * A := by simp [nsmul_eq_mul]
  have havgLow : B ≤ (q : ℝ)⁻¹ * ∑ a : Fin q, t a := by
    have hh := mul_le_mul_of_nonneg_left hsLow (inv_nonneg.mpr hqR.le)
    rw [← mul_assoc, inv_mul_cancel₀ hqne, one_mul] at hh
    exact hh
  have havgHigh : ((q : ℝ)⁻¹ * ∑ a : Fin q, t a) ≤ A := by
    have hh := mul_le_mul_of_nonneg_left hsHigh (inv_nonneg.mpr hqR.le)
    rw [← mul_assoc, inv_mul_cancel₀ hqne, one_mul] at hh
    exact hh
  have heq :
      riskCont_logGap M uy - riskCont_logGap M ux =
        p - (q : ℝ)⁻¹ * ∑ a : Fin q, t a := by
    dsimp [riskCont_logGap, p, t]
    rw [Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact ⟨by linarith [hp.1, havgHigh],
    by linarith [hp.2, havgLow]⟩



/-- Positive rescaling preserves risk, while the risk after a fixed
word varies by at most twice the input Hilbert distance on an
exact positive-support stratum.
Bienvenu–Cifuentes–Gimbert (2026), Lemma 24. -/
theorem riskCont_risk_lipschitz {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y)
    (w : List (Fin q)) :
    (∀ (u : Fin m → ℝ) (t : ℝ), 0 < t →
      wordRisk M (t • u) = wordRisk M u) ∧
    |wordRisk M (Matrix.vecMul y (wordMatrixList M w)) -
      wordRisk M (Matrix.vecMul x (wordMatrixList M w))| ≤
        2 * HilbertDist F y x := by
  refine ⟨fun u t ht => wordRisk_smul hq M u t ht, ?_⟩
  classical
  let ux : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
  let uy : Fin m → ℝ := Matrix.vecMul y (wordMatrixList M w)
  have hux : NonnegRow ux :=
    riskCont_action_nonneg M hM x (riskCont_nonneg hx) w
  have huy : NonnegRow uy :=
    riskCont_action_nonneg M hM y (riskCont_nonneg hy) w
  have hsame := (riskCont_same_support M hM F x y hx hy w).2
  change |wordRisk M uy - wordRisk M ux| ≤ 2 * HilbertDist F y x
  have hchild (a : Fin q) :
      (RowMass (Matrix.vecMul uy (M a)) = 0 ↔
        RowMass (Matrix.vecMul ux (M a)) = 0) := by
    have hh :=
      (riskCont_same_support M hM F x y hx hy (w ++ [a])).2
    simpa only [ux, uy, riskCont_action_snoc] using hh
  have hDpos : 0 ≤ HilbertDist F y x := hilbert_nonneg F hF y x
  by_cases hxzero : RowMass ux = 0
  · have hyzero : RowMass uy = 0 := hsame.mpr hxzero
    simp only [wordRisk, if_pos hxzero, if_pos hyzero, sub_self,
      abs_zero]
    linarith
  have hxpos : 0 < RowMass ux :=
    lt_of_le_of_ne (riskCont_mass_nonneg ux hux) (Ne.symm hxzero)
  have hyzero : RowMass uy ≠ 0 :=
    fun hz => hxzero (hsame.mp hz)
  by_cases hdead : ∃ a : Fin q,
      RowMass (Matrix.vecMul ux (M a)) = 0
  · obtain ⟨a, ha⟩ := hdead
    have hdeadY : ∃ a : Fin q,
        RowMass (Matrix.vecMul uy (M a)) = 0 :=
      ⟨a, (hchild a).mpr ha⟩
    simp only [wordRisk, if_neg hxzero, if_neg hyzero,
      if_pos (⟨a, ha⟩ : ∃ a : Fin q, RowMass (Matrix.vecMul ux (M a)) = 0),
      if_pos hdeadY, sub_self, abs_zero]
    linarith
  have hdeadY : ¬ ∃ a : Fin q,
      RowMass (Matrix.vecMul uy (M a)) = 0 := by
    rintro ⟨a, ha⟩
    exact hdead ⟨a, (hchild a).mp ha⟩
  have hchildren : ∀ a : Fin q,
      0 < RowMass (Matrix.vecMul x
        (wordMatrixList M (w ++ [a]))) := by
    intro a
    have hnn : NonnegRow
        (Matrix.vecMul x (wordMatrixList M (w ++ [a]))) :=
      riskCont_action_nonneg M hM x (riskCont_nonneg hx) (w ++ [a])
    have hn : RowMass (Matrix.vecMul x
        (wordMatrixList M (w ++ [a]))) ≠ 0 := by
      intro hz
      have hrel := congrArg RowMass (riskCont_action_snoc M x w a)
      exact hdead ⟨a, hrel.trans hz⟩
    exact lt_of_le_of_ne (riskCont_mass_nonneg _ hnn) hn.symm
  obtain ⟨A, B, hDist, hcoords⟩ :=
    riskCont_log_extrema F hF x y hx hy
  have hgap :=
    riskCont_gap_diff_bound hq M hM F x y hx hy
      A B hcoords w hxpos hchildren
  have hD : 0 ≤ A - B := by
    rw [← hDist]
    exact hDpos
  have hmin :
      |min 1 (riskCont_logGap M uy) -
        min 1 (riskCont_logGap M ux)| ≤ A - B :=
    riskCont_min_lipschitz _ _ (A - B) hD hgap.2
      (by linarith [hgap.1])
  have hriskX : wordRisk M ux = min 1 (riskCont_logGap M ux) := by
    simp only [wordRisk, if_neg hxzero, if_neg hdead]
    rfl
  have hriskY : wordRisk M uy = min 1 (riskCont_logGap M uy) := by
    simp only [wordRisk, if_neg hyzero, if_neg hdeadY]
    rfl
  rw [hriskY, hriskX]
  calc
    |min 1 (riskCont_logGap M uy) -
      min 1 (riskCont_logGap M ux)| ≤ A - B := hmin
    _ = HilbertDist F y x := hDist.symm
    _ ≤ 2 * HilbertDist F y x := by linarith

/-- A strict lower risk threshold is preserved in an explicit
Hilbert neighbourhood of the original row. The radius is half
the available risk margin.
Bienvenu–Cifuentes–Gimbert (2026), Lemma 24. -/
theorem riskCont_risk_continuity {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (x : Fin m → ℝ) (hx : HasPosSupport F x)
    (w : List (Fin q)) (d : ℝ)
    (hd : d < wordRisk M
      (Matrix.vecMul x (wordMatrixList M w))) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Fin m → ℝ, HasPosSupport F y →
        HilbertDist F y x < ε →
          d < wordRisk M
            (Matrix.vecMul y (wordMatrixList M w)) := by
  let R : ℝ := wordRisk M (Matrix.vecMul x (wordMatrixList M w))
  let ε : ℝ := (R - d) / 2
  have hε : 0 < ε := by
    dsimp [ε, R]
    linarith
  refine ⟨ε, hε, ?_⟩
  intro y hy hclose
  have hlip :=
    (riskCont_risk_lipschitz hq M hM F hF x y hx hy w).2
  have hbelow :
      -(2 * HilbertDist F y x) ≤
        wordRisk M (Matrix.vecMul y (wordMatrixList M w)) -
          wordRisk M (Matrix.vecMul x (wordMatrixList M w)) :=
    (abs_le.mp hlip).1
  dsimp [ε, R] at hclose
  linarith

end Agafonov

#print axioms Agafonov.riskCont_same_support
#print axioms Agafonov.riskCont_mass_ratio
#print axioms Agafonov.riskCont_risk_lipschitz
#print axioms Agafonov.riskCont_risk_continuity
