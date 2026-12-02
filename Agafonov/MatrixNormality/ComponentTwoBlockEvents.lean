import Agafonov.MatrixNormality.ComponentStableRestriction
import Agafonov.MatrixNormality.WordProbBasics
import Agafonov.MatrixNormality.UniformWordConcentration
import Agafonov.MatrixNormality.CaseOneEndpoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two-block concentration and transfer through a source component

Bienvenu–Cifuentes–Gimbert (2026), Theorem 14 and Claim 10.
The two halves of a uniform word have uniform marginals. A source component
has upper-triangular action, so the second block is applied to the
post-first-block complement row; the four-event budget is (2m+2)δ.
-/

namespace Agafonov

open scoped BigOperators

/-- First half of an even-length word. Bienvenu–Cifuentes–Gimbert
(2026), Claim 10, two-block decomposition. -/
def coordFirstHalf {q N : ℕ}
    (z : Fin (N + N) → Fin q) : Fin N → Fin q :=
  fun i => z (Fin.castAdd N i)

/-- Second half of an even-length word. Bienvenu–Cifuentes–Gimbert
(2026), Claim 10, two-block decomposition. -/
def coordSecondHalf {q N : ℕ}
    (z : Fin (N + N) → Fin q) : Fin N → Fin q :=
  fun i => z (Fin.natAdd N i)

/-- The full-mass event used on each half of a word.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 14 and Claim 10. -/
def ComponentGoodNorm {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (δ : ℝ) (z : Fin N → Fin q) : Prop :=
  ∀ v : Fin m → ℝ, NonnegRow v →
    RowMass (Matrix.vecMul v (wordMatrix M z)) ≤
      δ⁻¹ * RowMass v

/-- Four simultaneous good events: first-block source contraction,
full-mass control in each half, and second-block complement Live decay.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10. -/
def ComponentFourGood {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m))
    (δ βC βD : ℝ) (z : Fin (N + N) → Fin q) : Prop :=
  ComponentGoodMass (coordRestrictFamily M C) βC
      (coordFirstHalf z) ∧
    ComponentGoodNorm M δ (coordFirstHalf z) ∧
    ComponentGoodNorm M δ (coordSecondHalf z) ∧
    ComponentGoodLive
      (coordRestrictFamily M (coordComplement C)) βD
      (coordSecondHalf z)

/-- Concatenation of function-coded words multiplies their matrices
in reading order. Bienvenu–Cifuentes–Gimbert (2026), Claim 10. -/
theorem coordWordMatrix_append {q m N K : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z₁ : Fin N → Fin q) (z₂ : Fin K → Fin q) :
    wordMatrix M (Fin.append z₁ z₂) =
      wordMatrix M z₁ * wordMatrix M z₂ := by
  rw [wordMatrix_eq_wordMatrixList M (Fin.append z₁ z₂),
    wordMatrix_eq_wordMatrixList M z₁,
    wordMatrix_eq_wordMatrixList M z₂,
    List.ofFn_fin_append]
  simp only [wordMatrixList, List.map_append, List.prod_append]

/-- A length-(N+N) product factors into its two half products.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10. -/
theorem coordWordMatrix_two_halves {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z : Fin (N + N) → Fin q) :
    wordMatrix M z =
      wordMatrix M (coordFirstHalf z) *
        wordMatrix M (coordSecondHalf z) := by
  have hz :
      Fin.append (coordFirstHalf z) (coordSecondHalf z) = z :=
    (Fin.appendEquiv N N).apply_symm_apply z
  calc
    wordMatrix M z =
        wordMatrix M (Fin.append (coordFirstHalf z) (coordSecondHalf z)) :=
      congrArg (wordMatrix M) hz.symm
    _ = wordMatrix M (coordFirstHalf z) *
          wordMatrix M (coordSecondHalf z) :=
      coordWordMatrix_append M (coordFirstHalf z) (coordSecondHalf z)

open scoped Classical in
private theorem coordHalf_count_left {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) :
    (Finset.univ.filter (fun z : Fin (N + N) → Fin q =>
        P (coordFirstHalf z))).card =
      (Finset.univ.filter P).card * q ^ N := by
  classical
  let e : {z : Fin (N + N) → Fin q // P (coordFirstHalf z)} ≃
      ({u : Fin N → Fin q // P u} × (Fin N → Fin q)) :=
    { toFun := fun z =>
        (⟨coordFirstHalf z.1, z.2⟩, coordSecondHalf z.1)
      invFun := fun uv =>
        ⟨Fin.append uv.1.1 uv.2, by
          change P (fun i => Fin.append uv.1.1 uv.2 (Fin.castAdd N i))
          have heq :
              (fun i : Fin N => Fin.append uv.1.1 uv.2
                (Fin.castAdd N i)) = uv.1.1 := by
            funext i
            exact Fin.append_left uv.1.1 uv.2 i
          rw [heq]
          exact uv.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change Fin.append (coordFirstHalf z.1) (coordSecondHalf z.1) = z.1
        exact (Fin.appendEquiv N N).apply_symm_apply z.1
      right_inv := by
        intro uv
        apply Prod.ext
        · apply Subtype.ext
          change coordFirstHalf (Fin.append uv.1.1 uv.2) = uv.1.1
          funext i
          exact Fin.append_left uv.1.1 uv.2 i
        · change coordSecondHalf (Fin.append uv.1.1 uv.2) = uv.2
          funext i
          exact Fin.append_right uv.1.1 uv.2 i }
  calc
    (Finset.univ.filter (fun z : Fin (N + N) → Fin q =>
        P (coordFirstHalf z))).card =
        Fintype.card {z : Fin (N + N) → Fin q //
          P (coordFirstHalf z)} := (Fintype.card_subtype _).symm
    _ = Fintype.card ({u : Fin N → Fin q // P u} ×
          (Fin N → Fin q)) := Fintype.card_congr e
    _ = (Finset.univ.filter P).card * q ^ N := by
      simp only [Fintype.card_prod, Fintype.card_subtype,
        Fintype.card_fun, Fintype.card_fin]

open scoped Classical in
private theorem coordHalf_count_right {q N : ℕ}
    (Q : (Fin N → Fin q) → Prop) :
    (Finset.univ.filter (fun z : Fin (N + N) → Fin q =>
        Q (coordSecondHalf z))).card =
      (Finset.univ.filter Q).card * q ^ N := by
  classical
  let e : {z : Fin (N + N) → Fin q // Q (coordSecondHalf z)} ≃
      ({u : Fin N → Fin q // Q u} × (Fin N → Fin q)) :=
    { toFun := fun z =>
        (⟨coordSecondHalf z.1, z.2⟩, coordFirstHalf z.1)
      invFun := fun uv =>
        ⟨Fin.append uv.2 uv.1.1, by
          change Q (fun i => Fin.append uv.2 uv.1.1 (Fin.natAdd N i))
          have heq :
              (fun i : Fin N => Fin.append uv.2 uv.1.1
                (Fin.natAdd N i)) = uv.1.1 := by
            funext i
            exact Fin.append_right uv.2 uv.1.1 i
          rw [heq]
          exact uv.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change Fin.append (coordFirstHalf z.1) (coordSecondHalf z.1) = z.1
        exact (Fin.appendEquiv N N).apply_symm_apply z.1
      right_inv := by
        intro uv
        apply Prod.ext
        · apply Subtype.ext
          change coordSecondHalf (Fin.append uv.2 uv.1.1) = uv.1.1
          funext i
          exact Fin.append_right uv.2 uv.1.1 i
        · change coordFirstHalf (Fin.append uv.2 uv.1.1) = uv.2
          funext i
          exact Fin.append_left uv.2 uv.1.1 i }
  calc
    (Finset.univ.filter (fun z : Fin (N + N) → Fin q =>
        Q (coordSecondHalf z))).card =
        Fintype.card {z : Fin (N + N) → Fin q //
          Q (coordSecondHalf z)} := (Fintype.card_subtype _).symm
    _ = Fintype.card ({u : Fin N → Fin q // Q u} ×
          (Fin N → Fin q)) := Fintype.card_congr e
    _ = (Finset.univ.filter Q).card * q ^ N := by
      simp only [Fintype.card_prod, Fintype.card_subtype,
        Fintype.card_fun, Fintype.card_fin]

/-- Both halves of a uniformly chosen even-length word have the
uniform length-N marginal. Bienvenu–Cifuentes–Gimbert (2026),
Claim 10, four-event probability calculation. -/
theorem coordWordProb_two_halves {q N : ℕ}
    (hq : 0 < q)
    (P Q : (Fin N → Fin q) → Prop) :
    wordProb (N + N) (fun z => P (coordFirstHalf z)) =
        wordProb N P ∧
      wordProb (N + N) (fun z => Q (coordSecondHalf z)) =
        wordProb N Q := by
  classical
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hPow : (q : ℝ) ^ N ≠ 0 := pow_ne_zero _ hqR
  have hlength : (q : ℝ) ^ (N + N) =
      (q : ℝ) ^ N * (q : ℝ) ^ N := pow_add _ _ _
  constructor
  · change
        ((Finset.univ.filter (fun z : Fin (N + N) → Fin q =>
          P (coordFirstHalf z))).card : ℝ) / (q : ℝ) ^ (N + N) =
        ((Finset.univ.filter P).card : ℝ) / (q : ℝ) ^ N
    rw [coordHalf_count_left P, Nat.cast_mul, Nat.cast_pow, hlength]
    field_simp [hPow]
  · change
        ((Finset.univ.filter (fun z : Fin (N + N) → Fin q =>
          Q (coordSecondHalf z))).card : ℝ) / (q : ℝ) ^ (N + N) =
        ((Finset.univ.filter Q).card : ℝ) / (q : ℝ) ^ N
    rw [coordHalf_count_right Q, Nat.cast_mul, Nat.cast_pow, hlength]
    field_simp [hPow]



private theorem coordEvent_list_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (w : List (Fin q)) (i j : Fin m) :
    0 ≤ wordMatrixList M w i j := by
  simpa only [wordMatrix_eq_wordMatrixList, List.ofFn_get] using
    (wordMatrix_nonneg M hM w.get i j)

private theorem coordEvent_vecMul_nonneg {m : ℕ}
    (v : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hv : NonnegRow v) (hW : ∀ i j, 0 ≤ W i j) :
    NonnegRow (Matrix.vecMul v W) := by
  intro j
  change 0 ≤ ∑ i : Fin m, v i * W i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hW i j))

private theorem coordEvent_basis_nonneg {m : ℕ} (i : Fin m) :
    NonnegRow (fun j : Fin m => if j = i then (1 : ℝ) else 0) := by
  intro j
  by_cases h : j = i <;> simp [h]

private theorem coordEvent_mass_supermartingale {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    IsWordSupermartingale
      (fun w => RowMass (Matrix.vecMul v (wordMatrixList M w))) := by
  intro w
  let u : Fin m → ℝ :=
    Matrix.vecMul v (wordMatrixList M w)
  have hu : NonnegRow u :=
    coordEvent_vecMul_nonneg v (wordMatrixList M w) hv
      (coordEvent_list_nonneg M hM w)
  have hsnoc (a : Fin q) :
      wordMatrixList M (w ++ [a]) =
        wordMatrixList M w * M a := by
    simp [wordMatrixList, List.map_append, List.prod_append]
  calc
    (∑ a : Fin q,
        RowMass (Matrix.vecMul v (wordMatrixList M (w ++ [a])))) =
        ∑ a : Fin q, RowMass (Matrix.vecMul u (M a)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hsnoc a, ← Matrix.vecMul_vecMul]
    _ ≤ (q : ℝ) * RowMass u := hsf u hu

private theorem coordEvent_mass_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (w : List (Fin q)) :
    0 ≤ RowMass (Matrix.vecMul v (wordMatrixList M w)) := by
  change 0 ≤ ∑ j : Fin m, Matrix.vecMul v (wordMatrixList M w) j
  exact Finset.sum_nonneg (fun j _ =>
    coordEvent_vecMul_nonneg v (wordMatrixList M w) hv
      (coordEvent_list_nonneg M hM w) j)

private theorem coordEvent_basis_mass {m : ℕ} (i : Fin m) :
    RowMass (fun j : Fin m => if j = i then (1 : ℝ) else 0) = 1 := by
  simp [RowMass]

private theorem coordEvent_basis_word_mass {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (z : Fin N → Fin q) :
    RowMass (Matrix.vecMul
        (fun j : Fin m => if j = i then 1 else 0)
        (wordMatrixList M (wordPrefix z N))) =
      ∑ j : Fin m, wordMatrix M z i j := by
  have hp : wordPrefix z N = List.ofFn z := by
    simp [wordPrefix]
  rw [hp, ← wordMatrix_eq_wordMatrixList]
  change (∑ j : Fin m,
    ∑ t : Fin m, (if t = i then (1 : ℝ) else 0) *
      wordMatrix M z t j) = ∑ j : Fin m, wordMatrix M z i j
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- A full length-N word satisfies the uniform nonnegative-row norm
bound with failure probability at most mδ. This is Theorem 14
applied to basis-row word supermartingales, then a finite union bound.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 14 and Claim 10. -/
theorem coordNorm_goodProbability {q m N : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (δ : ℝ) (hδ : 0 < δ) :
    1 - (m : ℝ) * δ ≤
      wordProb N (fun z => ComponentGoodNorm M δ z) := by
  have hden : (0 : ℝ) < δ⁻¹ := inv_pos.mpr hδ
  have hbasis (i : Fin m) :
      1 - δ ≤ wordProb N
        (fun z : Fin N → Fin q =>
          (∑ j : Fin m, wordMatrix M z i j) ≤ δ⁻¹) := by
    let e : Fin m → ℝ := fun j => if j = i then 1 else 0
    let D : List (Fin q) → ℝ :=
      fun w => RowMass (Matrix.vecMul e (wordMatrixList M w))
    have he : NonnegRow e := coordEvent_basis_nonneg i
    have hsmart : IsWordSupermartingale D :=
      coordEvent_mass_supermartingale M hM hsf e he
    have hnonneg : ∀ w, 0 ≤ D w :=
      coordEvent_mass_nonneg M hM e he
    have hnil : D [] = 1 := by
      change RowMass (Matrix.vecMul e (1 : Matrix (Fin m) (Fin m) ℝ)) = 1
      rw [Matrix.vecMul_one]
      simpa only [e] using coordEvent_basis_mass i
    have hr : (1 : ℝ) / δ⁻¹ = δ := by
      field_simp [hδ.ne']
    have hmax :
        wordProb N (fun z : Fin N → Fin q =>
          ∃ k ≤ N, δ⁻¹ ≤ D (wordPrefix z k)) ≤ δ := by
      have h := wordSupermartingale_maximal hq D hsmart hnonneg
        δ⁻¹ hden N
      rw [hnil, hr] at h
      exact h.trans (min_le_right _ _)
    have hbad :
        wordProb N (fun z : Fin N → Fin q =>
          ¬ ((∑ j : Fin m, wordMatrix M z i j) ≤ δ⁻¹)) ≤ δ := by
      calc
        wordProb N (fun z : Fin N → Fin q =>
          ¬ ((∑ j : Fin m, wordMatrix M z i j) ≤ δ⁻¹)) ≤
          wordProb N (fun z : Fin N → Fin q =>
            ∃ k ≤ N, δ⁻¹ ≤ D (wordPrefix z k)) := by
              apply wordProb_mono hq
              intro z hz
              refine ⟨N, le_rfl, ?_⟩
              change δ⁻¹ ≤ RowMass (Matrix.vecMul e
                (wordMatrixList M (wordPrefix z N)))
              rw [coordEvent_basis_word_mass M i z]
              exact le_of_lt (lt_of_not_ge hz)
        _ ≤ δ := hmax
    rw [wordProb_not hq] at hbad
    linarith
  have hAll :=
    caseOne_all_rows_of_basis_pos hq M hM N δ⁻¹ δ hden.le hbasis
  exact hAll.trans (wordProb_mono hq (by
    intro z hz
    exact hz))

/-- Four-event union bound with the corrected failure budget
(2m+2)δ. Only marginal uniformity is used; the four events need
not be independent. Bienvenu–Cifuentes–Gimbert (2026), Claim 10,
two-block argument and Theorem 14. -/
theorem coordFourEvents_probability {q m N : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m))
    (δ βC βD : ℝ) (hδ : 0 < δ)
    (hC : 1 - δ ≤ wordProb N
      (fun z => ComponentGoodMass
        (coordRestrictFamily M C) βC z))
    (hD : 1 - δ ≤ wordProb N
      (fun z => ComponentGoodLive
        (coordRestrictFamily M (coordComplement C)) βD z)) :
    1 - (2 * (m : ℝ) + 2) * δ ≤
      wordProb (N + N)
        (fun z => ComponentFourGood M C δ βC βD z) := by
  let P : (Fin (N + N) → Fin q) → Prop :=
    fun z => ComponentGoodMass (coordRestrictFamily M C) βC
      (coordFirstHalf z)
  let Q : (Fin (N + N) → Fin q) → Prop :=
    fun z => ComponentGoodNorm M δ (coordFirstHalf z)
  let R : (Fin (N + N) → Fin q) → Prop :=
    fun z => ComponentGoodNorm M δ (coordSecondHalf z)
  let S : (Fin (N + N) → Fin q) → Prop :=
    fun z => ComponentGoodLive
      (coordRestrictFamily M (coordComplement C)) βD
      (coordSecondHalf z)
  have hp : 1 - δ ≤ wordProb (N + N) P := by
    change 1 - δ ≤ wordProb (N + N)
      (fun z => ComponentGoodMass (coordRestrictFamily M C) βC
        (coordFirstHalf z))
    rw [(coordWordProb_two_halves hq
      (fun z => ComponentGoodMass (coordRestrictFamily M C) βC z)
      (fun _ => True)).1]
    exact hC
  have hnormFirst : 1 - (m : ℝ) * δ ≤ wordProb (N + N) Q := by
    change 1 - (m : ℝ) * δ ≤ wordProb (N + N)
      (fun z => ComponentGoodNorm M δ (coordFirstHalf z))
    rw [(coordWordProb_two_halves hq
      (fun z => ComponentGoodNorm M δ z) (fun _ => True)).1]
    exact coordNorm_goodProbability hq M hM hsf δ hδ
  have hr : 1 - (m : ℝ) * δ ≤ wordProb (N + N) R := by
    change 1 - (m : ℝ) * δ ≤ wordProb (N + N)
      (fun z => ComponentGoodNorm M δ (coordSecondHalf z))
    rw [(coordWordProb_two_halves hq
      (fun _ => True) (fun z => ComponentGoodNorm M δ z)).2]
    exact coordNorm_goodProbability hq M hM hsf δ hδ
  have hs : 1 - δ ≤ wordProb (N + N) S := by
    change 1 - δ ≤ wordProb (N + N)
      (fun z => ComponentGoodLive
        (coordRestrictFamily M (coordComplement C)) βD
        (coordSecondHalf z))
    rw [(coordWordProb_two_halves hq
      (fun _ => True)
      (fun z => ComponentGoodLive
        (coordRestrictFamily M (coordComplement C)) βD z)).2]
    exact hD
  have hpq :=
    wordProb_and_ge hq P Q δ ((m : ℝ) * δ) hp hnormFirst
  have hrs :=
    wordProb_and_ge hq R S ((m : ℝ) * δ) δ hr hs
  have hall :=
    wordProb_and_ge hq (fun z => P z ∧ Q z)
      (fun z => R z ∧ S z)
      (δ + (m : ℝ) * δ) ((m : ℝ) * δ + δ) hpq hrs
  calc
    1 - (2 * (m : ℝ) + 2) * δ =
        1 - ((δ + (m : ℝ) * δ) + ((m : ℝ) * δ + δ)) := by ring
    _ ≤ wordProb (N + N)
        (fun z => (P z ∧ Q z) ∧ (R z ∧ S z)) := hall
    _ ≤ wordProb (N + N)
        (fun z => ComponentFourGood M C δ βC βD z) := by
          apply wordProb_mono hq
          intro z hz
          exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩



private theorem coordEvent_restrict_extend {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    coordRestrictRow S (coordExtendRow S u) = u := by
  funext i
  change coordExtendRow S u (coordIndex S i) = u i
  have hi : coordIndex S i ∈ S := (S.orderIsoOfFin rfl i).2
  simp only [coordExtendRow, dif_pos hi]
  change u ((S.orderIsoOfFin rfl).symm
    ((S.orderIsoOfFin rfl) i)) = u i
  rw [OrderIso.symm_apply_apply]

private theorem coordEvent_cross_restrict {m : ℕ}
    (S : Finset (Fin m))
    (u : Fin (coordComplement S).card → ℝ) :
    coordRestrictRow S (coordExtendRow (coordComplement S) u) = 0 := by
  funext i
  change coordExtendRow (coordComplement S) u (coordIndex S i) = 0
  have hi : coordIndex S i ∉ coordComplement S := by
    have hiS : coordIndex S i ∈ S := (S.orderIsoOfFin rfl i).2
    simp [coordComplement, hiS]
  simp only [coordExtendRow, dif_neg hi]

private theorem coordEvent_other_restrict {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    coordRestrictRow (coordComplement S) (coordExtendRow S u) = 0 := by
  funext i
  change coordExtendRow S u (coordIndex (coordComplement S) i) = 0
  have hi : coordIndex (coordComplement S) i ∉ S :=
    (Finset.mem_sdiff.mp
      ((coordComplement S).orderIsoOfFin rfl i).2).2
  simp only [coordExtendRow, dif_neg hi]

private theorem coordEvent_extend_mass {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    RowMass (coordExtendRow S u) = RowMass u := by
  have h := coordRowMass_split S (coordExtendRow S u)
  rw [coordEvent_restrict_extend S u,
    coordEvent_other_restrict S u] at h
  simpa [RowMass] using h

private theorem coordEvent_mass_nonneg_row {m : ℕ}
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    0 ≤ RowMass u := by
  change 0 ≤ ∑ i : Fin m, u i
  exact Finset.sum_nonneg (fun i _ => hu i)

private theorem coordEvent_restrict_mass_le {m : ℕ}
    (S : Finset (Fin m)) (u : Fin m → ℝ)
    (hu : NonnegRow u) :
    RowMass (coordRestrictRow S u) ≤ RowMass u := by
  have hsplit := coordRowMass_split S u
  have hrest : 0 ≤
      RowMass (coordRestrictRow (coordComplement S) u) :=
    coordEvent_mass_nonneg_row _
      (coordRestrictRow_nonneg (coordComplement S) u hu)
  linarith

private theorem coordEvent_extend_complement_action {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m)) (hC : coordSourceClass M C)
    (u : Fin (coordComplement C).card → ℝ)
    (z : Fin N → Fin q) :
    Matrix.vecMul (coordExtendRow (coordComplement C) u)
      (wordMatrix M z) =
      coordExtendRow (coordComplement C)
        (Matrix.vecMul u
          (wordMatrix (coordRestrictFamily M (coordComplement C)) z)) := by
  let D := coordComplement C
  let v : Fin m → ℝ := coordExtendRow D u
  have hsrc : coordRestrictRow C v = 0 :=
    coordEvent_cross_restrict C u
  have hdst : coordRestrictRow D v = u :=
    coordEvent_restrict_extend D u
  have hact := coordSource_word_row_action M hM C hC v z
  have hCout :
      coordRestrictRow C (Matrix.vecMul v (wordMatrix M z)) = 0 := by
    rw [hact.1, hsrc]
    simp
  have hDout :
      coordRestrictRow D (Matrix.vecMul v (wordMatrix M z)) =
        Matrix.vecMul u (wordMatrix (coordRestrictFamily M D) z) := by
    change coordRestrictRow (coordComplement C)
        (Matrix.vecMul v (wordMatrix M z)) =
      Matrix.vecMul u
        (wordMatrix (coordRestrictFamily M (coordComplement C)) z)
    rw [hact.2, hsrc, hdst]
    simp
  have hsplit := coordRow_split C (Matrix.vecMul v (wordMatrix M z))
  rw [hCout, hDout] at hsplit
  have hzero : coordExtendRow C (0 : Fin C.card → ℝ) = 0 := by
    funext i
    by_cases hi : i ∈ C <;> simp [coordExtendRow, hi]
  rw [hzero, zero_add] at hsplit
  exact hsplit

private theorem coordEvent_exp_compare_left (βC βD : ℝ) (N : ℕ) :
    Real.exp (-βC * (N : ℝ)) ≤
      Real.exp (-(min βC βD) * (N : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right
    (min_le_left βC βD) (Nat.cast_nonneg N)
  linarith

private theorem coordEvent_exp_compare_right (βC βD : ℝ) (N : ℕ) :
    Real.exp (-βD * (N : ℝ)) ≤
      Real.exp (-(min βC βD) * (N : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right
    (min_le_right βC βD) (Nat.cast_nonneg N)
  linarith



/-- On the four-event intersection, the entire two-block image has
small Live capital compared with the initial mass. The D input for the
second block is the transferred D part of the post-first-block row,
not the original D input. No assumption that C does not leak is made.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, leaking transfer. -/
theorem coordLeak_twoBlock_mass_bound {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (δ βC βD : ℝ)
    (hδ : 0 < δ)
    (z : Fin (N + N) → Fin q)
    (hz : ComponentFourGood M C δ βC βD z) :
    ∀ v : Fin m → ℝ, NonnegRow v →
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
        (2 / δ) *
          Real.exp (-(min βC βD) * (N : ℝ)) *
          RowMass v := by
  intro v hv
  let D := coordComplement C
  let A := coordRestrictFamily M C
  let B := coordRestrictFamily M D
  let z₁ := coordFirstHalf z
  let z₂ := coordSecondHalf z
  let W₁ := wordMatrix M z₁
  let W₂ := wordMatrix M z₂
  let w : Fin m → ℝ := Matrix.vecMul v W₁
  let vC := coordRestrictRow C v
  let wC := coordRestrictRow C w
  let wD := coordRestrictRow D w
  let wCe := coordExtendRow C wC
  let wDe := coordExtendRow D wD
  let uC : Fin m → ℝ := Matrix.vecMul wCe W₂
  let uD : Fin m → ℝ := Matrix.vecMul wDe W₂
  let aC : ℝ := Real.exp (-βC * (N : ℝ))
  let aD : ℝ := Real.exp (-βD * (N : ℝ))
  let a : ℝ := Real.exp (-(min βC βD) * (N : ℝ))
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hvC : NonnegRow vC := coordRestrictRow_nonneg C v hv
  have hw : NonnegRow w :=
    coordEvent_vecMul_nonneg v W₁ hv
      (wordMatrix_nonneg M hM z₁)
  have hwC : NonnegRow wC := coordRestrictRow_nonneg C w hw
  have hwD : NonnegRow wD := coordRestrictRow_nonneg D w hw
  have hCe : NonnegRow wCe := coordExtendRow_nonneg C wC hwC
  have hDe : NonnegRow wDe := coordExtendRow_nonneg D wD hwD
  have huC : NonnegRow uC :=
    coordEvent_vecMul_nonneg wCe W₂ hCe
      (wordMatrix_nonneg M hM z₂)
  have huD : NonnegRow uD :=
    coordEvent_vecMul_nonneg wDe W₂ hDe
      (wordMatrix_nonneg M hM z₂)
  have hBC : NonnegRow
      (Matrix.vecMul wD (wordMatrix B z₂)) :=
    coordEvent_vecMul_nonneg wD (wordMatrix B z₂) hwD
      (wordMatrix_nonneg B (coordRestrictFamily_nonneg M hM D) z₂)
  have hActC :
      wC = Matrix.vecMul vC (wordMatrix A z₁) :=
    (coordSource_word_row_action M hM C hC v z₁).1
  have hCmass : RowMass wC ≤ aC * RowMass vC := by
    calc
      RowMass wC = RowMass (Matrix.vecMul vC (wordMatrix A z₁)) :=
        congrArg RowMass hActC
      _ ≤ aC * RowMass vC := hz.1 vC hvC
  have hMassV : 0 ≤ RowMass v := coordEvent_mass_nonneg_row v hv
  have hVCle : RowMass vC ≤ RowMass v :=
    coordEvent_restrict_mass_le C v hv
  have hWDle : RowMass wD ≤ δ⁻¹ * RowMass v := by
    calc
      RowMass wD ≤ RowMass w :=
        coordEvent_restrict_mass_le D w hw
      _ ≤ δ⁻¹ * RowMass v := hz.2.1 v hv
  have hUC : rowLive M uC ≤ δ⁻¹ * RowMass wC := by
    calc
      rowLive M uC ≤ RowMass uC := coordRowLive_le_mass M uC huC
      _ ≤ δ⁻¹ * RowMass wCe := hz.2.2.1 wCe hCe
      _ = δ⁻¹ * RowMass wC := by
        rw [coordEvent_extend_mass C wC]
  have hUD : rowLive M uD ≤ aD * RowMass wD := by
    have hDaction :
        uD = coordExtendRow D (Matrix.vecMul wD (wordMatrix B z₂)) :=
      coordEvent_extend_complement_action M hM C hC wD z₂
    calc
      rowLive M uD =
          rowLive M (coordExtendRow D
            (Matrix.vecMul wD (wordMatrix B z₂))) :=
        congrArg (rowLive M) hDaction
      _ ≤ rowLive B (Matrix.vecMul wD (wordMatrix B z₂)) :=
        coordLive_complement_le M hM C hC
          (Matrix.vecMul wD (wordMatrix B z₂)) hBC
      _ ≤ aD * rowLive B wD := hz.2.2.2 wD hwD
      _ ≤ aD * RowMass wD :=
        mul_le_mul_of_nonneg_left (coordRowLive_le_mass B wD hwD)
          (Real.exp_nonneg _)
  have hJoin : Matrix.vecMul v (wordMatrix M z) =
      fun i => uC i + uD i := by
    have hwSplit : w = wCe + wDe := coordRow_split C w
    calc
      Matrix.vecMul v (wordMatrix M z) =
          Matrix.vecMul w W₂ := by
        rw [coordWordMatrix_two_halves M z, ← Matrix.vecMul_vecMul]
      _ = Matrix.vecMul wCe W₂ + Matrix.vecMul wDe W₂ := by
        rw [hwSplit, Matrix.add_vecMul]
      _ = fun i => uC i + uD i := rfl
  have hCombined :
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
        δ⁻¹ * RowMass wC + aD * RowMass wD := by
    rw [hJoin]
    calc
      rowLive M (fun i => uC i + uD i) ≤
          rowLive M uC + rowLive M uD :=
        rowLive_subadditive M uC uD huC huD
      _ ≤ δ⁻¹ * RowMass wC + aD * RowMass wD :=
        add_le_add hUC hUD
  have hEleft : aC ≤ a :=
    coordEvent_exp_compare_left βC βD N
  have hEright : aD ≤ a :=
    coordEvent_exp_compare_right βC βD N
  have hCfinal : δ⁻¹ * RowMass wC ≤
      δ⁻¹ * a * RowMass v := by
    calc
      δ⁻¹ * RowMass wC ≤
          δ⁻¹ * (aC * RowMass vC) :=
        mul_le_mul_of_nonneg_left hCmass hδinv
      _ ≤ δ⁻¹ * (aC * RowMass v) := by
        apply mul_le_mul_of_nonneg_left _ hδinv
        exact mul_le_mul_of_nonneg_left hVCle (Real.exp_nonneg _)
      _ ≤ δ⁻¹ * (a * RowMass v) := by
        apply mul_le_mul_of_nonneg_left _ hδinv
        exact mul_le_mul_of_nonneg_right hEleft hMassV
      _ = δ⁻¹ * a * RowMass v := by ring
  have hDfinal : aD * RowMass wD ≤
      δ⁻¹ * a * RowMass v := by
    calc
      aD * RowMass wD ≤ aD * (δ⁻¹ * RowMass v) :=
        mul_le_mul_of_nonneg_left hWDle (Real.exp_nonneg _)
      _ ≤ a * (δ⁻¹ * RowMass v) :=
        mul_le_mul_of_nonneg_right hEright (mul_nonneg hδinv hMassV)
      _ = δ⁻¹ * a * RowMass v := by ring
  calc
    rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
        δ⁻¹ * RowMass wC + aD * RowMass wD := hCombined
    _ ≤ δ⁻¹ * a * RowMass v + δ⁻¹ * a * RowMass v :=
      add_le_add hCfinal hDfinal
    _ = (2 / δ) * a * RowMass v := by ring

/-- The uniform two-block mass-to-Live estimate transfers to a
Live-to-Live estimate by peeling the maximal stable subvector.
No additional positivity assumption on either exponential rate is
needed for this deterministic transfer.
Bienvenu–Cifuentes–Gimbert (2026), Claim 10, leaking case. -/
theorem coordLeak_twoBlock_live_bound {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (δ βC βD : ℝ)
    (hδ : 0 < δ)
    (z : Fin (N + N) → Fin q)
    (hz : ComponentFourGood M C δ βC βD z) :
    ∀ v : Fin m → ℝ, NonnegRow v →
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
        (2 / δ) *
          Real.exp (-(min βC βD) * (N : ℝ)) *
          rowLive M v := by
  have hc : 0 ≤ (2 / δ) *
      Real.exp (-(min βC βD) * (N : ℝ)) := by
    positivity
  exact (rowLive_goodWord_iff M hM _ hc z).mp
    (coordLeak_twoBlock_mass_bound M hM C hC
      δ βC βD hδ z hz)

end Agafonov

#print axioms Agafonov.coordWordMatrix_append
#print axioms Agafonov.coordWordMatrix_two_halves
#print axioms Agafonov.coordWordProb_two_halves
#print axioms Agafonov.coordNorm_goodProbability
#print axioms Agafonov.coordFourEvents_probability
#print axioms Agafonov.coordLeak_twoBlock_mass_bound
#print axioms Agafonov.coordLeak_twoBlock_live_bound
