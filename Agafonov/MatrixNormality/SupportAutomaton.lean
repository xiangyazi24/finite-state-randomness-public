import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.HilbertProjectiveMetric
import Agafonov.RecurrentComponent
import Agafonov.Normality
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

/-!
# The support automaton and Case 0

Bienvenu, Cifuentes and Gimbert read supports of nonnegative rows with a
deterministic automaton on subsets of coordinates (arXiv 2604.12457,
18:35–19:19). This module defines it as a `Selector`, identifies its run with
the support of the row product, proves Lemma 23 for every finite automaton
(one word sends every state into a closed component), and proves
Proposition 28 (Case 0) in a strong form: if the only closed component
reachable from a singleton is the empty support, some word has zero matrix,
so every normal input eventually annihilates every row.
-/

namespace Agafonov

/-- The support automaton of a nonnegative matrix family, using positive
matrix entries as transitions. Bienvenu–Cifuentes–Gimbert, §3.3. -/
noncomputable def supportSelector {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    Selector (Fin q) (Finset (Fin m)) := by
  classical
  exact
    { step := fun E a => Finset.univ.filter (fun j => ∃ i ∈ E, 0 < M a i j)
      keep := fun _ => true
      start := ∅ }

/-- The set of coordinates with strictly positive row mass.
Bienvenu–Cifuentes–Gimbert, §3.3. -/
noncomputable def rowSupport {m : ℕ} (u : Fin m → ℝ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => 0 < u i)

/-- The list-word matrix obeys multiplication in input order.
Bienvenu–Cifuentes–Gimbert, §3.3. -/
private theorem supportWordMatrix_append {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u w : List (Fin q)) :
    wordMatrixList M (u ++ w) =
      wordMatrixList M u * wordMatrixList M w := by
  simp only [wordMatrixList, List.map_append, List.prod_append]

/-- Each list-word matrix has nonnegative entries when the letter
matrices do. Bienvenu–Cifuentes–Gimbert, §3.3. -/
private theorem supportWordMatrix_nonneg {q m : ℕ}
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

/-- A positive entry in a product of two nonnegative matrices is
witnessed by a positive intermediate coordinate.
Bienvenu–Cifuentes–Gimbert, §3.3. -/
private theorem supportMatrix_mul_pos_iff {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j)
    (i j : Fin m) :
    0 < (A * B) i j ↔
      ∃ k, 0 < A i k ∧ 0 < B k j := by
  change 0 < Matrix.vecMul (A i) B j ↔
    ∃ k, 0 < A i k ∧ 0 < B k j
  exact row_support_vecMul B (A i) hB (hA i) j

/-- Reading a list word in the support automaton is equivalent to
taking all positive columns of the corresponding word matrix from
some row of the initial support.
Bienvenu–Cifuentes–Gimbert, §3.3 (18:35–19:19). -/
theorem supportSelector_run {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (E : Finset (Fin m)) (w : List (Fin q)) :
    (supportSelector M).run E w =
      Finset.univ.filter
        (fun j => ∃ i ∈ E, 0 < wordMatrixList M w i j) := by
  classical
  induction w generalizing E with
  | nil =>
      change E = Finset.univ.filter
        (fun j => ∃ i ∈ E, 0 <
          (1 : Matrix (Fin m) (Fin m) ℝ) i j)
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨j, hj, by simp⟩
      · rintro ⟨i, hi, hp⟩
        have hij : i = j := by
          by_contra hne
          have hn :
              ¬ 0 < (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
            simp [hne]
          exact hn hp
        exact hij ▸ hi
  | cons a w ih =>
      change
        (supportSelector M).run ((supportSelector M).step E a) w =
          Finset.univ.filter
            (fun j => ∃ i ∈ E,
              0 < (M a * wordMatrixList M w) i j)
      rw [ih ((supportSelector M).step E a)]
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, hkj⟩
        have hk' : ∃ i ∈ E, 0 < M a i k := by
          change k ∈ Finset.univ.filter
            (fun t => ∃ i ∈ E, 0 < M a i t) at hk
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and]
            using hk
        obtain ⟨i, hi, hik⟩ := hk'
        exact ⟨i, hi,
          (supportMatrix_mul_pos_iff (M a) (wordMatrixList M w)
            (hM a) (supportWordMatrix_nonneg M hM w) i j).mpr
            ⟨k, hik, hkj⟩⟩
      · rintro ⟨i, hi, hij⟩
        obtain ⟨k, hik, hkj⟩ :=
          (supportMatrix_mul_pos_iff (M a) (wordMatrixList M w)
            (hM a) (supportWordMatrix_nonneg M hM w) i j).mp hij
        have hk : k ∈ (supportSelector M).step E a := by
          change k ∈ Finset.univ.filter
            (fun t => ∃ i ∈ E, 0 < M a i t)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, hi, hik⟩
        exact ⟨k, hk, hkj⟩

/-- The support run equals the support of the row multiplied by the
list-word matrix, including the empty support.
Bienvenu–Cifuentes–Gimbert, §3.3 (18:35–19:19). -/
theorem supportSelector_run_rowSupport {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i)
    (w : List (Fin q)) :
    (supportSelector M).run (rowSupport u) w =
      rowSupport (Matrix.vecMul u (wordMatrixList M w)) := by
  classical
  rw [supportSelector_run M hM (rowSupport u) w]
  apply Finset.ext
  intro j
  simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact
    (row_support_vecMul (wordMatrixList M w) u
      (supportWordMatrix_nonneg M hM w) hu j).symm

/-- Every state of a finite selector reaches a closed strongly connected
component. Bienvenu–Cifuentes–Gimbert, Lemma 23 (17:35–17:44). -/
theorem Selector.exists_closedState_of_finite
    {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : Selector α Q) (p : Q) :
    ∃ r, M.Reaches p r ∧ M.ClosedState r := by
  apply M.exists_closedState_of_cover
    (Finset.univ.toList : List Q) p
  intro r _
  simp

/-- One finite word drives all states of a finite selector into closed
components. Bienvenu–Cifuentes–Gimbert, Lemma 23 (17:35–17:44). -/
theorem Selector.exists_closed_word_of_finite
    {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : Selector α Q) :
    ∃ u : List α, ∀ p, M.ClosedState (M.run p u) := by
  obtain ⟨u, hu⟩ := M.exists_closed_word_of_list
    (M.exists_closedState_of_finite) (Finset.univ.toList : List Q)
  exact ⟨u, fun p => hu p (by simp)⟩

/-- In Case 0, a common closed-component word kills every singleton
support, so its nonnegative word matrix is identically zero.
Bienvenu–Cifuentes–Gimbert, Proposition 28 (22:19–22:24). -/
theorem caseZero_killing_word {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hnull : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E → E = ∅) :
    ∃ w : List (Fin q), wordMatrixList M w = 0 := by
  classical
  obtain ⟨w, hw⟩ := (supportSelector M).exists_closed_word_of_finite
  have hkill (i : Fin m) :
      (supportSelector M).run {i} w = ∅ :=
    hnull i _ ⟨w, rfl⟩ (hw {i})
  refine ⟨w, ?_⟩
  apply Matrix.ext
  intro i j
  change wordMatrixList M w i j = 0
  have hn : ¬ 0 < wordMatrixList M w i j := by
    intro hp
    have hj : j ∈ (supportSelector M).run {i} w := by
      rw [supportSelector_run M hM {i} w]
      simp [hp]
    rw [hkill i] at hj
    exact Finset.notMem_empty j hj
  exact le_antisymm (le_of_not_gt hn)
    (supportWordMatrix_nonneg M hM w i j)

/-- A normal stream contains the common killing word, after which
all row products vanish permanently. Normality is used only to
obtain one occurrence; the initial row need not be nonnegative.
Bienvenu–Cifuentes–Gimbert, Proposition 28 (22:19–22:24). -/
theorem caseZero_eventually_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hnull : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E → E = ∅)
    (x : ℕ → Fin q) (hx : IsNormal x) (v : Fin m → ℝ) :
    ∃ N, ∀ n, N ≤ n →
      Matrix.vecMul v (wordMatrixList M (prefixList x n)) = 0 := by
  obtain ⟨w, hw⟩ := caseZero_killing_word M hM hnull
  obtain ⟨i, hi⟩ := hx.block_occurs w
  refine ⟨i + w.length, ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpref :
      prefixList x ((i + w.length) + d) =
        (prefixList x i ++ w) ++
          prefixList (fun j => x (i + w.length + j)) d := by
    rw [prefix_add x (i + w.length) d,
      prefix_add x i w.length, hi]
  simp [hpref, supportWordMatrix_append, hw]

end Agafonov

#print axioms Agafonov.supportSelector_run
#print axioms Agafonov.supportSelector_run_rowSupport
#print axioms Agafonov.Selector.exists_closedState_of_finite
#print axioms Agafonov.Selector.exists_closed_word_of_finite
#print axioms Agafonov.caseZero_killing_word
#print axioms Agafonov.caseZero_eventually_zero
