import Agafonov.MatrixNormality.CaseOneEndpoint
import Agafonov.MatrixNormality.SupportBottomComponent

/-!
# A surviving row for Case 1

Bienvenu, Cifuentes and Gimbert, *Characterizing normality via automata
and random matrix products* (arXiv 2604.12457v1), Proposition 29, second
clause (p. 22, lines 33–36): in Case 1 some starting vector has a product
trajectory whose norm stays positive and tends to zero exponentially.

A nonnegative row whose support is a nonempty closed state of the support
automaton never dies: the support of its image under a word is the state
reached from that support, the empty support is absorbing, and a closed
state reaches back to itself from every state it reaches. The indicator
row of the closed support `F` given by Lemma 25 is such a row. Composed with
`caseOne_survivor_decay`, it gives the second clause of Proposition 29.
-/

namespace Agafonov

open scoped BigOperators

/-- A nonnegative row whose support is a nonempty closed state of the
support automaton keeps positive mass along every word. -/
theorem closedSupport_row_survives {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hclosed : (supportSelector M).ClosedState F)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (hsupp : rowSupport v = F)
    (w : List (Fin q)) :
    0 < ∑ j, Matrix.vecMul v (wordMatrixList M w) j := by
  classical
  have hrun := supportSelector_run_rowSupport M hM v hv w
  rw [hsupp] at hrun
  have hne : (supportSelector M).run F w ≠ ∅ := by
    intro hempty
    obtain ⟨u, hu⟩ := hclosed _ ⟨w, rfl⟩
    rw [hempty, supportSelector_run_empty] at hu
    rw [← hu] at hF
    exact Finset.not_nonempty_empty hF
  rw [hrun] at hne
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hjpos : 0 < Matrix.vecMul v (wordMatrixList M w) j := by
    simpa [rowSupport] using hj
  have hnonneg : ∀ k, 0 ≤ Matrix.vecMul v (wordMatrixList M w) k := by
    intro k
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hv i) (wordMatrixList_nonneg M hM w i k))
  exact lt_of_lt_of_le hjpos
    (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j))

/-- The indicator row of a nonempty closed support keeps positive mass along
every word. -/
theorem closedSupport_indicator_survives {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hclosed : (supportSelector M).ClosedState F) :
    (∀ i, 0 ≤ (fun i => if i ∈ F then (1 : ℝ) else 0) i) ∧
      ∀ w : List (Fin q), 0 < ∑ j,
        Matrix.vecMul (fun i => if i ∈ F then (1 : ℝ) else 0)
          (wordMatrixList M w) j := by
  classical
  have hv : ∀ i, 0 ≤ (fun i => if i ∈ F then (1 : ℝ) else 0) i := by
    intro i
    dsimp only
    split_ifs <;> norm_num
  have hsupp : rowSupport (fun i => if i ∈ F then (1 : ℝ) else 0) = F := by
    ext i
    simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  exact ⟨hv, fun w =>
    closedSupport_row_survives M hM F hF hclosed _ hv hsupp w⟩

/-- Proposition 29, second clause, of Bienvenu–Cifuentes–Gimbert: under the
Case 1 contraction event and a nonempty closed support `F`, some nonnegative
starting row keeps positive mass along every word and, along every normal
input, its mass decays exponentially. -/
theorem caseOne_exists_surviving_decaying_row {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsuperfair : ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
      ∑ a : Fin q, ∑ j, Matrix.vecMul v (M a) j ≤
        (q : ℝ) * ∑ j, v j)
    (α : ℝ) (hα : 0 < α)
    (hgood : ∀ η : ℝ, 0 < η → ∃ N : ℕ, 0 < N ∧
      1 - η ≤ wordProb N (fun w : Fin N → Fin q =>
        ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
          ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤
            Real.exp (-(α / 2) * (N : ℝ)) * ∑ i, v i))
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hclosed : (supportSelector M).ClosedState F) :
    ∃ vF : Fin m → ℝ, (∀ i, 0 ≤ vF i) ∧
      (∀ w : List (Fin q), 0 < ∑ j,
        Matrix.vecMul vF (wordMatrixList M w) j) ∧
      ∀ X : ℕ → Fin q, IsNormal X →
        ∃ C : ℝ, 0 < C ∧ ∀ n,
          ∑ j, Matrix.vecMul vF (wordMatrixList M (prefixList X n)) j ≤
            C * Real.exp (-(α / 4) * (n : ℝ)) := by
  obtain ⟨hv, hsurv⟩ := closedSupport_indicator_survives M hM F hF hclosed
  exact ⟨_, hv, hsurv, fun X hX =>
    caseOne_survivor_decay hq M hM hsuperfair α hα hgood _ hv hsurv X hX⟩

#print axioms Agafonov.closedSupport_row_survives
#print axioms Agafonov.closedSupport_indicator_survives
#print axioms Agafonov.caseOne_exists_surviving_decaying_row

end Agafonov
