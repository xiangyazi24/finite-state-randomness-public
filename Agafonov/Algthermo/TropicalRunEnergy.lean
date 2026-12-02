import Agafonov.Algthermo.AutomatonEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Finite max-plus run energies

The tropical energy of a complete automaton is an attained maximum.
Restricting a run to two consecutive subwords gives subadditivity;
bounding each individual edge gives linear growth.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical

noncomputable section

namespace WeightedEdges

/-- The additive weight of a state sequence on a word. -/
def tropicalRunWeight {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length + 1) → Fin d) : ℝ :=
  ∑ i : Fin w.length, (M.weight (q i.castSucc) (w.get i) (q i.succ)).getD 0

/-- The finite set of legal run weights on the specified word. -/
def tropicalWeights {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : Set ℝ :=
  M.tropicalRunWeight w ''
    ((Finset.univ.filter fun q : Fin (w.length + 1) → Fin d =>
      M.Legal w q ∧ True) : Set (Fin (w.length + 1) → Fin d))

theorem mem_tropicalWeights {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (a : ℝ) :
    a ∈ M.tropicalWeights w ↔
      ∃ q, M.Legal w q ∧ M.tropicalRunWeight w q = a := by
  simp [tropicalWeights]

theorem tropicalWeights_finite {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : (M.tropicalWeights w).Finite := by
  unfold tropicalWeights
  exact (Finset.finite_toSet _).image _

theorem tropicalWeights_nonempty {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) :
    (M.tropicalWeights w).Nonempty := by
  obtain ⟨q, hq⟩ := hM w
  exact ⟨M.tropicalRunWeight w q,
    (M.mem_tropicalWeights w _).2 ⟨q, hq, rfl⟩⟩

/-- The empty-word convention agrees with the maximum over legal
zero-edge runs, because completeness also supplies an empty-word run. -/
theorem tropicalEnergy_eq_sup {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) :
    M.energy .tropical w = sSup (M.tropicalWeights w) := by
  cases w with
  | nil =>
      change 0 = sSup (M.tropicalWeights [])
      obtain ⟨q, hq⟩ := hM []
      have hzero : (0 : ℝ) ∈ M.tropicalWeights [] :=
        (M.mem_tropicalWeights [] 0).2 ⟨q, hq, by simp [tropicalRunWeight]⟩
      apply le_antisymm
      · exact le_csSup (M.tropicalWeights_finite []).bddAbove hzero
      · apply csSup_le (M.tropicalWeights_nonempty hM [])
        intro a ha
        obtain ⟨p, _, rfl⟩ := (M.mem_tropicalWeights [] a).1 ha
        simp [tropicalRunWeight]
  | cons a w =>
      change M.runSize .tropical (a :: w) (fun _ => True) =
        sSup (M.tropicalWeights (a :: w))
      unfold WeightedEdges.runSize
      apply congrArg (sSup : Set ℝ → ℝ)
      ext t
      simp [tropicalWeights, tropicalRunWeight]

/-- Every legal run has weight at most the full tropical energy. -/
theorem tropicalRunWeight_le_energy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b))
    (q : Fin (w.length + 1) → Fin d) (hq : M.Legal w q) :
    M.tropicalRunWeight w q ≤ M.energy .tropical w := by
  rw [M.tropicalEnergy_eq_sup hM]
  exact le_csSup (M.tropicalWeights_finite w).bddAbove
    ((M.mem_tropicalWeights w _).2 ⟨q, hq, rfl⟩)

/-- An actual legal run realizes the maximum, without any choice of
designated initial or final state. -/
theorem exists_tropicalMaximizer {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) :
    ∃ q, M.Legal w q ∧ M.tropicalRunWeight w q = M.energy .tropical w := by
  apply (M.mem_tropicalWeights w _).1
  rw [M.tropicalEnergy_eq_sup hM]
  exact (M.tropicalWeights_nonempty hM w).csSup_mem
    (M.tropicalWeights_finite w)

/-- A single finite bound controls the absolute weight of every
transition, including the zero default at absent edges. -/
theorem exists_tropicalEdgeBound {b d : ℕ} (M : WeightedEdges b d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i a j, |(M.weight i a j).getD 0| ≤ C := by
  let f : Fin d × Fin b × Fin d → ℝ :=
    fun z => |(M.weight z.1 z.2.1 z.2.2).getD 0|
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro i a j
  exact (hC (Set.mem_range_self (i, a, j))).trans (le_max_left _ _)

/-- The absolute run weight is at most the common edge bound
times the number of letters. -/
theorem tropicalRunWeight_bound {b d : ℕ} (M : WeightedEdges b d)
    (C : ℝ) (hC : ∀ i a j, |(M.weight i a j).getD 0| ≤ C)
    (w : List (Fin b)) (q : Fin (w.length + 1) → Fin d) :
    |M.tropicalRunWeight w q| ≤ C * (w.length : ℝ) := by
  unfold tropicalRunWeight
  calc
    _ ≤ ∑ i : Fin w.length,
        |(M.weight (q i.castSucc) (w.get i) (q i.succ)).getD 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin w.length, C := by
      apply Finset.sum_le_sum
      intro i _
      exact hC _ _ _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Linear growth of the complete automaton energy. -/
theorem tropicalEnergy_linear {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) :
    ∃ C : ℝ, ∀ w, |M.energy .tropical w| ≤ C * (w.length : ℝ) := by
  obtain ⟨C, _, hC⟩ := M.exists_tropicalEdgeBound
  refine ⟨C, ?_⟩
  intro w
  obtain ⟨q, _, hq⟩ := M.exists_tropicalMaximizer hM w
  rw [← hq]
  exact M.tropicalRunWeight_bound C hC w q

private def leftRun {b d : ℕ} {u v : List (Fin b)}
    (q : Fin ((u ++ v).length + 1) → Fin d) :
    Fin (u.length + 1) → Fin d :=
  fun i => q ⟨i.val, by
    have hi := i.isLt
    rw [List.length_append]
    omega⟩

private def rightRun {b d : ℕ} {u v : List (Fin b)}
    (q : Fin ((u ++ v).length + 1) → Fin d) :
    Fin (v.length + 1) → Fin d :=
  fun i => q ⟨u.length + i.val, by
    have hi := i.isLt
    rw [List.length_append]
    omega⟩

private def leftLetter {α : Type*} (u v : List α) (i : Fin u.length) :
    Fin (u ++ v).length :=
  ⟨i.val, by
    have hi := i.isLt
    rw [List.length_append]
    omega⟩

private def rightLetter {α : Type*} (u v : List α) (i : Fin v.length) :
    Fin (u ++ v).length :=
  ⟨u.length + i.val, by
    have hi := i.isLt
    rw [List.length_append]
    omega⟩

private theorem leftLetter_get {α : Type*} (u v : List α) (i : Fin u.length) :
    (u ++ v).get (leftLetter u v i) = u.get i := by
  change (u ++ v)[i.val]'(by
    have hi := i.isLt
    rw [List.length_append]
    omega) = u[i.val]
  exact List.getElem_append_left i.isLt

private theorem rightLetter_get {α : Type*} (u v : List α) (i : Fin v.length) :
    (u ++ v).get (rightLetter u v i) = v.get i := by
  change (u ++ v)[u.length + i.val]'(by
    have hi := i.isLt
    rw [List.length_append]
    omega) = v[i.val]
  simpa only [Nat.add_comm] using (List.getElem_append_right' u i.isLt).symm

private theorem leftRun_legal {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) (q : Fin ((u ++ v).length + 1) → Fin d)
    (hq : M.Legal (u ++ v) q) :
    M.Legal u (leftRun (u := u) (v := v) q) := by
  intro i
  have h := hq (leftLetter u v i)
  rw [leftLetter_get] at h
  exact h

private theorem rightRun_legal {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) (q : Fin ((u ++ v).length + 1) → Fin d)
    (hq : M.Legal (u ++ v) q) :
    M.Legal v (rightRun (u := u) (v := v) q) := by
  intro i
  have h := hq (rightLetter u v i)
  rw [rightLetter_get] at h
  exact h

/-- The weight of a concatenated run is the sum of the weights
of its restrictions; the common endpoint contributes no edge. -/
private theorem tropicalRunWeight_split {b d : ℕ} (M : WeightedEdges b d)
    (u v : List (Fin b)) (q : Fin ((u ++ v).length + 1) → Fin d) :
    M.tropicalRunWeight (u ++ v) q =
      M.tropicalRunWeight u (leftRun (u := u) (v := v) q) +
      M.tropicalRunWeight v (rightRun (u := u) (v := v) q) := by
  let f : Fin (u ++ v).length → ℝ := fun i =>
    (M.weight (q i.castSucc) ((u ++ v).get i) (q i.succ)).getD 0
  let e : Fin (u.length + v.length) ≃ Fin (u ++ v).length :=
    finCongr List.length_append.symm
  have hleft (i : Fin u.length) :
      e (i.castAdd v.length) = leftLetter u v i := by
    apply Fin.ext
    rfl
  have hright (i : Fin v.length) :
      e (Fin.natAdd u.length i) = rightLetter u v i := by
    apply Fin.ext
    rfl
  have hsleft :
      (∑ i : Fin u.length, f (e (i.castAdd v.length))) =
        M.tropicalRunWeight u (leftRun (u := u) (v := v) q) := by
    unfold tropicalRunWeight
    apply Finset.sum_congr rfl
    intro i _
    rw [hleft]
    change (M.weight (q (leftLetter u v i).castSucc)
      ((u ++ v).get (leftLetter u v i)) (q (leftLetter u v i).succ)).getD 0 = _
    rw [leftLetter_get]
    have hs : q (leftLetter u v i).castSucc =
        leftRun (u := u) (v := v) q i.castSucc := by
      unfold leftRun
      apply congrArg q
      apply Fin.ext
      rfl
    have ht : q (leftLetter u v i).succ =
        leftRun (u := u) (v := v) q i.succ := by
      unfold leftRun
      apply congrArg q
      apply Fin.ext
      rfl
    exact congrArg₂ (fun s t : Fin d => (M.weight s (u.get i) t).getD 0) hs ht
  have hsright :
      (∑ i : Fin v.length, f (e (Fin.natAdd u.length i))) =
        M.tropicalRunWeight v (rightRun (u := u) (v := v) q) := by
    unfold tropicalRunWeight
    apply Finset.sum_congr rfl
    intro i _
    rw [hright]
    change (M.weight (q (rightLetter u v i).castSucc)
      ((u ++ v).get (rightLetter u v i)) (q (rightLetter u v i).succ)).getD 0 = _
    rw [rightLetter_get]
    have hs : q (rightLetter u v i).castSucc =
        rightRun (u := u) (v := v) q i.castSucc := by
      unfold rightRun
      apply congrArg q
      apply Fin.ext
      rfl
    have ht : q (rightLetter u v i).succ =
        rightRun (u := u) (v := v) q i.succ := by
      unfold rightRun
      apply congrArg q
      apply Fin.ext
      change (u.length + i.val) + 1 = u.length + (i.val + 1)
      exact Nat.add_assoc u.length i.val 1
    exact congrArg₂ (fun s t : Fin d => (M.weight s (v.get i) t).getD 0) hs ht
  change (∑ i : Fin (u ++ v).length, f i) = _
  rw [← e.sum_comp f, Fin.sum_univ_add, hsleft, hsright]

/-- Every legal concatenated run has weight at most the sum of the
two unrestricted tropical maxima. -/
theorem tropicalEnergy_subadditive {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (u v : List (Fin b)) :
    M.energy .tropical (u ++ v) ≤
      M.energy .tropical u + M.energy .tropical v := by
  obtain ⟨q, hq, hmax⟩ := M.exists_tropicalMaximizer hM (u ++ v)
  rw [← hmax, tropicalRunWeight_split]
  exact add_le_add
    (M.tropicalRunWeight_le_energy hM u _ (leftRun_legal M u v q hq))
    (M.tropicalRunWeight_le_energy hM v _ (rightRun_legal M u v q hq))

/-- The exact tropical energy satisfies the frozen word-energy
hypotheses, including its empty-word normalization. -/
theorem tropical_isWordEnergy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) : IsWordEnergy (M.energy .tropical) :=
  ⟨rfl, M.tropicalEnergy_subadditive hM, M.tropicalEnergy_linear hM⟩

end WeightedEdges

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.WeightedEdges.mem_tropicalWeights
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWeights_finite
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWeights_nonempty
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalEnergy_eq_sup
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunWeight_le_energy
#print axioms Agafonov.Algthermo.WeightedEdges.exists_tropicalMaximizer
#print axioms Agafonov.Algthermo.WeightedEdges.exists_tropicalEdgeBound
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalRunWeight_bound
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalEnergy_linear
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalEnergy_subadditive
#print axioms Agafonov.Algthermo.WeightedEdges.tropical_isWordEnergy
