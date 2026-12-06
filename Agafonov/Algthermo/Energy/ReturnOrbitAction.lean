module
public import Agafonov.Algthermo.Energy.BooleanStructure
public import Agafonov.Algthermo.Energy.ReturnCode
public import Agafonov.Algthermo.Energy.CompleteComponents
@[expose] public section

/-!
# The return action on column orbits

A concatenation of returns acts on the column clusters by a permutation.
The orbit in §4 of *Partition functions of finite-state energies and loss
of normality* is exactly the set of clusters reached by these actions.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped Classical

/-- Every return concatenation acts by a permutation of the clusters. -/
theorem exists_returnConcatenationPermutation {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (Y : List (List (Fin b))) (hY : ∀ y ∈ Y, FirstReturnWord v y) :
    ∃ σ : Equiv.Perm ↥(M.columnClusters J v), IsReturnPermutation M J v Y.flatten σ := by
  induction Y with
  | nil => exact ⟨Equiv.refl _, returnPermutation_nil M⟩
  | cons y Y ih =>
      obtain ⟨u, rfl⟩ := (hY y List.mem_cons_self).1
      obtain ⟨σ, hσ⟩ := exists_returnPermutation M hJ hv u
      obtain ⟨τ, hτ⟩ := ih (fun z hz => hY z (List.mem_cons_of_mem _ hz))
      exact ⟨σ.trans τ, returnPermutation_append M hσ hτ⟩

/-- The frozen orbit is precisely the set of images of its starting
cluster under return concatenations. -/
theorem mem_returnOrbit_iff_action {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C D : ↥(M.columnClusters J v)) :
    D.val ∈ M.returnOrbit J v C.val ↔
      ∃ (Y : List (List (Fin b))) (σ : Equiv.Perm ↥(M.columnClusters J v)),
        (∀ y ∈ Y, FirstReturnWord v y) ∧ IsReturnPermutation M J v Y.flatten σ ∧ σ C = D := by
  constructor
  · intro hD
    obtain ⟨Y, hY, i, hi, j, hj, hs⟩ := (Finset.mem_filter.mp hD).2
    obtain ⟨σ, hσ⟩ := exists_returnConcatenationPermutation M hJ hv Y hY
    refine ⟨Y, σ, hY, hσ, Subtype.ext ?_⟩
    have hσj := (hσ C j).1 ⟨i, hi, hs⟩
    by_contra he
    exact Finset.disjoint_left.mp
      (columnClusters_pairwise_disjoint M hJ hv (σ C).property D.property he) hσj hj
  · rintro ⟨Y, σ, hY, hσ, hD⟩
    obtain ⟨j, hj⟩ := columnCluster_nonempty M D.property
    obtain ⟨i, hi, hs⟩ := (hσ C j).2 (hD.symm ▸ hj)
    exact Finset.mem_filter.mpr ⟨D.property, ⟨Y, hY, i, hi, j, hj, hs⟩⟩

/-- The action of any return concatenation preserves the orbit. -/
theorem returnOrbit_action_mem {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C D : ↥(M.columnClusters J v))
    (hD : D.val ∈ M.returnOrbit J v C.val) (Y : List (List (Fin b)))
    (hY : ∀ y ∈ Y, FirstReturnWord v y)
    (σ : Equiv.Perm ↥(M.columnClusters J v)) (hσ : IsReturnPermutation M J v Y.flatten σ) :
    (σ D).val ∈ M.returnOrbit J v C.val := by
  obtain ⟨X, τ, hX, hτ, hτD⟩ := (mem_returnOrbit_iff_action M hJ hv C D).1 hD
  refine (mem_returnOrbit_iff_action M hJ hv C (σ D)).2
    ⟨X ++ Y, τ.trans σ, ?_, ?_, congrArg σ hτD⟩
  · intro y hy
    exact (List.mem_append.mp hy).elim (hX y) (hY y)
  · rw [List.flatten_append]
    exact returnPermutation_append M hτ hσ

/-- Starting clusters restricted to the same return orbit are permuted
by each return concatenation. -/
noncomputable def returnOrbitPermutation {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C : ↥(M.columnClusters J v)) (Y : List (List (Fin b)))
    (hY : ∀ y ∈ Y, FirstReturnWord v y)
    (σ : Equiv.Perm ↥(M.columnClusters J v)) (hσ : IsReturnPermutation M J v Y.flatten σ) :
    Equiv.Perm ↥(M.returnOrbit J v C.val) := by
  let i (D : ↥(M.returnOrbit J v C.val)) : ↥(M.columnClusters J v) :=
    ⟨D.val, (Finset.mem_filter.mp D.property).1⟩
  let f (D : ↥(M.returnOrbit J v C.val)) : ↥(M.returnOrbit J v C.val) :=
    ⟨(σ (i D)).val, returnOrbit_action_mem M hJ hv C (i D) D.property Y hY σ hσ⟩
  have hf : Function.Injective f := by
    intro D E he
    apply Subtype.ext
    have hvEq := congrArg (fun x : ↥(M.returnOrbit J v C.val) => x.val) he
    have hσ : σ (i D) = σ (i E) := Subtype.ext hvEq
    have hiEq := σ.injective hσ
    exact congrArg (fun x : ↥(M.columnClusters J v) => x.val) hiEq
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

/-- The empty action puts the starting cluster in its own orbit. -/
theorem returnOrbit_self_mem {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C : ↥(M.columnClusters J v)) :
    C.val ∈ M.returnOrbit J v C.val :=
  (mem_returnOrbit_iff_action M hJ hv C C).2
    ⟨[], Equiv.refl _, by simp, returnPermutation_nil M, rfl⟩

/-- Reachability in one direction between two column clusters implies
reachability in the reverse direction. -/
theorem returnOrbit_mem_symm {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C D : ↥(M.columnClusters J v))
    (hD : D.val ∈ M.returnOrbit J v C.val) : C.val ∈ M.returnOrbit J v D.val := by
  obtain ⟨Y, σ, hY, hσ, hσCD⟩ := (mem_returnOrbit_iff_action M hJ hv C D).1 hD
  let d' : ↥(M.returnOrbit J v D.val) := ⟨D.val, returnOrbit_self_mem M hJ hv D⟩
  let e := returnOrbitPermutation M hJ hv D Y hY σ hσ
  let a := e.symm d'
  let x : ↥(M.columnClusters J v) := ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
  have ha : (σ x).val = D.val := by
    change (e a).val = d'.val
    exact congrArg Subtype.val (e.apply_symm_apply d')
  have hx : x = C := σ.injective ((Subtype.ext ha).trans hσCD.symm)
  exact congrArg Subtype.val hx ▸ a.property

/-- Return reachability composes between clusters. -/
theorem returnOrbit_mem_trans {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C D E : ↥(M.columnClusters J v))
    (hDE : E.val ∈ M.returnOrbit J v D.val) (hCD : D.val ∈ M.returnOrbit J v C.val) :
    E.val ∈ M.returnOrbit J v C.val := by
  obtain ⟨Y, σ, hY, hσ, hσDE⟩ := (mem_returnOrbit_iff_action M hJ hv D E).1 hDE
  exact congrArg Subtype.val hσDE ▸ returnOrbit_action_mem M hJ hv C D hCD Y hY σ hσ

/-- All pairs of a complete component and a return orbit within it. -/
noncomputable def returnClasses {b d : ℕ} (M : WeightedEdges b d) (v : List (Fin b)) :
    Finset (Finset (Fin d) × Finset (Finset (Fin d))) :=
  Finset.univ.filter fun c => M.CompleteComponent c.1 ∧
    ∃ C ∈ M.columnClusters c.1 v, c.2 = M.returnOrbit c.1 v C

/-- Every class whose mean rate is active is a return class. -/
theorem returnClass_of_activeOrbit {b d : ℕ} (M : WeightedEdges b d) (v : List (Fin b))
    (mode : EnergyAggregation) {c : Finset (Fin d) × Finset (Finset (Fin d))}
    (hc : M.ActiveOrbit mode v c) : c ∈ returnClasses M v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2.1⟩

/-- A complete automaton on a nonempty alphabet has a return class. -/
theorem returnClasses_nonempty {b d : ℕ} (M : WeightedEdges b d) (hb : 0 < b)
    (hM : M.Complete) (v : List (Fin b)) : (returnClasses M v).Nonempty := by
  obtain ⟨J, hJ⟩ := exists_completeComponent M hb hM
  obtain ⟨C, hC⟩ := columnClusters_nonempty M (v := v) hJ
  exact ⟨(J, M.returnOrbit J v C), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hJ, C, hC, rfl⟩⟩

/-- Convergence of the expected return energy identifies precisely
which return classes satisfy the frozen activity condition. -/
theorem activeOrbit_iff_rate {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (v : List (Fin b))
    (c : Finset (Fin d) × Finset (Finset (Fin d))) (a : ℝ)
    (ha : Tendsto (fun n : ℕ => returnExpectation v n (M.orbitEnergy mode c.1 c.2) / n)
      atTop (𝓝 a)) :
    M.ActiveOrbit mode v c ↔ c ∈ returnClasses M v ∧
      a = uniformMeanEnergy (M.energy mode) * returnExpectation v 1 (fun y => y.length) := by
  unfold WeightedEdges.ActiveOrbit returnClasses
  rw [Finset.mem_filter, ha.liminf_eq]
  simp only [Finset.mem_univ, true_and, and_assoc]

end Agafonov.Algthermo.Energy
