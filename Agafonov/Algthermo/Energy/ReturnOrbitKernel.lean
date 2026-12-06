module
public import Agafonov.Algthermo.Energy.ReturnOrbitAction
public import Agafonov.Algthermo.Energy.PermutationKernelPower
@[expose] public section

/-!
# Ordered return actions and the positive macro kernel

For the finite permutation chain in §4 of *Partition functions of
finite-state energies and loss of normality*, the order of returns is
the order of composition. Padding an individual return by the marker
realizes it as a fixed-size macro. Reachability and the marker macro
then give a positive power of the kernel of every full-support macro law.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped Classical

noncomputable section

/-- The alphabet of first returns to a marker. -/
abbrev ReturnLetter {b : ℕ} (v : List (Fin b)) := {y : List (Fin b) // FirstReturnWord v y}

/-- The first-return letter whose underlying word is the marker. -/
def returnMarkerLetter {b : ℕ} (v : List (Fin b)) : ReturnLetter v :=
  ⟨v, firstReturnWord_marker v⟩

theorem returnLetter_map_spec {b : ℕ} {v : List (Fin b)} (W : List (ReturnLetter v)) :
    ∀ y ∈ W.map Subtype.val, FirstReturnWord v y := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact x.property

section Orbit

variable {b d : ℕ} (M : WeightedEdges b d) {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)

/-- The unique action of a list of returns on all column clusters. -/
noncomputable def returnWordClusterAction (W : List (ReturnLetter v)) :
    Equiv.Perm ↥(M.columnClusters J v) :=
  (exists_returnConcatenationPermutation M hJ hv (W.map Subtype.val) (returnLetter_map_spec W)).choose

/-- The chosen action has precisely the Boolean supports of the return word. -/
theorem returnWordClusterAction_spec (W : List (ReturnLetter v)) :
    IsReturnPermutation M J v (W.map Subtype.val).flatten (returnWordClusterAction M hJ hv W) :=
  (exists_returnConcatenationPermutation M hJ hv (W.map Subtype.val) (returnLetter_map_spec W)).choose_spec

private theorem returnWordClusterAction_nil :
    returnWordClusterAction M hJ hv [] = Equiv.refl _ :=
  returnPermutation_unique M (returnWordClusterAction_spec M hJ hv []) (returnPermutation_nil M)

private theorem returnWordClusterAction_append (U W : List (ReturnLetter v)) :
    returnWordClusterAction M hJ hv (U ++ W) =
      (returnWordClusterAction M hJ hv U).trans (returnWordClusterAction M hJ hv W) := by
  apply returnPermutation_unique M (returnWordClusterAction_spec M hJ hv (U ++ W))
  rw [List.map_append, List.flatten_append]
  exact returnPermutation_append M (returnWordClusterAction_spec M hJ hv U)
    (returnWordClusterAction_spec M hJ hv W)

private theorem returnWordClusterAction_marker :
    returnWordClusterAction M hJ hv [returnMarkerLetter v] = Equiv.refl _ := by
  apply returnPermutation_unique M (returnWordClusterAction_spec M hJ hv [returnMarkerLetter v])
  simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, returnMarkerLetter] using returnPermutation_marker M hJ hv

variable (C : ↥(M.columnClusters J v))

private def returnOrbitCluster (D : ↥(M.returnOrbit J v C.val)) : ↥(M.columnClusters J v) :=
  ⟨D.val, (Finset.mem_filter.mp D.property).1⟩

/-- The ordered action of a list of return letters on a fixed return orbit. -/
noncomputable def returnOrbitWordAction (W : List (ReturnLetter v)) :
    Equiv.Perm ↥(M.returnOrbit J v C.val) :=
  returnOrbitPermutation M hJ hv C (W.map Subtype.val) (returnLetter_map_spec W)
    (returnWordClusterAction M hJ hv W) (returnWordClusterAction_spec M hJ hv W)

private theorem returnOrbitCluster_injective : Function.Injective (returnOrbitCluster M C) := by
  intro D E h
  apply Subtype.ext
  exact congrArg (fun x : ↥(M.columnClusters J v) => x.val) h

private theorem returnOrbitCluster_wordAction (W : List (ReturnLetter v))
    (D : ↥(M.returnOrbit J v C.val)) :
    returnOrbitCluster M C (returnOrbitWordAction M hJ hv C W D) =
      returnWordClusterAction M hJ hv W (returnOrbitCluster M C D) := by
  apply Subtype.ext
  rfl

/-- The destination cluster of an orbit action consists exactly of the
states reached by runs starting in the given cluster. -/
theorem returnOrbitWordAction_supports (W : List (ReturnLetter v))
    (D : ↥(M.returnOrbit J v C.val)) (j : Fin d) :
    (∃ i ∈ D.val, M.supports J (W.map Subtype.val).flatten i j) ↔
      j ∈ (returnOrbitWordAction M hJ hv C W D).val := by
  change (∃ i ∈ (returnOrbitCluster M C D).val, M.supports J (W.map Subtype.val).flatten i j) ↔
    j ∈ (returnOrbitCluster M C (returnOrbitWordAction M hJ hv C W D)).val
  rw [returnOrbitCluster_wordAction]
  exact returnWordClusterAction_spec M hJ hv W (returnOrbitCluster M C D) j

/-- The empty list acts by the identity. -/
theorem returnOrbitWordAction_nil :
    returnOrbitWordAction M hJ hv C [] = Equiv.refl _ := by
  apply Equiv.ext
  intro D
  apply returnOrbitCluster_injective M C
  simp only [returnOrbitCluster_wordAction, returnWordClusterAction_nil, Equiv.refl_apply]

/-- Composition on the orbit follows reading order. -/
theorem returnOrbitWordAction_append (U W : List (ReturnLetter v)) :
    returnOrbitWordAction M hJ hv C (U ++ W) =
      (returnOrbitWordAction M hJ hv C U).trans (returnOrbitWordAction M hJ hv C W) := by
  apply Equiv.ext
  intro D
  apply returnOrbitCluster_injective M C
  change returnOrbitCluster M C (returnOrbitWordAction M hJ hv C (U ++ W) D) =
    returnOrbitCluster M C (returnOrbitWordAction M hJ hv C W
      (returnOrbitWordAction M hJ hv C U D))
  simp only [returnOrbitCluster_wordAction, returnWordClusterAction_append, Equiv.trans_apply]

/-- One copy of the marker acts by the identity. -/
theorem returnOrbitWordAction_marker :
    returnOrbitWordAction M hJ hv C [returnMarkerLetter v] = Equiv.refl _ := by
  apply Equiv.ext
  intro D
  apply returnOrbitCluster_injective M C
  simp only [returnOrbitCluster_wordAction, returnWordClusterAction_marker, Equiv.refl_apply]

/-- Every ordered pair of orbit clusters is linked by a list of returns. -/
theorem exists_returnOrbitWordAction_eq (D E : ↥(M.returnOrbit J v C.val)) :
    ∃ W : List (ReturnLetter v), returnOrbitWordAction M hJ hv C W D = E := by
  let D' := returnOrbitCluster M C D
  let E' := returnOrbitCluster M C E
  have hDC : C.val ∈ M.returnOrbit J v D'.val :=
    returnOrbit_mem_symm M hJ hv C D' D.property
  have hDE : E'.val ∈ M.returnOrbit J v D'.val :=
    returnOrbit_mem_trans M hJ hv D' C E' E.property hDC
  obtain ⟨Y, σ, hY, hσ, hact⟩ := (mem_returnOrbit_iff_action M hJ hv D' E').1 hDE
  let W : List (ReturnLetter v) := Y.attach.map (fun y => ⟨y.val, hY y.val y.property⟩)
  have hW : W.map Subtype.val = Y := by
    rw [show W = Y.attach.map (fun y => ⟨y.val, hY y.val y.property⟩) from rfl, List.map_map]
    exact List.attach_map_subtype_val Y
  have hσ' : IsReturnPermutation M J v (W.map Subtype.val).flatten σ := by
    rwa [hW]
  have heq := returnPermutation_unique M (returnWordClusterAction_spec M hJ hv W) hσ'
  refine ⟨W, returnOrbitCluster_injective M C ?_⟩
  rw [returnOrbitCluster_wordAction, heq]
  exact hact

private theorem returnOrbitWordAction_replicate_marker (n : ℕ) :
    returnOrbitWordAction M hJ hv C (List.replicate n (returnMarkerLetter v)) = Equiv.refl _ := by
  induction n with
  | zero => exact returnOrbitWordAction_nil M hJ hv C
  | succ n ih =>
    rw [List.replicate_succ]
    change returnOrbitWordAction M hJ hv C
      ([returnMarkerLetter v] ++ List.replicate n (returnMarkerLetter v)) = Equiv.refl _
    simp only [returnOrbitWordAction_append, returnOrbitWordAction_marker, ih, Equiv.refl_trans]

/-- The action of one fixed-size macro, in the order of its slots. -/
noncomputable def returnMacroAction {p : ℕ} (x : Fin p → ReturnLetter v) :
    Equiv.Perm ↥(M.returnOrbit J v C.val) :=
  returnOrbitWordAction M hJ hv C (List.ofFn x)

/-- The macro containing only markers acts by the identity. -/
theorem returnMacroAction_marker {p : ℕ} :
    returnMacroAction M hJ hv C (fun _ : Fin p => returnMarkerLetter v) = Equiv.refl _ := by
  rw [returnMacroAction, List.ofFn_const, returnOrbitWordAction_replicate_marker]

/-- A singleton return is realized by a macro of any positive size by
padding after the return with identity letters. -/
theorem exists_returnMacroAction_eq_singleton {p : ℕ} (hp : 0 < p) (y : ReturnLetter v) :
    ∃ x : Fin p → ReturnLetter v,
      returnMacroAction M hJ hv C x = returnOrbitWordAction M hJ hv C [y] := by
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ p =>
    let x : Fin (p + 1) → ReturnLetter v := Fin.cons y (fun _ => returnMarkerLetter v)
    refine ⟨x, ?_⟩
    have hx : List.ofFn x = [y] ++ List.replicate p (returnMarkerLetter v) := by
      simp only [List.ofFn_succ, List.ofFn_const, x, Fin.cons_zero, Fin.cons_succ,
        List.singleton_append]
    simp only [returnMacroAction, hx, returnOrbitWordAction_append,
      returnOrbitWordAction_replicate_marker, Equiv.trans_refl]

/-- The action of a list of macros is the action of its concatenated slots. -/
theorem returnMacroWordAction_eq_flatten {p : ℕ} (X : List (Fin p → ReturnLetter v)) :
    permutationWordAction (returnMacroAction M hJ hv C) X =
      returnOrbitWordAction M hJ hv C (X.map List.ofFn).flatten := by
  induction X with
  | nil => exact (returnOrbitWordAction_nil M hJ hv C).symm
  | cons x X ih =>
    change (returnMacroAction M hJ hv C x).trans
      (permutationWordAction (returnMacroAction M hJ hv C) X) =
        returnOrbitWordAction M hJ hv C (List.ofFn x ++ (X.map List.ofFn).flatten)
    rw [ih, returnMacroAction, returnOrbitWordAction_append]

/-- Positive-size macros connect every ordered pair in the return orbit. -/
theorem exists_returnMacroWordAction_eq {p : ℕ} (hp : 0 < p)
    (D E : ↥(M.returnOrbit J v C.val)) :
    ∃ X : List (Fin p → ReturnLetter v),
      permutationWordAction (returnMacroAction M hJ hv C) X D = E := by
  classical
  choose pad hpad using exists_returnMacroAction_eq_singleton M hJ hv C hp
  have hsim (W : List (ReturnLetter v)) :
      permutationWordAction (returnMacroAction M hJ hv C) (W.map pad) =
        returnOrbitWordAction M hJ hv C W := by
    induction W with
    | nil => exact (returnOrbitWordAction_nil M hJ hv C).symm
    | cons y W ih =>
      change (returnMacroAction M hJ hv C (pad y)).trans
        (permutationWordAction (returnMacroAction M hJ hv C) (W.map pad)) =
          returnOrbitWordAction M hJ hv C (y :: W)
      rw [hpad y, ih]
      exact (returnOrbitWordAction_append M hJ hv C [y] W).symm
  obtain ⟨W, hW⟩ := exists_returnOrbitWordAction_eq M hJ hv C D E
  exact ⟨W.map pad, (congrArg (fun σ : Equiv.Perm ↥(M.returnOrbit J v C.val) => σ D)
    (hsim W)).trans hW⟩

/-- A full-support law on positive-size return macros has a transition
power with a strictly positive uniform lower bound on the orbit. -/
theorem exists_returnMacroKernel_uniformFloor {p : ℕ} (hp : 0 < p)
    {ℓ : (Fin p → ReturnLetter v) → ℝ}
    (μ : PlantingLaw (Fin p → ReturnLetter v) ℓ) (hℓ : ∀ x, 0 ≤ ℓ x)
    (hfull : ∀ x, 0 < μ.mass x) :
    ∃ n : ℕ, 0 < n ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ D E, δ ≤ permutationIIDKernel μ hℓ (returnMacroAction M hJ hv C) n D E := by
  let : Nonempty ↥(M.returnOrbit J v C.val) := ⟨⟨C.val, returnOrbit_self_mem M hJ hv C⟩⟩
  let x₀ : Fin p → ReturnLetter v := fun _ => returnMarkerLetter v
  refine exists_permutationIIDKernel_uniformFloor μ hℓ (returnMacroAction M hJ hv C)
    x₀ (hfull x₀) (returnMacroAction_marker M hJ hv C) ?_
  intro D E
  obtain ⟨X, hX⟩ := exists_returnMacroWordAction_eq M hJ hv C hp D E
  exact ⟨X, fun x _ => hfull x, hX⟩

end Orbit

end
end Agafonov.Algthermo.Energy
