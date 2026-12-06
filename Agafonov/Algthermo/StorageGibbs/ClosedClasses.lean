module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
@[expose] public section

/-!
# Closed communicating classes of a finite transition graph

The first-entry decomposition in *Gibbs-generic likelihood ratios*,
§3, separates closed classes from states that can reach one.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Relation

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (E : Q → Q → Prop)

/-- All vertices reached by paths from the given vertex, including itself. -/
def reachableStates (q : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (ReflTransGen E q)

omit [DecidableEq Q] in
/-- Reachability is membership in the corresponding finite set. -/
theorem mem_reachableStates {q p : Q} :
    p ∈ reachableStates E q ↔ ReflTransGen E q p := by
  classical
  simp [reachableStates]

omit [DecidableEq Q] in
/-- A vertex belongs to its own reachability set. -/
theorem self_mem_reachableStates (q : Q) : q ∈ reachableStates E q :=
  (mem_reachableStates E).mpr .refl

omit [DecidableEq Q] in
/-- Reachability sets decrease along a path. -/
theorem reachableStates_subset {q p : Q} (h : ReflTransGen E q p) :
    reachableStates E p ⊆ reachableStates E q := by
  intro z hz
  exact (mem_reachableStates E).mpr (h.trans ((mem_reachableStates E).mp hz))

/-- A closed class is a nonempty set equal to the reachability set
of each of its vertices. -/
def IsClosedClass (J : Finset Q) : Prop :=
  J.Nonempty ∧ ∀ q ∈ J, reachableStates E q = J

omit [DecidableEq Q] in
/-- Any finite graph vertex reaches some closed communicating class. -/
theorem exists_reached_closedClass (q : Q) :
    ∃ J : Finset Q, IsClosedClass E J ∧ ∃ p ∈ J, ReflTransGen E q p := by
  let R := reachableStates E q
  have hR : R.Nonempty := ⟨q,self_mem_reachableStates E q⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image R (fun v => (reachableStates E v).card) hR
  let J := reachableStates E p
  refine ⟨J,⟨⟨p,self_mem_reachableStates E p⟩,?_⟩,
    p,self_mem_reachableStates E p,(mem_reachableStates E).mp hp⟩
  intro z hz
  have hpz : ReflTransGen E p z := (mem_reachableStates E).mp hz
  have hzR : z ∈ R := reachableStates_subset E ((mem_reachableStates E).mp hp) hz
  exact Finset.eq_of_subset_of_card_le (reachableStates_subset E hpz) (hmin z hzR)

omit [DecidableEq Q] in
/-- A single edge from a class cannot leave that class. -/
theorem IsClosedClass.edge_mem {J : Finset Q} (hJ : IsClosedClass E J)
    {q p : Q} (hq : q ∈ J) (h : E q p) : p ∈ J := by
  rw [← hJ.2 q hq]
  exact (mem_reachableStates E).mpr (.single h)

omit [DecidableEq Q] in
/-- All paths between vertices in a closed class can be taken within
the class, including the zero-length path. -/
theorem IsClosedClass.internal_reaches {J : Finset Q} (hJ : IsClosedClass E J)
    (q p : {v // v ∈ J}) :
    ReflTransGen (fun i j : {v // v ∈ J} => E i.val j.val) q p := by
  have hqp : ReflTransGen E q.val p.val := by
    apply (mem_reachableStates E).mp
    rw [hJ.2 q q.property]
    exact p.property
  have hlift (z : Q) (hz : ReflTransGen E q.val z) :
      ∃ hzJ : z ∈ J, ReflTransGen (fun i j : {v // v ∈ J} => E i.val j.val) q ⟨z,hzJ⟩ := by
    induction hz with
    | refl => exact ⟨q.property,.refl⟩
    | tail _ hEdge ih =>
        obtain ⟨hJ', hp'⟩ := ih
        exact ⟨hJ.edge_mem E hJ' hEdge, hp'.tail hEdge⟩
  obtain ⟨_,h⟩ := hlift p hqp
  exact h

omit [DecidableEq Q] in
/-- Two closed classes with a common vertex are equal. -/
theorem IsClosedClass.eq_of_mem {J K : Finset Q} (hJ : IsClosedClass E J)
    (hK : IsClosedClass E K) {q : Q} (hqJ : q ∈ J) (hqK : q ∈ K) : J = K :=
  (hJ.2 q hqJ).symm.trans (hK.2 q hqK)

/-- All closed classes, represented once each as a finite set of state sets. -/
def closedClasses : Finset (Finset Q) := by
  classical
  exact (Finset.univ.image (reachableStates E)).filter (IsClosedClass E)

/-- The finite list exhausts the closed classes. -/
theorem mem_closedClasses {J : Finset Q} : J ∈ closedClasses E ↔ IsClosedClass E J := by
  classical
  rw [closedClasses, Finset.mem_filter]
  exact ⟨And.right, fun h => by
    obtain ⟨q,hq⟩ := h.1
    exact ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, h.2 q hq⟩, h⟩⟩

/-- The union of the closed classes is forward invariant. -/
theorem closedClasses_biUnion_closed {q p : Q}
    (hq : q ∈ (closedClasses E).biUnion id) (h : E q p) :
    p ∈ (closedClasses E).biUnion id := by
  obtain ⟨J,hJ,hqJ⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨J,hJ,((mem_closedClasses E).mp hJ).edge_mem E hqJ h⟩

end

end Agafonov.Algthermo.StorageGibbs
