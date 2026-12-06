module
public import Agafonov.Algthermo.PushdownOwnerOrder
public import Agafonov.Algthermo.PushdownLastVisit
@[expose] public section

/-! A single residue may supply several later slices. Their physical
intervals can share a boundary step but cannot share a charged read. -/

namespace Agafonov.Algthermo.Storage

/-- The lower slice's physical interval ends at most one transition into
the upper slice's interval. -/
theorem same_residue_slice_overlap (G : PushdownGambler) (w : Word)
    (k i i' j a b a' b' : ℕ) (hi : i < i')
    (ha : a ∈ slicePositions G w k i (j+1))
    (hb : b ∈ slicePositions G w k i (j+1))
    (ha' : a' ∈ slicePositions G w k i' (j+1))
    (hb' : b' ∈ slicePositions G w k i' (j+1))
    :
    min (lastVisit G w k j b + 1) (snapshotClock G w ((j+1)*k)) ≤
        lastVisit G w k j a' + 1 ∨
      min (lastVisit G w k j b' + 1) (snapshotClock G w ((j+1)*k)) ≤
        lastVisit G w k j a + 1 := by
  rcases same_owner_slice_disjoint_order G w k i i' (j+1) a b a' b' hi ha hb ha' hb'
    with h | h
  · exact Or.inl ((min_le_left _ _).trans
      (Nat.add_le_add_right (lastVisit_mono G w k j h.le) 1))
  · exact Or.inr ((min_le_left _ _).trans
      (Nat.add_le_add_right (lastVisit_mono G w k j h.le) 1))

end Agafonov.Algthermo.Storage
