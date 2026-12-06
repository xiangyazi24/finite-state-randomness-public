module
public import Agafonov.Algthermo.PushdownBottomCells
public import Agafonov.Algthermo.PushdownLastVisit
public import Agafonov.Algthermo.PushdownOwnerOrder
@[expose] public section

/-! A cell charged to an old owner is the same cell as at that owner's
residue endpoint. -/

namespace Agafonov.Algthermo.Storage

private theorem take_preserved_at_block (G : PushdownGambler) (w : Word)
    (k i p : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length) (hp : p < minHeight G w k i) :
    (stackAt G w (snapshotClock G w (i*k))).take p =
      (stackAt G w (snapshotClock G w ((i+1)*k))).take p := by
  apply stack_cells_preserved G w _ _ p
  · exact snapshotClock_mono_of_defined G w hd
      (Nat.mul_le_mul_right k (Nat.le_succ i)) hblock
  · exact ⟨_, _, (pushdownRead_data G w hd _ hblock).2.1⟩
  · exact fun t ht he => hp.trans_le (block_minHeight_le_at G w k i t ht he)

/-- At every later block time, a positively owned bottom prefix is still
the bottom prefix at the owner's original residue endpoint. -/
theorem owner_residue_take (G : PushdownGambler) (w : Word) (k i j p : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hi : i*k ≤ w.length) (hji : j < i) (ho : owner G w k i p = j+1) :
    minHeight G w k j ≤ p ∧
      (stackAt G w (snapshotClock G w (i*k))).take p =
        (stackAt G w (snapshotClock G w ((j+1)*k))).take p := by
  induction i with
  | zero => omega
  | succ i ih =>
      have hi' : i*k ≤ w.length :=
        (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hi
      by_cases hp : p < minHeight G w k i
      · have ho' : owner G w k i p = j+1 := by simpa [owner, hp] using ho
        have hji' : j < i := by
          have h := owner_le_index G w k i p
          omega
        obtain ⟨hm, htake⟩ := ih hi' hji' ho'
        exact ⟨hm, (take_preserved_at_block G w k i p hd hi hp).symm.trans htake⟩
      · have eq : i+1 = j+1 := by simpa [owner, hp] using ho
        have hj : j = i := by omega
        subst j
        exact ⟨Nat.le_of_not_gt hp, rfl⟩

end Agafonov.Algthermo.Storage
