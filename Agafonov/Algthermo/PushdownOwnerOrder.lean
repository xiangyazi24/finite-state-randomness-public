module
public import Agafonov.Algthermo.PushdownSlices
@[expose] public section

/-! Owner order and separation of distinct slices cut from one residue. -/

namespace Agafonov.Algthermo.Storage

theorem owner_le_index (G : PushdownGambler) (w : Word) (k i p : ℕ) :
    owner G w k i p ≤ i := by
  induction i with
  | zero => simp [owner]
  | succ i ih =>
      rw [owner]
      split
      · exact ih.trans (Nat.le_succ i)
      · exact le_rfl

theorem owner_monotone (G : PushdownGambler) (w : Word) (k i : ℕ) :
    Monotone (owner G w k i) := by
  induction i with
  | zero => intro a b _; simp [owner]
  | succ i ih =>
      intro a b hab
      simp only [owner]
      split <;> split
      · exact ih hab
      · exact (owner_le_index G w k i a).trans (Nat.le_succ i)
      · omega
      · exact le_rfl

theorem slice_pos_between (G : PushdownGambler) (w : Word) (k i j : ℕ)
    {a b p : ℕ} (ha : a ∈ slicePositions G w k i j)
    (hb : b ∈ slicePositions G w k i j) (hap : a ≤ p) (hpb : p ≤ b) :
    p ∈ slicePositions G w k i j := by
  unfold slicePositions at ha hb ⊢
  obtain ⟨ham, hao⟩ := List.mem_filter.mp ha
  obtain ⟨hbm, hbo⟩ := List.mem_filter.mp hb
  have ea : owner G w k i a = j := of_decide_eq_true hao
  have eb : owner G w k i b = j := of_decide_eq_true hbo
  have ep : owner G w k i p = j := le_antisymm
    (eb ▸ owner_monotone G w k i hpb) (ea ▸ owner_monotone G w k i hap)
  obtain ⟨ia, ha', ea'⟩ := List.mem_range'.mp ham
  obtain ⟨ib, hb', eb'⟩ := List.mem_range'.mp hbm
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨p - minHeight G w k i, ?_, ?_⟩, by simp [ep]⟩ <;> omega

theorem same_owner_slice_disjoint_order (G : PushdownGambler) (w : Word)
    (k i i' j a b a' b' : ℕ) (hi : i < i')
    (ha : a ∈ slicePositions G w k i j) (hb : b ∈ slicePositions G w k i j)
    (ha' : a' ∈ slicePositions G w k i' j) (hb' : b' ∈ slicePositions G w k i' j)
    :
    b < a' ∨ b' < a := by
  by_cases h₁ : b < a'
  · exact Or.inl h₁
  by_cases h₂ : b' < a
  · exact Or.inr h₂
  by_cases h₃ : a ≤ a'
  · have h := slice_pos_between G w k i j ha hb h₃ (by omega : a' ≤ b)
    exact False.elim ((slice_positions_disjoint G w k i i' j a' hi h) ha')
  · have h := slice_pos_between G w k i' j ha' hb' (by omega : a' ≤ a) (by omega : a ≤ b')
    exact False.elim ((slice_positions_disjoint G w k i i' j a hi ha) h)

end Agafonov.Algthermo.Storage
