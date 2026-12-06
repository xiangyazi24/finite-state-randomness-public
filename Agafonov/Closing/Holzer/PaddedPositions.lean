module
public import Agafonov.Holzer.Machine
@[expose] public section

/-!
# Virtual positions in a compressed unary tape

Monien (1980), Lemma 4, used in Holzer (2002), Theorem 17.
The low coordinate includes both real markers. Carries and borrows
change the high digit and reset a low coordinate at a known boundary.
-/

namespace Agafonov.Closing.Holzer

/-- A position on a real tape and the corresponding packed high
digit (Monien, Lemma 4). -/
structure PaddedPosition (length radix : ℕ) where
  low : Fin (length + 2)
  high : Fin radix

/-- The coordinate on the virtual tape (Monien, Lemma 4). -/
def PaddedPosition.virtual {n r : ℕ} (p : PaddedPosition n r) : ℕ :=
  p.low.val + p.high.val * n

/-- The virtual left marker uses the left marker of the low head
and a zero high digit (Monien, Lemma 4). -/
theorem virtual_left {n r : ℕ} (hn : 0 < n) (p : PaddedPosition n r) :
    p.virtual = 0 ↔ p.low.val = 0 ∧ p.high.val = 0 := by
  simp [PaddedPosition.virtual, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt hn]

/-- The low and high coordinates together recognize the right
marker of the virtual tape (Monien, Lemma 4). -/
theorem virtual_right {n r : ℕ} (hn : 0 < n) (p : PaddedPosition n r) :
    p.virtual = r * n + 1 ↔ p.low.val = n + 1 ∧ p.high.val + 1 = r := by
  have hlo := p.low.isLt
  have hhi := p.high.isLt
  have aux : (p.high.val + 1) * n = p.high.val * n + n := by rw [Nat.add_mul, Nat.one_mul]
  constructor
  · intro h
    change p.low.val + p.high.val * n = r * n + 1 at h
    have he : p.high.val + 1 = r := by
      by_contra hne
      have ht : (p.high.val + 1) * n < r * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
      omega
    rw [he] at aux
    exact ⟨by omega, he⟩
  · rintro ⟨hl, hh⟩
    have hh' := congrArg (fun q : ℕ => q * n) hh
    rw [PaddedPosition.virtual, hl]
    omega

/-- A right move at the real right marker carries to the high digit
and resets the low coordinate to two (Monien, Lemma 4). -/
theorem virtual_carry {n r : ℕ} (hn : 0 < n) (p : PaddedPosition n r)
    (hl : p.low.val = n + 1) (hv : p.virtual < r * n + 1) :
    ∃ q : PaddedPosition n r, q.low.val = 2 ∧ q.high.val = p.high.val + 1 ∧
      q.virtual = p.virtual + 1 := by
  have hh : p.high.val + 1 < r := by
    have h := p.high.isLt
    by_contra hc
    have he : p.high.val + 1 = r := by omega
    exact (Nat.ne_of_lt hv) ((virtual_right hn p).mpr ⟨hl, he⟩)
  refine ⟨⟨⟨2, by omega⟩, ⟨p.high.val + 1, hh⟩⟩, rfl, rfl, ?_⟩
  simp only [PaddedPosition.virtual, hl, Nat.add_mul, Nat.one_mul]
  omega

/-- A left move at the real left marker borrows from the high
digit and resets the low coordinate to n-1 (Monien, Lemma 4). -/
theorem virtual_borrow {n r : ℕ} (hn : 0 < n) (p : PaddedPosition n r)
    (hl : p.low.val = 0) (hv : 0 < p.virtual) :
    ∃ q : PaddedPosition n r, q.low.val = n - 1 ∧ q.high.val + 1 = p.high.val ∧
      q.virtual + 1 = p.virtual := by
  have hh : 0 < p.high.val := by
    by_contra hc
    exact (Nat.ne_of_gt hv) ((virtual_left hn p).mpr ⟨hl, by omega⟩)
  have he : p.high.val - 1 + 1 = p.high.val := by omega
  have hm : (p.high.val - 1) * n + n = p.high.val * n := by
    rw [← Nat.succ_mul]
    exact congrArg (· * n) he
  refine ⟨⟨⟨n - 1, by omega⟩, ⟨p.high.val - 1, by have := p.high.isLt; omega⟩⟩,
    rfl, he, ?_⟩
  simp only [PaddedPosition.virtual, hl, Nat.zero_add]
  omega


end Agafonov.Closing.Holzer
