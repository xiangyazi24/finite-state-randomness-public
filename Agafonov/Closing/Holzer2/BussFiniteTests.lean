module
public import Agafonov.Closing.Holzer2.BussFieldCompare
public import Mathlib.Data.Nat.ModEq
@[expose] public section

/-!
# Constant-state numerical tests on dyadic fields

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The same little-endian field can be scanned for its residue
and its value up to a fixed cutoff.
-/

namespace Agafonov.Closing.Holzer2

private theorem lowValue_snoc (bits : List Bool) (b : Bool) :
    bussLowValue (bits ++ [b]) = bussLowValue bits + 2 ^ bits.length * b.toNat := by
  rw [bussLowValue_append]
  rfl

/-- Accumulate a fixed-modulus residue and the residue of the
current place value. -/
def bussFiniteResidueStep (H : ℕ) (hH : 0 < H) (s : Fin H × Fin H) (bit : Bool) : Fin H × Fin H :=
  (⟨(s.1.val + s.2.val * bit.toNat) % H, Nat.mod_lt _ hH⟩,
    ⟨(2 * s.2.val) % H, Nat.mod_lt _ hH⟩)

/-- The finite residue scan computes the phase number at any
fixed modulus and arbitrary field width. -/
theorem bussFiniteResidue_spec (H : ℕ) (hH : 0 < H) (bits : List Bool) :
    let s := bits.foldl (bussFiniteResidueStep H hH)
      (⟨0, hH⟩, ⟨1 % H, Nat.mod_lt _ hH⟩)
    s.1.val = bussLowValue bits % H ∧ s.2.val = 2 ^ bits.length % H := by
  induction bits using List.reverseRecOn with
  | nil => simp [bussLowValue]
  | append_singleton bits b ih =>
      obtain ⟨h₁, h₂⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, lowValue_snoc,
        List.length_append, List.length_singleton, pow_succ']
      simp only [bussFiniteResidueStep, h₁, h₂]
      exact ⟨(Nat.mod_modEq (bussLowValue bits) H).add
          ((Nat.mod_modEq (2 ^ bits.length) H).mul_right b.toNat),
        (Nat.mod_modEq (2 ^ bits.length) H).mul_left 2⟩

/-- Accumulate a low-to-high numeral and its place value, both
saturated at a fixed cutoff. -/
def bussFiniteCutoffStep (cap : ℕ) (s : Fin (cap + 1) × Fin (cap + 1)) (bit : Bool) :
    Fin (cap + 1) × Fin (cap + 1) :=
  (⟨min cap (s.1.val + s.2.val * bit.toNat), Nat.lt_succ_of_le (min_le_left _ _)⟩,
    ⟨min cap (2 * s.2.val), Nat.lt_succ_of_le (min_le_left _ _)⟩)

private theorem cutoff_add (cap x y : ℕ) :
    min cap (min cap x + min cap y) = min cap (x + y) := by
  by_cases hx : x ≤ cap
  · rw [min_eq_right hx]
    by_cases hy : y ≤ cap
    · rw [min_eq_right hy]
    · rw [min_eq_left (show cap ≤ y by omega), min_eq_left (show cap ≤ x + cap by omega),
        min_eq_left (show cap ≤ x + y by omega)]
  · rw [min_eq_left (show cap ≤ x by omega),
      min_eq_left (show cap ≤ cap + min cap y by omega),
      min_eq_left (show cap ≤ x + y by omega)]

private theorem cutoff_double (cap x : ℕ) : min cap (2 * min cap x) = min cap (2 * x) := by
  by_cases hx : x ≤ cap
  · rw [min_eq_right hx]
  · rw [min_eq_left (show cap ≤ x by omega), min_eq_left (show cap ≤ 2 * cap by omega),
      min_eq_left (show cap ≤ 2 * x by omega)]

/-- The bounded value scan distinguishes zero, one, and fixed
thresholds even when the field has arbitrarily many bits. -/
theorem bussFiniteCutoff_spec (cap : ℕ) (bits : List Bool) :
    let s := bits.foldl (bussFiniteCutoffStep cap)
      (⟨0, Nat.succ_pos _⟩, ⟨min cap 1, Nat.lt_succ_of_le (min_le_left _ _)⟩)
    s.1.val = min cap (bussLowValue bits) ∧ s.2.val = min cap (2 ^ bits.length) := by
  induction bits using List.reverseRecOn with
  | nil => simp [bussLowValue]
  | append_singleton bits b ih =>
      obtain ⟨h₁, h₂⟩ := ih
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, lowValue_snoc,
        List.length_append, List.length_singleton, pow_succ']
      simp only [bussFiniteCutoffStep, h₁, h₂, cutoff_double, and_true]
      cases b
      · simp
      · simpa only [Bool.toNat_true, Nat.mul_one] using
          cutoff_add cap (bussLowValue bits) (2 ^ bits.length)


end Agafonov.Closing.Holzer2
