module
public import Agafonov.Holzer.LogtimeAccessibility
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# The length cutoff for canonical output addresses

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7.
An output address longer than a polynomial output's bit width can
be classified as past the end after inspecting only a logarithmic
number of cells of the supplied numeral.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private def addressValue (bits : List Bool) (acc : ℕ := 0) : ℕ :=
  bits.foldl (fun n b => 2 * n + b.toNat) acc

private theorem addressValue_lower (bits : List Bool) (acc : ℕ) :
    acc * 2 ^ bits.length ≤ addressValue bits acc := by
  induction bits generalizing acc with
  | nil => simp [addressValue]
  | cons b bs ih =>
    change acc * 2 ^ (bs.length + 1) ≤ addressValue bs (2 * acc + b.toNat)
    calc
      _ = (2 * acc) * 2 ^ bs.length := by rw [pow_succ']; ac_rfl
      _ ≤ (2 * acc + b.toNat) * 2 ^ bs.length := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ ≤ _ := ih _

/-- A canonical address with at least two bits has magnitude at
least the place value of its most significant bit (Buss, §§2–3). -/
theorem canonical_addressValue_lower (bits : List Bool) (hbits : HolzerCanonicalLogtimeAddress bits)
    (h : 1 < bits.length) :
    2 ^ (bits.length - 1) ≤ bits.foldl (fun n b => 2 * n + b.toNat) 0 := by
  rcases hbits with rfl | rfl | ⟨bs, rfl⟩
  · simp at h
  · simp at h
  · change 2 ^ bs.length ≤ addressValue bs 1
    simpa only [Nat.one_mul] using addressValue_lower bs 1

/-- Reject an overlong canonical output address before reading its
suffix (Buss, §§2–3). The supplied cutoff is any bit width containing
the output length. -/
theorem canonical_lookup_past_cutoff {bits ys : List Bool} {m : ℕ}
    (hbits : HolzerCanonicalLogtimeAddress bits) (hm : 0 < m)
    (hlen : ys.length ≤ 2 ^ m) (h : m < bits.length) :
    ys[bits.foldl (fun n b => 2 * n + b.toNat) 0]? = none := by
  apply List.getElem?_eq_none_iff.mpr
  refine hlen.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ bits.length - 1 by omega)).trans ?_)
  exact canonical_addressValue_lower bits hbits (by omega)

/-- A bit width linear in the input's binary length contains any fixed
polynomial output length (Buss, §§2–3). -/
theorem polynomial_output_bitWidth (n C e : ℕ) :
    C * (n + 1) ^ e ≤ 2 ^ (C + e * (Nat.log 2 (n + 1) + 1)) := by
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  calc
    _ ≤ 2 ^ C * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ e :=
      Nat.mul_le_mul hC (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm e]


end Agafonov.Closing.Holzer2
