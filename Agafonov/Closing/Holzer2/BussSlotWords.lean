module
public import Agafonov.Closing.Holzer2.BussFieldCompare
public import Agafonov.Closing.Holzer2.BussFieldPredecessor
public import Agafonov.Closing.Holzer2.BussFieldValue
public import Agafonov.Closing.Holzer2.DyadicConfigDecode
@[expose] public section

/-!
# The words used by the dyadic slot reader

Holzer (2002), Lemma 7. The coordinates, state, mode, and buffer
are contiguous words on little-endian source and target tapes.
-/

namespace Agafonov.Closing.Holzer2

/-- Ignore the lowest `n` cells of a little-endian word by dividing
its value by the matching power of two. -/
theorem bussLowValue_drop (bs : List Bool) (n : ℕ) :
    bussLowValue (bs.drop n) = bussLowValue bs / 2 ^ n := by
  induction n generalizing bs with
  | zero => simp
  | succ n ih =>
      cases bs with
      | nil => simp [bussLowValue]
      | cons b bs =>
          have hb : b.toNat < 2 := by cases b <;> decide
          rw [List.drop_succ_cons, ih, bussLowValue, pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt hb, Nat.zero_add]

/-- The lowest `n` cells are the remainder at the matching power
of two, including when the word is shorter than `n`. -/
theorem bussLowValue_take (bs : List Bool) (n : ℕ) :
    bussLowValue (bs.take n) = bussLowValue bs % 2 ^ n := by
  by_cases hn : n ≤ bs.length
  · have hs := bussLowValue_append (bs.take n) (bs.drop n)
    rw [List.take_append_drop, List.length_take, min_eq_left hn] at hs
    have hb := bussLowValue_lt (bs.take n)
    rw [List.length_take, min_eq_left hn] at hb
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · have hn' : bs.length ≤ n := by omega
    rw [List.take_of_length_le hn', Nat.mod_eq_of_lt ((bussLowValue_lt bs).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn'))]

/-- Reading a coordinate slice in tape order yields the numerical
bit interval used by the slot decoder. -/
theorem bussLowValue_slice (bs : List Bool) (offset width : ℕ) :
    bussLowValue ((bs.drop offset).take width) = bussBinaryField offset width (bussLowValue bs) := by
  rw [bussLowValue_take, bussLowValue_drop, bussBinaryField]

/-- A permitted predecessor pass preserves the physical width and
performs its selected numerical subtraction. -/
theorem bussFieldBorrow_value (bs : List Bool) (borrow : Bool)
    (h : borrow = true → 0 < bussLowValue bs) :
    (bussFieldBorrow bs borrow).1.length = bs.length ∧
      bussLowValue (bussFieldBorrow bs borrow).1 = bussLowValue bs - borrow.toNat := by
  cases borrow with
  | false => simp [bussFieldBorrow_no_borrow]
  | true =>
      obtain ⟨hlen, hz, hsub⟩ := bussFieldBorrow_predecessor bs
      have hpos := h rfl
      rw [bussLowValue_reverse] at hpos
      have hb : (bussFieldBorrow bs true).2 = false := by
        cases hb : (bussFieldBorrow bs true).2 with
        | false => rfl
        | true => exact ((Nat.ne_of_gt hpos) (hz.mp hb)).elim
      have hs := hsub hb
      refine ⟨hlen, ?_⟩
      rw [bussLowValue_reverse (bussFieldBorrow bs true).1, bussLowValue_reverse bs]
      change bussBinaryValue (bussFieldBorrow bs true).1.reverse = bussBinaryValue bs.reverse - 1
      omega

/-- After the mode and buffer bits, a copy of one position field
contains the marked coordinate used in the decoded configuration. -/
theorem bussSlotPosition_word (k n : ℕ) (bs : List Bool) (i : Fin k) :
    bussLowValue ((bs.drop (k + 1 + dyadicPositionBits n * i.val)).take (dyadicPositionBits n)) =
      dyadicPayloadPosition k n (bussLowValue bs) i :=
  bussLowValue_slice bs _ _

/-- At the blank after the last coordinate, the remaining word is
the finite state field together with its high padding. -/
theorem bussSlotState_word (k n : ℕ) (bs : List Bool) :
    bussLowValue (bs.drop (k + 1 + dyadicPositionBits n * k)) = dyadicPayloadState k n (bussLowValue bs) :=
  bussLowValue_drop bs _

/-- The low fixed-width prefix contains the buffer bits. -/
theorem bussSlotBuffer_word (k : ℕ) (bs : List Bool) (i : Fin k) :
    bussLowValue ((bs.drop (1 + i.val)).take 1) = (dyadicPayloadBuffer k (bussLowValue bs) i).val :=
  bussLowValue_slice bs _ _

/-- The very first bit is the mode. -/
theorem bussSlotMode_word (bs : List Bool) :
    bussLowValue (bs.take 1) = (dyadicPayloadMode (bussLowValue bs)).val := by
  rw [bussLowValue_take]
  simp [dyadicPayloadMode, bussBinaryField]

private theorem slotChunks_take {α : Type} (bs : List α) (width count : ℕ) :
    (List.ofFn (fun i : Fin count => (bs.drop (width * i.val)).take width)).flatten =
      bs.take (width * count) := by
  induction count generalizing bs with
  | zero => simp
  | succ count ih =>
      rw [List.ofFn_succ, List.flatten_cons]
      have hs : (fun i : Fin count => (bs.drop (width * i.succ.val)).take width) =
          fun i => ((bs.drop width).drop (width * i.val)).take width := by
        funext i
        simp only [List.drop_drop, Fin.val_succ, Nat.mul_succ, Nat.add_comm]
      rw [hs, ih, Nat.mul_succ, Nat.add_comm (width * count) width, List.take_add]
      simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero]

/-- The original payload consists of its low mode-and-buffer word,
the coordinate words in head order, and the remaining state word. -/
theorem bussSlotWords_decompose (k n : ℕ) (bits : List Bool) :
    let a := dyadicPositionBits n
    let lo := bits.take (k + 1)
    let coords := List.ofFn (fun i : Fin k => (bits.drop (k + 1 + a * i.val)).take a)
    let hi := bits.drop (k + 1 + a * k)
    (lo ++ coords.flatten) ++ hi = bits := by
  let a := dyadicPositionBits n
  let lo := bits.take (k + 1)
  let coords := List.ofFn (fun i : Fin k => (bits.drop (k + 1 + a * i.val)).take a)
  let hi := bits.drop (k + 1 + a * k)
  change (lo ++ coords.flatten) ++ hi = bits
  have hs : coords = List.ofFn (fun i : Fin k => ((bits.drop (k + 1)).drop (a * i.val)).take a) := by
    apply congrArg List.ofFn
    funext i
    simp only [List.drop_drop]
  have hh : hi = (bits.drop (k + 1)).drop (a * k) := by
    simp only [hi, List.drop_drop]
  rw [hs, slotChunks_take, List.append_assoc, hh, List.take_append_drop, List.take_append_drop]


end Agafonov.Closing.Holzer2
