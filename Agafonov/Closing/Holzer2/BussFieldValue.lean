module
public import Agafonov.Closing.Holzer2.BussFieldTake
public import Agafonov.Closing.Holzer2.BussFieldCompare
public import Agafonov.Closing.Holzer2.BussDivideThree
@[expose] public section

/-!
# Numerical values of a field pass

Holzer (2002), Lemma 7. Taking low digits yields the remainder in
little-endian order and leaves the quotient in big-endian order.
-/

namespace Agafonov.Closing.Holzer2

/-- Reading a field in reverse switches little-endian to
the oracle's big-endian convention. -/
theorem bussLowValue_reverse (bits : List Bool) :
    bussLowValue bits = bussBinaryValue bits.reverse := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      rw [List.reverse_cons, bussBinaryValue_snoc, bussLowValue, ih, Nat.add_comm]

/-- The emitted little-endian field is exactly the low-width remainder. -/
theorem bussFieldBits_value (q : List Bool) (width : ℕ) :
    bussLowValue (bussFieldBits q width) = bussBinaryValue q % 2 ^ width := by
  induction width generalizing q with
  | zero => simp [bussFieldBits, bussLowValue, Nat.mod_one]
  | succ width ih =>
      rw [bussFieldBits_succ, bussLowValue, ih]
      induction q using List.reverseRecOn with
      | nil => simp [bussBinaryValue]
      | append_singleton q b _ =>
          rw [List.getLast?_concat, List.dropLast_concat, Option.getD_some, bussBinaryValue_snoc, pow_succ']
          let m := 2 ^ width
          let x := bussBinaryValue q
          have hr : x % m < m := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hb : b.toNat < 2 := by cases b <;> decide
          have hsplit : 2 * x + b.toNat =
              (b.toNat + 2 * (x % m)) + (2 * m) * (x / m) := by
            conv_lhs => rw [← Nat.div_add_mod x m]
            ring
          change b.toNat + 2 * (x % m) = (2 * x + b.toNat) % (2 * m)
          have hsmall : b.toNat + 2 * (x % m) < 2 * m := by omega
          calc
            b.toNat + 2 * (x % m) =
                ((b.toNat + 2 * (x % m)) + (2 * m) * (x / m)) % (2 * m) := by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
            _ = (2 * x + b.toNat) % (2 * m) :=
              congrArg (fun z => z % (2 * m)) hsplit.symm

/-- The unconsumed prefix represents the high part after the low
field is removed, including an exhausted quotient. -/
theorem bussFieldHigh_value (q : List Bool) (width : ℕ) :
    bussBinaryValue (q.take (q.length - width)) = bussBinaryValue q / 2 ^ width := by
  induction width generalizing q with
  | zero => simp
  | succ width ih =>
      induction q using List.reverseRecOn with
      | nil => simp [bussBinaryValue]
      | append_singleton q b _ =>
          have htake : (q ++ [b]).take ((q ++ [b]).length - (width + 1)) =
              q.take (q.length - width) := by
            rw [List.length_append, List.length_singleton, Nat.add_sub_add_right]
            simp [List.take_append, Nat.sub_eq_zero_of_le (Nat.sub_le _ _)]
          have hb : b.toNat < 2 := by cases b <;> decide
          rw [htake, ih, bussBinaryValue_snoc, pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
            Nat.div_eq_of_lt hb, Nat.zero_add]


end Agafonov.Closing.Holzer2
