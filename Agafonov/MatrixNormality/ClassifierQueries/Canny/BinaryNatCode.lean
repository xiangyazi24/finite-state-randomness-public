/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
public import Mathlib.Data.Nat.Size
@[expose] public section

/-!
# Canonical little-endian binary fields

Source: lean-canny, commit 970f28a5ecefc1327402ade16c068aa4b1b2c183,
`LeanCanny/Encoding/BinaryNatCode.lean` and `LeanCanny/Encoding/NatBits.lean`.
Licensed under the Apache License, Version 2.0, with the full license in
this directory. The license terms apply to copies and modifications.
Distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
The natural field of the ETR codec rejects every redundant high zero.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries.Canny.BinaryNatCode

/-- Interpret a list of binary digits from least to most significant. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

private theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, value, ih]
    cases b <;> simp [Nat.bit]
    omega

/-- Parse a natural number requiring its canonical binary expansion. -/
def decode? (bits : List Bool) : Option ℕ :=
  let n := value bits
  if n.bits = bits then some n else none

/-- Encoding a natural by its minimal little-endian digits round trips. -/
@[simp] theorem decode?_encode (n : ℕ) : decode? n.bits = some n := by
  simp [decode?, value_bits]

end Agafonov.MatrixNormality.ClassifierQueries.Canny.BinaryNatCode
