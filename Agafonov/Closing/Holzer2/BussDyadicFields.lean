module
public import Agafonov.Closing.Holzer2.BussDivideThree
public import Agafonov.Closing.Holzer2.DyadicConfigCodes
public import Agafonov.Closing.Holzer2.DyadicLayerWord
@[expose] public section

/-!
# Binary fields of the dyadic configuration word

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7. A bit interval
is measured from the least significant end. The token quotient has
a column field followed by a row field, and the remaining high bits
specify the layer. Live configuration numbers use one plus the
packed payload, with mode and buffer below positions and state.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The binary interval of width `width` starting `offset` bits from
the least significant end. -/
def bussBinaryField (offset width z : ℕ) : ℕ :=
  (z / 2 ^ offset) % 2 ^ width

/-- A field of the specified width fits in that many binary digits. -/
theorem bussBinaryField_lt (offset width z : ℕ) :
    bussBinaryField offset width z < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Skipping successive low-bit blocks agrees with skipping their
total width before extracting a field. -/
theorem bussBinaryField_skip (low offset width z : ℕ) :
    bussBinaryField (low + offset) width z =
      bussBinaryField offset width (z / 2 ^ low) := by
  simp only [bussBinaryField, pow_add, Nat.div_div_eq_div_mul]

/-- A field depends only on bits up to the end of that field. -/
theorem bussBinaryField_truncate (offset width upper z : ℕ) (h : offset + width ≤ upper) :
    bussBinaryField offset width (z % 2 ^ upper) = bussBinaryField offset width z := by
  let extra := upper - (offset + width)
  have he : upper = offset + (width + extra) := by dsimp [extra]; omega
  have h₁ : 2 ^ upper = (2 : ℕ) ^ offset * 2 ^ (width + extra) := by rw [he, pow_add]
  change (((z % 2 ^ upper) / 2 ^ offset) % 2 ^ width) = (z / 2 ^ offset) % 2 ^ width
  rw [h₁, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]

/-- The i-th bit read within a field is exactly the bit at offset+i
in the original numeral. -/
theorem bussBinaryField_testBit (offset width z i : ℕ) (hi : i < width) :
    (bussBinaryField offset width z).testBit i = z.testBit (offset + i) := by
  rw [bussBinaryField, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [decide_eq_true hi, Bool.true_and, Nat.add_comm i offset]

/-- A fixed-width LSB-first tape for the field is the corresponding
consecutive interval of the LSB-first tape for the entire number. -/
theorem bussBinaryField_lsb_word (offset width z : ℕ) :
    List.ofFn (fun i : Fin width => (bussBinaryField offset width z).testBit i.val) =
      List.ofFn (fun i : Fin width => z.testBit (offset + i.val)) := by
  apply congrArg List.ofFn
  funext i
  exact bussBinaryField_testBit offset width z i.val i.isLt

/-- Slice the token quotient into the low m+1 column bits. -/
theorem dyadicToken_column_field (m z : ℕ) :
    z % dyadicLayerStride (2 ^ m) % dyadicRowStride (2 ^ m) =
      bussBinaryField 0 (m + 1) z := by
  have hs : 2 ^ (m + (m + 1)) = (2 : ℕ) ^ (m + 1) * 2 ^ m := by
    rw [Nat.add_comm m (m + 1), pow_add]
  rw [dyadicLayerStride_pow, dyadicRowStride_pow, hs, Nat.mod_mul_right_mod]
  simp only [bussBinaryField, pow_zero, Nat.div_one]

/-- The next m bits are the row field, after the m+1 column bits. -/
theorem dyadicToken_row_field (m z : ℕ) :
    z % dyadicLayerStride (2 ^ m) / dyadicRowStride (2 ^ m) =
      bussBinaryField (m + 1) m z := by
  have hs : 2 ^ (m + (m + 1)) = (2 : ℕ) ^ (m + 1) * 2 ^ m := by
    rw [Nat.add_comm m (m + 1), pow_add]
  rw [dyadicLayerStride_pow, dyadicRowStride_pow, hs, Nat.mod_mul_right_div_self]
  rfl

/-- The high bits above the row and column give the layer. -/
theorem dyadicToken_layer_field (m z : ℕ) :
    z / dyadicLayerStride (2 ^ m) = z / 2 ^ (m + (m + 1)) := by
  rw [dyadicLayerStride_pow]

/-- Select a token using binary slices of the quotient. The terminal
offset is relative to the same first terminal token as in the serializer. -/
def dyadicFieldTokenAt {d m : ℕ}
    (edge : Fin d → Fin (2 ^ m) → Fin (2 ^ m) → Bool)
    (tag : Fin (2 ^ m) → Bool) (z : ℕ) : Option LayerGapToken :=
  let l := z / 2 ^ (m + (m + 1))
  let r := bussBinaryField (m + 1) m z
  let c := bussBinaryField 0 (m + 1) z
  if hl : l < d then
    some (dyadicRowTokenAt (edge ⟨l, hl⟩ ⟨r, bussBinaryField_lt _ _ _⟩) r c)
  else dyadicTerminalTokenAt tag (z - d * 2 ^ (m + (m + 1)))

/-- The field classifier agrees with the dyadic serializer, including
the terminal suffix and out-of-range offsets. -/
theorem dyadicFieldTokenAt_eq {d m : ℕ}
    (edge : Fin d → Fin (2 ^ m) → Fin (2 ^ m) → Bool)
    (tag : Fin (2 ^ m) → Bool) (z : ℕ) :
    dyadicLayerTokenAt edge tag z = dyadicFieldTokenAt edge tag z := by
  have hr := bussBinaryField_lt (m + 1) m z
  unfold dyadicLayerTokenAt dyadicFieldTokenAt
  dsimp only
  rw [dyadicToken_column_field, dyadicToken_row_field, dyadicLayerStride_pow]
  simp only [dite_eq_left hr]

/-- In the emitted word, select the bit of the token found by
binary field extraction on the quotient. -/
theorem dyadicLayerWord_lookup_fields {d m : ℕ} (hB : 2 ≤ (2 : ℕ) ^ m)
    (edge : Fin d → Fin (2 ^ m) → Fin (2 ^ m) → Bool)
    (tag : Fin (2 ^ m) → Bool) (z : ℕ) :
    (dyadicLayerInstance edge tag).word[z]? =
      (dyadicFieldTokenAt edge tag (z / 3)).bind fun token => (layerGapCode token)[z % 3]? := by
  rw [dyadicLayerWord_lookup hB, dyadicFieldTokenAt_eq]

/-- The written quotient and the retained remainder of the
division pass give the token fields and the selected token-code bit. -/
theorem dyadicLayerWord_lookup_divideThree {d m : ℕ} (hB : 2 ≤ (2 : ℕ) ^ m)
    (edge : Fin d → Fin (2 ^ m) → Fin (2 ^ m) → Bool)
    (tag : Fin (2 ^ m) → Bool) (address : List Bool) :
    (dyadicLayerInstance edge tag).word[bussBinaryValue address]? =
      (dyadicFieldTokenAt edge tag (bussBinaryValue (bussDivideThreeDigits address).1)).bind
        fun token => (layerGapCode token)[(bussDivideThreeDigits address).2.val]? := by
  obtain ⟨_, hq, hr⟩ := bussDivideThreeDigits_spec address
  rw [dyadicLayerWord_lookup_fields hB, hq, hr]

private def widenedPositions {k q n : ℕ} (c : HolzerConfig k q n) :
    Fin k → Fin (dyadicPositionCap n) :=
  fun i => (c.pos i).castLE (dyadicPositionCap_ge n)

private def dyadicPositionValue {k q n : ℕ} (c : HolzerConfig k q n) : ℕ :=
  headRadixValue (dyadicPositionCap n) (widenedPositions c)

private def dyadicConfigHighValue {k q n : ℕ} (c : HolzerConfig k q n) : ℕ :=
  dyadicPositionValue c + dyadicPositionCap n ^ k * c.state.val

private def dyadicConfigLowValue {k : ℕ} (buffer : Fin k → Fin 2) (mode : Fin 2) : ℕ :=
  mode.val + 2 * headRadixValue 2 buffer

private def dyadicConfigLiveNumber {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) : ℕ :=
  (dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val

/-- The live-row marker costs one at the bottom of the encoding.
Subtract it before interpreting the payload as binary fields. -/
theorem dyadicConfigEmbedding_live_number {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    (dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val =
      1 + ((mode.val + 2 * headRadixValue 2 buffer) +
        (2 ^ k * 2) * (headRadixValue (dyadicPositionCap n)
          (fun i => (c.pos i).castLE (dyadicPositionCap_ge n)) +
            dyadicPositionCap n ^ k * c.state.val)) := rfl

private theorem dyadicConfigLiveNumber_pred {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    dyadicConfigLiveNumber c buffer mode - 1 =
      dyadicConfigLowValue buffer mode + 2 ^ (k + 1) * dyadicConfigHighValue c := by
  rw [dyadicConfigLiveNumber, dyadicConfigEmbedding_live_number, pow_succ]
  change 1 + (dyadicConfigLowValue buffer mode + (2 ^ k * 2) * dyadicConfigHighValue c) - 1 =
    dyadicConfigLowValue buffer mode + (2 ^ k * 2) * dyadicConfigHighValue c
  omega

private theorem dyadicConfigLowValue_lt {k : ℕ} (buffer : Fin k → Fin 2) (mode : Fin 2) :
    dyadicConfigLowValue buffer mode < 2 ^ (k + 1) := by
  have hb := headRadixValue_bound (by decide : 0 < (2 : ℕ)) buffer
  have hm := mode.isLt
  have hmul := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hb)
  rw [Nat.mul_succ] at hmul
  unfold dyadicConfigLowValue
  rw [pow_succ']
  omega

private theorem dyadicConfig_payload_high {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    (dyadicConfigLiveNumber c buffer mode - 1) / 2 ^ (k + 1) = dyadicConfigHighValue c := by
  rw [dyadicConfigLiveNumber_pred,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (dyadicConfigLowValue_lt buffer mode), Nat.zero_add]

private theorem dyadicConfig_payload_half {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    (dyadicConfigLiveNumber c buffer mode - 1) / 2 =
      headRadixValue 2 buffer + 2 ^ k * dyadicConfigHighValue c := by
  rw [dyadicConfigLiveNumber_pred, dyadicConfigLowValue, pow_succ']
  have he : mode.val + 2 * headRadixValue 2 buffer + (2 * 2 ^ k) * dyadicConfigHighValue c =
      mode.val + 2 * (headRadixValue 2 buffer + 2 ^ k * dyadicConfigHighValue c) := by ring
  rw [he, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
    Nat.div_eq_of_lt mode.isLt, Nat.zero_add]

/-- Zero is reserved for the relay/accept slot, so every live code has
a predecessor available for field extraction. -/
theorem dyadicConfigEmbedding_live_pos {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    0 < (dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val := by
  rw [dyadicConfigEmbedding_live_number]
  omega

/-- The least significant payload bit is the microstate mode. -/
theorem dyadicConfigEmbedding_mode_field {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    bussBinaryField 0 1 ((dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val - 1) =
      mode.val := by
  change bussBinaryField 0 1 (dyadicConfigLiveNumber c buffer mode - 1) = mode.val
  rw [dyadicConfigLiveNumber_pred, dyadicConfigLowValue, pow_succ']
  have he : mode.val + 2 * headRadixValue 2 buffer + (2 * 2 ^ k) * dyadicConfigHighValue c =
      mode.val + 2 * (headRadixValue 2 buffer + 2 ^ k * dyadicConfigHighValue c) := by ring
  simp only [bussBinaryField, pow_zero, Nat.div_one, pow_one]
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt mode.isLt]

/-- The k bits above the mode are the buffered read values. -/
theorem dyadicConfigEmbedding_buffer_field {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    bussBinaryField 1 k ((dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val - 1) =
      headRadixValue 2 buffer := by
  change (dyadicConfigLiveNumber c buffer mode - 1) / 2 % 2 ^ k = headRadixValue 2 buffer
  rw [dyadicConfig_payload_half,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (headRadixValue_bound (by decide) buffer)]

/-- Each buffered read value can be extracted as one bit. -/
theorem dyadicConfigEmbedding_buffer_bit {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) (i : Fin k) :
    bussBinaryField (1 + i.val) 1
      ((dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val - 1) = (buffer i).val := by
  let z := dyadicConfigLiveNumber c buffer mode - 1
  have hb : (z / 2) % 2 ^ k = headRadixValue 2 buffer :=
    dyadicConfigEmbedding_buffer_field c buffer mode
  change bussBinaryField (1 + i.val) 1 z = _
  rw [bussBinaryField_skip]
  change bussBinaryField i.val 1 (z / 2) = _
  rw [← bussBinaryField_truncate i.val 1 k (z / 2) i.isLt, hb]
  exact headRadixValue_digit (by decide) buffer i

private theorem dyadicConfigHighValue_low {k q n : ℕ} (c : HolzerConfig k q n) :
    dyadicConfigHighValue c % 2 ^ (dyadicPositionBits n * k) = dyadicPositionValue c := by
  rw [pow_mul]
  change dyadicConfigHighValue c % dyadicPositionCap n ^ k = dyadicPositionValue c
  rw [dyadicConfigHighValue, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (headRadixValue_bound (Nat.two_pow_pos _) (widenedPositions c))

/-- After mode and buffer, position i occupies a full field of
`dyadicPositionBits n` bits at offset `k+1+dyadicPositionBits n*i.val`. -/
theorem dyadicConfigEmbedding_position_field {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) (i : Fin k) :
    bussBinaryField (k + 1 + dyadicPositionBits n * i.val) (dyadicPositionBits n)
      ((dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val - 1) = (c.pos i).val := by
  let a := dyadicPositionBits n
  have hk : a * i.val + a ≤ a * k := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt
  change bussBinaryField (k + 1 + a * i.val) a (dyadicConfigLiveNumber c buffer mode - 1) = _
  rw [bussBinaryField_skip, dyadicConfig_payload_high,
    ← bussBinaryField_truncate (a * i.val) a (a * k) (dyadicConfigHighValue c) hk,
    dyadicConfigHighValue_low]
  change (dyadicPositionValue c / 2 ^ (a * i.val)) % 2 ^ a = _
  rw [pow_mul]
  exact headRadixValue_digit (Nat.two_pow_pos _) (widenedPositions c) i

/-- The remaining high bits after mode, buffer and all positions
give the state number. -/
theorem dyadicConfigEmbedding_state_field {k q n : ℕ} (c : HolzerConfig k q n)
    (buffer : Fin k → Fin 2) (mode : Fin 2) :
    ((dyadicConfigEmbedding k q n (.inr (c, buffer, mode))).val - 1) /
      2 ^ (k + 1 + dyadicPositionBits n * k) = c.state.val := by
  change (dyadicConfigLiveNumber c buffer mode - 1) / 2 ^ (k + 1 + dyadicPositionBits n * k) = _
  rw [pow_add, ← Nat.div_div_eq_div_mul, dyadicConfig_payload_high,
    pow_mul]
  change dyadicConfigHighValue c / dyadicPositionCap n ^ k = c.state.val
  rw [dyadicConfigHighValue]
  have hp : 0 < dyadicPositionCap n ^ k := Nat.pow_pos (Nat.two_pow_pos _)
  have hb : dyadicPositionValue c < dyadicPositionCap n ^ k :=
    headRadixValue_bound (Nat.two_pow_pos _) (widenedPositions c)
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, Nat.zero_add]


end

end Agafonov.Closing.Holzer2
