module
public import Agafonov.Holzer.LayerGapProjection
@[expose] public section

/-! # Indexed configuration-word literal projection

Holzer (2002), Lemma 7. The rectangular configuration rows, phase
dispatch, and three-bit token selector are all fixed arithmetic
expressions in the input length and output address. -/

namespace Agafonov.Holzer

noncomputable section

/-- The quotient component of a packed configuration row (Holzer, Lemma 7). -/
def rowConfig (k r : ℕ) : ℕ := (r - 1) / (2^k * 2)
/-- The remainder component of a packed configuration row (Holzer, Lemma 7). -/
def rowTail (k r : ℕ) : ℕ := (r - 1) % (2^k * 2)
/-- The control state decoded from a packed row (Holzer, Lemma 7). -/
def rowState (k n r : ℕ) : ℕ := rowConfig k r / (n + 2)^k
/-- A head position decoded from a packed row (Holzer, Lemma 7). -/
def rowPos (k n r : ℕ) (i : Fin k) : ℕ :=
  ((rowConfig k r % (n + 2)^k) / (n + 2)^i.val) % (n + 2)
/-- A buffered tape bit decoded from a packed row (Holzer, Lemma 7). -/
def rowBit (k r : ℕ) (i : Fin k) : ℕ :=
  ((rowTail k r / 2) / 2^i.val) % 2
/-- The pending/live mode bit decoded from a packed row (Holzer, Lemma 7). -/
def rowMode (k r : ℕ) : ℕ := rowTail k r % 2
/-- The arithmetic packing of state, positions, bits, and mode (Holzer, Lemma 7). -/
def rowPack {k : ℕ} (n s : ℕ) (p v : Fin k → ℕ) (m : ℕ) : ℕ :=
  1 + (m + 2 * digitSum 2 v +
    (2^k * 2) * (digitSum (n + 2) p + (n + 2)^k * s))

/-- The decoded control-state coordinate is L-indexed (Holzer, Lemma 7). -/
theorem ixState (h : HolzerIndexedArithmeticStatement) {r k : ℕ}
    {N R : (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hr : LIndexed r R) :
    LIndexed r (fun a => rowState k (N a) (R a)) := by
  have hradix : LIndexed r (fun a => N a + 2) :=
    ixAdd h hn (ixConst (c := 2) h)
  have hconfig : LIndexed r (fun a => (R a - 1) / (2^k * 2)) :=
    ixDiv h (ixSub h hr (ixConst (c := 1) h))
      (ixConst (c := 2^k * 2) h)
  exact ixDiv h hconfig (ixPow h hradix k)

/-- Every decoded head-position coordinate is L-indexed (Holzer, Lemma 7). -/
theorem ixPos (h : HolzerIndexedArithmeticStatement) {r k : ℕ}
    {N R : (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hr : LIndexed r R) (i : Fin k) :
    LIndexed r (fun a => rowPos k (N a) (R a) i) := by
  have hradix : LIndexed r (fun a => N a + 2) :=
    ixAdd h hn (ixConst (c := 2) h)
  have hconfig : LIndexed r (fun a => (R a - 1) / (2^k * 2)) :=
    ixDiv h (ixSub h hr (ixConst (c := 1) h))
      (ixConst (c := 2^k * 2) h)
  have hcapacity := ixPow h hradix k
  have hlow := ixMod h hconfig hcapacity
  have hdigit := ixDiv h hlow (ixPow h hradix i.val)
  exact ixMod h hdigit hradix

/-- Every decoded buffered bit is L-indexed (Holzer, Lemma 7). -/
theorem ixBit (h : HolzerIndexedArithmeticStatement) {r k : ℕ}
    {R : (Fin r → ℕ) → ℕ}
    (hr : LIndexed r R) (i : Fin k) :
    LIndexed r (fun a => rowBit k (R a) i) := by
  have htail := ixMod h (ixSub h hr (ixConst (c := 1) h))
    (ixConst (c := 2^k * 2) h)
  have hhalf := ixDiv h htail (ixConst (c := 2) h)
  exact ixMod h (ixDiv h hhalf (ixPow h (ixConst (c := 2) h) i.val))
    (ixConst (c := 2) h)

/-- The decoded mode bit is L-indexed (Holzer, Lemma 7). -/
theorem ixMode (h : HolzerIndexedArithmeticStatement) {r k : ℕ}
    {R : (Fin r → ℕ) → ℕ}
    (hr : LIndexed r R) :
    LIndexed r (fun a => rowMode k (R a)) := by
  exact ixMod h
    (ixMod h (ixSub h hr (ixConst (c := 1) h))
      (ixConst (c := 2^k * 2) h))
    (ixConst (c := 2) h)

/-- The packed row address is L-indexed (Holzer, Lemma 7). -/
theorem ixPack (h : HolzerIndexedArithmeticStatement) {r k : ℕ}
    {N S T : (Fin r → ℕ) → ℕ}
    {P V : Fin k → (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hs : LIndexed r S) (ht : LIndexed r T)
    (hp : ∀ i, LIndexed r (P i)) (hv : ∀ i, LIndexed r (V i)) :
    LIndexed r (fun a =>
      rowPack (N a) (S a) (fun i => P i a) (fun i => V i a) (T a)) := by
  have hpos := ixDigits h (ixAdd h hn (ixConst (c := 2) h)) hp
  have hbuf := ixDigits h (ixConst (c := 2) h) hv
  have hradix := ixAdd h hn (ixConst (c := 2) h)
  have hpower := ixPow h hradix k
  have hinner := ixAdd h hpos (ixMul h hpower hs)
  have hscaled := ixMul h (ixConst (c := 2^k * 2) h) hinner
  have hbuffer := ixMul h (ixConst (c := 2) h) hbuf
  have hmiddle := ixAdd h (ixAdd h ht hbuffer) hscaled
  exact ixAdd h (ixConst (c := 1) h) hmiddle

/-- The arithmetic row pack agrees with the slot numbering (Holzer, Lemma 7). -/
theorem pack_slot {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (m : Fin 2) :
    rowPack n c.state.val (fun i => (c.pos i).val) (fun i => (v i).val) m.val =
      (layerGapSlotEquiv k q n (.inr (c, v, m))).val :=
  rfl

/-- Every non-accepting packed slot has a positive address (Holzer, Lemma 7). -/
theorem slot_nonzero {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (m : Fin 2) :
    (layerGapSlotEquiv k q n (.inr (c, v, m))).val ≠ 0 := by
  rw [← pack_slot]
  unfold rowPack
  omega

/-- The quotient and remainder recover each component of a slot (Holzer, Lemma 7). -/
theorem slot_decodes {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (m : Fin 2) :
    let r := (layerGapSlotEquiv k q n (.inr (c, v, m))).val
    rowState k n r = c.state.val ∧
      (∀ i, rowPos k n r i = (c.pos i).val) ∧
      (∀ i, rowBit k r i = (v i).val) ∧ rowMode k r = m.val := by
  let r := (layerGapSlotEquiv k q n (.inr (c, v, m))).val
  let C := (layerGapConfigEquiv k q n c).val
  let B := headRadixValue 2 v
  have hb : B < 2^k := headRadixValue_bound (by decide) v
  have hm := m.isLt
  have ht : m.val + 2 * B < 2^k * 2 := by omega
  have hr : r - 1 = (m.val + 2 * B) + (2^k * 2) * C := by
    change (1 + (m.val + 2 * B + (2^k * 2) * C)) - 1 = _
    omega
  have hc : rowConfig k r = C := by
    unfold rowConfig
    rw [hr, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have htail : rowTail k r = m.val + 2 * B := by
    unfold rowTail
    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hbuf : rowTail k r / 2 = B := by
    rw [htail, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hm, Nat.zero_add]
  change rowState k n r = c.state.val ∧
    (∀ i, rowPos k n r i = (c.pos i).val) ∧
    (∀ i, rowBit k r i = (v i).val) ∧ rowMode k r = m.val
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rowState
    rw [hc]
    have he := layerGapConfigEquiv_state (layerGapConfigEquiv k q n c)
    rw [Equiv.symm_apply_apply] at he
    exact he.symm
  · intro i
    unfold rowPos
    rw [hc]
    have he := layerGapConfigEquiv_pos (layerGapConfigEquiv k q n c) i
    rw [Equiv.symm_apply_apply] at he
    exact he.symm
  · intro i
    unfold rowBit
    rw [hbuf]
    exact headRadixValue_digit (by decide) v i
  · unfold rowMode
    rw [htail, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- Decode the four numerical marks to tape symbols (Holzer, Lemma 7). -/
def markDecode (i : Fin 4) : HolzerTapeSym Bool :=
  if i.val = 0 then HolzerTapeSym.left
  else if i.val = 1 then HolzerTapeSym.right
  else HolzerTapeSym.letter (decide (i.val = 3))

/-- Encode a boundary mark or an interior buffered bit (Holzer, Lemma 7). -/
def markDigit (n p b : ℕ) : ℕ :=
  if p = 0 then 0 else if p = n + 1 then 1 else b + 2

/-- Encode one tape cell as a four-valued digit (Holzer, Lemma 7). -/
def viewDigit {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (i : Fin k) : Fin 4 := by
  refine ⟨markDigit n (c.pos i).val (v i).val, ?_⟩
  unfold markDigit
  by_cases hzero : (c.pos i).val = 0
  · simp [hzero]
  · by_cases hright : (c.pos i).val = n + 1
    · simp [hright]
    · have hb := (v i).isLt
      rw [ite_eq_right hzero, ite_eq_right hright]
      omega

/-- Decoding a view digit recovers the buffered tape symbol (Holzer, Lemma 7). -/
theorem viewDigit_exact {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (i : Fin k) :
    markDecode (viewDigit c v i) = layerGapBufferedView c v i := by
  unfold markDecode layerGapBufferedView
  change
    (if markDigit n (c.pos i).val (v i).val = 0 then HolzerTapeSym.left else
      if markDigit n (c.pos i).val (v i).val = 1 then HolzerTapeSym.right else
        HolzerTapeSym.letter
          (decide (markDigit n (c.pos i).val (v i).val = 3))) = _
  by_cases hzero : (c.pos i).val = 0
  · simp [markDigit, hzero]
  · by_cases hright : (c.pos i).val = n + 1
    · simp [markDigit, hright]
    · have he : ((v i).val + 2 = 3) ↔ (v i).val = 1 := by omega
      simp [markDigit, hzero, hright, he]

/-- Arithmetic index of a state-and-view transition-table entry (Holzer, Lemma 7). -/
def tableIndex (k n r : ℕ) : ℕ :=
  digitSum 4 (fun i : Fin k =>
    markDigit n (rowPos k n r i) (rowBit k r i)) + 4^k * rowState k n r

/-- Read a fixed transition table at a decoded state and view (Holzer, Lemma 7). -/
def viewTable {k q : ℕ} (F : Fin q → HolzerView Bool k → ℕ)
    (t : Fin (q * 4^k)) : ℕ :=
  let a := (finProdFinEquiv : Fin q × Fin (4^k) ≃ Fin (q * 4^k)).symm t
  F a.1 (fun i =>
    markDecode ((layerGapDigitsEquiv 4 k (by decide)).symm a.2 i))

/-- Total transition-table lookup with zero default (Holzer, Lemma 7). -/
def tableLookup {k q : ℕ} (F : Fin q → HolzerView Bool k → ℕ)
    (n r : ℕ) : ℕ :=
  if ht : tableIndex k n r < q * 4^k then viewTable F ⟨_, ht⟩ else 0

/-- Fixed finite transition-table lookup is L-indexed (Holzer, Lemma 7). -/
theorem ixTable (h : HolzerIndexedArithmeticStatement) {r k q : ℕ}
    (F : Fin q → HolzerView Bool k → ℕ)
    {N R : (Fin r → ℕ) → ℕ}
    (hn : LIndexed r N) (hr : LIndexed r R) :
    LIndexed r (fun a => tableLookup F (N a) (R a)) := by
  have hv (i : Fin k) :
      LIndexed r (fun a =>
        markDigit (N a) (rowPos k (N a) (R a) i) (rowBit k (R a) i)) := by
    have hp := ixPos h hn hr i
    have hb := ixBit h hr i
    unfold markDigit
    exact ixEq h hp (ixConst (c := 0) h) (ixConst (c := 0) h)
      (ixEq h hp (ixAdd h hn (ixConst (c := 1) h))
        (ixConst (c := 1) h) (ixAdd h hb (ixConst (c := 2) h)))
  have hs := ixState (k := k) h hn hr
  have hd := ixDigits h (ixConst (c := 4) h) hv
  have hi : LIndexed r (fun a => tableIndex k (N a) (R a)) :=
    ixAdd h hd (ixMul h (ixConst (c := 4^k) h) hs)
  exact h.2.2.2.1 r (q * 4^k) _
    (fun t _ => viewTable F t) (fun _ => 0)
    hi (fun t => ixConst h) (ixConst h)

/-- The arithmetic table lookup agrees with the configuration view (Holzer, Lemma 7). -/
theorem table_slot {k q n : ℕ} (F : Fin q → HolzerView Bool k → ℕ)
    (c : HolzerConfig k q n) (v : Fin k → Fin 2) (m : Fin 2) :
    tableLookup F n (layerGapSlotEquiv k q n (.inr (c, v, m))).val =
      F c.state (layerGapBufferedView c v) := by
  let e := (finProdFinEquiv : Fin q × Fin (4^k) ≃ Fin (q * 4^k))
  let d := layerGapDigitsEquiv 4 k (by decide)
  let t := e (c.state, d (viewDigit c v))
  obtain ⟨hs, hp, hb, _hm⟩ := slot_decodes c v m
  have hi :
      tableIndex k n (layerGapSlotEquiv k q n (.inr (c, v, m))).val = t.val := by
    unfold tableIndex
    rw [hs]
    have he :
        (fun i : Fin k =>
          markDigit n
            (rowPos k n (layerGapSlotEquiv k q n (.inr (c, v, m))).val i)
            (rowBit k (layerGapSlotEquiv k q n (.inr (c, v, m))).val i)) =
        fun i => (viewDigit c v i).val := by
      funext i
      rw [hp i, hb i]
      rfl
    rw [he]
    rfl
  unfold tableLookup
  rw [hi, dite_eq_left t.isLt]
  change viewTable F t = _
  unfold viewTable
  change F (e.symm t).1
    (fun i => markDecode (d.symm (e.symm t).2 i)) = _
  rw [show e.symm t = (c.state, d (viewDigit c v)) from e.symm_apply_apply _]
  change F c.state
    (fun i => markDecode (d.symm (d (viewDigit c v)) i)) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (F c.state) (funext (viewDigit_exact c v))

end
end Agafonov.Holzer

