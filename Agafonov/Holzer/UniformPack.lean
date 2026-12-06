module
public import Agafonov.Holzer.UniformCursorMachine
@[expose] public section

/-!
# Mixed-radix packing and arithmetic tape reading

Positions of the heads and the tuple tape are handled arithmetically so that a
machine step becomes a register-computable function (Holzer, Lemma 7).
-/

namespace Agafonov.Holzer

open scoped BigOperators

section Pack

/-- Digits `p h` in radix `R`, least significant first. -/
def packDigits {k : ℕ} (R : ℕ) (p : Fin k → ℕ) : ℕ := ∑ h : Fin k, R ^ h.val * p h

theorem packDigits_succ {k : ℕ} (R : ℕ) (p : Fin (k + 1) → ℕ) :
    packDigits R p = p 0 + R * packDigits R (fun h : Fin k => p h.succ) := by
  unfold packDigits
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem packDigits_lt {R : ℕ} :
    ∀ {k : ℕ} (p : Fin k → ℕ), (∀ h, p h < R) → packDigits R p < R ^ k := by
  intro k
  induction k with
  | zero => intro p _; simp [packDigits]
  | succ k ih =>
      intro p hp
      rw [packDigits_succ]
      have h1 := ih (fun h : Fin k => p h.succ) (fun h => hp _)
      have h0 := hp 0
      have h2 : R * (packDigits R (fun h : Fin k => p h.succ) + 1) ≤ R * R ^ k :=
        Nat.mul_le_mul_left R h1
      rw [pow_succ']
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega

theorem packDigits_digit {R : ℕ} (hR : 0 < R) :
    ∀ {k : ℕ} (p : Fin k → ℕ), (∀ h, p h < R) → ∀ j : Fin k,
      packDigits R p / R ^ j.val % R = p j := by
  intro k
  induction k with
  | zero => intro p _ j; exact j.elim0
  | succ k ih =>
      intro p hp j
      rw [packDigits_succ]
      induction j using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, pow_zero, Nat.div_one]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp 0)]
      | succ j =>
          have hdiv : (p 0 + R * packDigits R (fun h : Fin k => p h.succ)) / R ^ (j.val + 1)
              = packDigits R (fun h : Fin k => p h.succ) / R ^ j.val := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            congr 1
            rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt (hp 0), zero_add]
          rw [Fin.val_succ, hdiv]
          exact ih (fun h => p h.succ) (fun h => hp _) j

/-- A state below `q` and packed digits decode again. -/
theorem state_pack_mod {q : ℕ} (s X : ℕ) (hs : s < q) :
    (s + q * X) % q = s := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem state_pack_div {q : ℕ} (hq : 0 < q) (s X : ℕ) (hs : s < q) :
    (s + q * X) / q = X := by
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hs, zero_add]

theorem state_pack_lt {q : ℕ} (s X B : ℕ) (hs : s < q) (hX : X < B) :
    s + q * X < q * B := by
  have : q * (X + 1) ≤ q * B := Nat.mul_le_mul_left q hX
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

end Pack

section Codes

/-- Numerical code of a tape symbol. -/
def symCode : HolzerTapeSym Bool → ℕ
  | .left => 0
  | .letter true => 1
  | .letter false => 2
  | .right => 3

/-- Tape symbol of a numerical code. -/
def symOfCode (n : ℕ) : HolzerTapeSym Bool :=
  if n = 0 then .left else if n = 1 then .letter true
  else if n = 2 then .letter false else .right

theorem symOfCode_symCode (s : HolzerTapeSym Bool) : symOfCode (symCode s) = s := by
  cases s with
  | left => simp [symCode, symOfCode]
  | right => simp [symCode, symOfCode]
  | letter a => cases a <;> simp [symCode, symOfCode]

theorem symCode_lt (s : HolzerTapeSym Bool) : symCode s < 4 := by
  cases s with
  | left => simp [symCode]
  | right => simp [symCode]
  | letter a => cases a <;> simp [symCode]

/-- Numerical code of a head direction. -/
def dirCode : HolzerDir → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

/-- Head direction of a numerical code. -/
def dirOfCode (n : ℕ) : HolzerDir :=
  if n = 0 then .left else if n = 1 then .stay else .right

theorem dirOfCode_dirCode (m : HolzerDir) : dirOfCode (dirCode m) = m := by
  cases m <;> simp [dirCode, dirOfCode]

end Codes

section Tape

variable {r : ℕ}

/-- The length of the `j`-th unary field including its terminator, or zero beyond the tuple. -/
def tupleTerm (b : Fin r → ℕ) (j : ℕ) : ℕ := if h : j < r then b ⟨j, h⟩ + 1 else 0

theorem uniformTupleBefore_succ' (b : Fin r → ℕ) (j : ℕ) :
    uniformTupleBefore b (j + 1) = uniformTupleBefore b j + tupleTerm b j := by
  simp [uniformTupleBefore, Finset.sum_range_succ, tupleTerm]

/-- Arithmetic code of the symbol at absolute position `p` of the tuple tape:
`0` left marker, `1` letter true, `2` letter false, `3` right marker. -/
def tapeV (b : Fin r → ℕ) (p : ℕ) : ℕ :=
  3 * (if p = uniformTupleBefore b r + 1 then 1 else 0) +
    (1 - (if p = 0 then 1 else 0) - (if p = uniformTupleBefore b r + 1 then 1 else 0)) *
      (1 + (if 0 < ∑ i : Fin r, (if p = uniformTupleBefore b (i.val + 1) then 1 else 0)
        then 1 else 0))

theorem term_eq (b : Fin r → ℕ) (j : Fin r) (off : ℕ) (hoff : off ≤ b j) (i : Fin r)
    (h : 1 + uniformTupleBefore b j.val + off = uniformTupleBefore b (i.val + 1)) :
    i = j ∧ off = b j := by
  have hi : (⟨.field i, b i⟩ : UniformTupleCursor r).Valid b := by
    show b i ≤ b i
    exact le_rfl
  have hj : (⟨.field j, off⟩ : UniformTupleCursor r).Valid b := by
    show off ≤ b j
    exact hoff
  have hpos : (⟨.field j, off⟩ : UniformTupleCursor r).pos b =
      (⟨.field i, b i⟩ : UniformTupleCursor r).pos b := by
    show 1 + uniformTupleBefore b j.val + off = 1 + uniformTupleBefore b i.val + b i
    rw [h, uniformTupleBefore_afterField]
    omega
  have := UniformTupleCursor.pos_injective hj hi hpos
  simp only [UniformTupleCursor.mk.injEq, UniformTupleSlot.field.injEq] at this
  obtain ⟨h1, h2⟩ := this
  subst h1
  exact ⟨rfl, h2⟩

theorem tapeV_sym (b : Fin r → ℕ) (c : UniformTupleCursor r) (hc : c.Valid b) :
    tapeV b (c.pos b) = symCode (c.sym b) := by
  have hlen := uniformTupleBefore_total b
  cases c with
  | mk slot off =>
      cases slot with
      | left =>
          have ho : off = 0 := hc
          subst ho
          simp [tapeV, UniformTupleCursor.pos, UniformTupleCursor.sym, symCode]
      | right =>
          simp [tapeV, UniformTupleCursor.pos, UniformTupleCursor.sym, symCode, hlen]
      | field j =>
          have hoff : off ≤ b j := hc
          have hle := UniformTupleCursor.field_pos_le_length b j off hoff
          have hp : (UniformTupleCursor.mk (.field j) off).pos b =
              1 + uniformTupleBefore b j.val + off := rfl
          rw [hp]
          have h0 : ¬ (1 + uniformTupleBefore b j.val + off = 0) := by omega
          have hL : ¬ (1 + uniformTupleBefore b j.val + off = uniformTupleBefore b r + 1) := by
            omega
          have hsym : (UniformTupleCursor.mk (.field j) off).sym b =
              .letter (decide (off < b j)) := rfl
          rw [hsym]
          unfold tapeV
          rw [ite_eq_right h0, ite_eq_right hL]
          by_cases hlt : off < b j
          · have hsum : (∑ i : Fin r, (if 1 + uniformTupleBefore b j.val + off =
                uniformTupleBefore b (i.val + 1) then 1 else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              rw [ite_eq_right]
              intro h
              have := (term_eq b j off hoff i h).2
              omega
            rw [hsum]
            simp [hlt, symCode]
          · have hoe : off = b j := by omega
            have hterm : 1 + uniformTupleBefore b j.val + off =
                uniformTupleBefore b (j.val + 1) := by
              rw [uniformTupleBefore_afterField]
              omega
            have hpos : 0 < ∑ i : Fin r, (if 1 + uniformTupleBefore b j.val + off =
                uniformTupleBefore b (i.val + 1) then 1 else 0) := by
              rw [Nat.pos_iff_ne_zero]
              intro h0
              rw [Finset.sum_eq_zero_iff] at h0
              have h1 := h0 j (Finset.mem_univ j)
              simp [hterm] at h1
            rw [ite_eq_left hpos]
            simp [hlt, symCode]

end Tape

end Agafonov.Holzer
