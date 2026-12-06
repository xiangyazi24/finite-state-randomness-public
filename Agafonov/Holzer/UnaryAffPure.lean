module
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Pure digit-stream arithmetic

Base-`B` digit streams (low digit first) for the unary simulator: affine streams with
carries, digit comparison, subtraction with borrow, Hensel (exact) division by a number
coprime to `B`, and the pop/push iteration of a slot.
-/

namespace Agafonov.Holzer.Aff

open Finset

def dg (B x i : ℕ) : ℕ := x / B ^ i % B

theorem dg_lt {B : ℕ} (hB : 0 < B) (x i : ℕ) : dg B x i < B := Nat.mod_lt _ hB

theorem mod_pow_succ' (B x n : ℕ) : x % B ^ (n + 1) = x % B ^ n + B ^ n * dg B x n :=
  Nat.mod_pow_succ

theorem sum_dg {B : ℕ} (x n : ℕ) :
    ∑ l ∈ range n, dg B x l * B ^ l = x % B ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, mod_pow_succ']; ring

theorem sum_digits_lt {B : ℕ} (_hB : 0 < B) {d : ℕ → ℕ} (hd : ∀ l, d l < B) (n : ℕ) :
    ∑ l ∈ range n, d l * B ^ l < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : d n + 1 ≤ B := hd n
    have h2 : (d n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ h1
    nlinarith

/-! ### affine streams -/

def affC (B a1 a2 c0 x1 x2 : ℕ) : ℕ → ℕ
  | 0 => c0
  | n + 1 => (a1 * dg B x1 n + a2 * dg B x2 n + affC B a1 a2 c0 x1 x2 n) / B

def affD (B a1 a2 c0 x1 x2 n : ℕ) : ℕ :=
  (a1 * dg B x1 n + a2 * dg B x2 n + affC B a1 a2 c0 x1 x2 n) % B

theorem affD_lt {B : ℕ} (hB : 0 < B) (a1 a2 c0 x1 x2 n : ℕ) :
    affD B a1 a2 c0 x1 x2 n < B := Nat.mod_lt _ hB

theorem aff_sum {B : ℕ} (_hB : 0 < B) (a1 a2 c0 x1 x2 n : ℕ) :
    ∑ l ∈ range n, affD B a1 a2 c0 x1 x2 l * B ^ l + affC B a1 a2 c0 x1 x2 n * B ^ n
      = c0 + a1 * (x1 % B ^ n) + a2 * (x2 % B ^ n) := by
  induction n with
  | zero => simp [affC, Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, mod_pow_succ', mod_pow_succ']
    have h := Nat.div_add_mod (a1 * dg B x1 n + a2 * dg B x2 n + affC B a1 a2 c0 x1 x2 n) B
    have e : affD B a1 a2 c0 x1 x2 n * B ^ n + affC B a1 a2 c0 x1 x2 (n + 1) * B ^ (n + 1)
        = B ^ n * (a1 * dg B x1 n + a2 * dg B x2 n + affC B a1 a2 c0 x1 x2 n) := by
      conv_rhs => rw [← h]
      simp only [affD, affC]
      ring
    linarith [e, ih]

theorem aff_carry_le {B : ℕ} (hB : 0 < B) (a1 a2 c0 x1 x2 : ℕ) (hc : c0 ≤ a1 + a2) :
    ∀ n, affC B a1 a2 c0 x1 x2 n ≤ a1 + a2 := by
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    show (a1 * dg B x1 n + a2 * dg B x2 n + affC B a1 a2 c0 x1 x2 n) / B ≤ a1 + a2
    apply Nat.div_le_of_le_mul
    have h1 : dg B x1 n + 1 ≤ B := dg_lt hB x1 n
    have h2 : dg B x2 n + 1 ≤ B := dg_lt hB x2 n
    have h3 := Nat.mul_le_mul_left a1 h1
    have h4 := Nat.mul_le_mul_left a2 h2
    nlinarith

/-! ### comparison of digit streams -/

def cmp3 (a b : ℕ) : ℕ := if a < b then 0 else if a = b then 1 else 2

def cmpNext (c dp dq : ℕ) : ℕ := if dp < dq then 0 else if dq < dp then 2 else c

def cmpS (dP dQ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => cmpNext (cmpS dP dQ n) (dP n) (dQ n)

theorem cmpS_spec {B : ℕ} (hB : 0 < B) {dP dQ : ℕ → ℕ} (hP : ∀ l, dP l < B)
    (hQ : ∀ l, dQ l < B) (n : ℕ) :
    cmpS dP dQ n = cmp3 (∑ l ∈ range n, dP l * B ^ l) (∑ l ∈ range n, dQ l * B ^ l) := by
  induction n with
  | zero => simp [cmpS, cmp3]
  | succ n ih =>
    have sP := sum_digits_lt hB hP n
    have sQ := sum_digits_lt hB hQ n
    have hpos : 0 < B ^ n := pow_pos hB n
    have z1 := Nat.zero_le (∑ l ∈ range n, dP l * B ^ l)
    have z2 := Nat.zero_le (∑ l ∈ range n, dQ l * B ^ l)
    show cmpNext (cmpS dP dQ n) (dP n) (dQ n) = _
    rw [ih, sum_range_succ, sum_range_succ]
    unfold cmpNext cmp3
    by_cases h1 : dP n < dQ n
    · have : (dP n + 1) * B ^ n ≤ dQ n * B ^ n := Nat.mul_le_mul_right _ h1
      rw [ite_eq_left h1, ite_eq_left]
      nlinarith
    · by_cases h2 : dQ n < dP n
      · have : (dQ n + 1) * B ^ n ≤ dP n * B ^ n := Nat.mul_le_mul_right _ h2
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right, ite_eq_right]
        · nlinarith
        · nlinarith
      · have h3 : dP n = dQ n := by omega
        rw [ite_eq_right h1, ite_eq_right h2, h3]
        by_cases h4 : (∑ l ∈ range n, dP l * B ^ l) < ∑ l ∈ range n, dQ l * B ^ l
        · rw [ite_eq_left h4, ite_eq_left]; omega
        · by_cases h5 : (∑ l ∈ range n, dP l * B ^ l) = ∑ l ∈ range n, dQ l * B ^ l
          · rw [ite_eq_right h4, ite_eq_left h5, ite_eq_right, ite_eq_left]
            · omega
            · omega
          · rw [ite_eq_right h4, ite_eq_right h5, ite_eq_right, ite_eq_right]
            · omega
            · omega

/-! ### subtraction with borrow -/

def brw (dP dQ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if dP n < dQ n + brw dP dQ n then 1 else 0

def subd (B : ℕ) (dP dQ : ℕ → ℕ) (n : ℕ) : ℕ := (dP n + B - (dQ n + brw dP dQ n)) % B

theorem brw_le (dP dQ : ℕ → ℕ) (n : ℕ) : brw dP dQ n ≤ 1 := by
  cases n with
  | zero => simp [brw]
  | succ n => unfold brw; split_ifs <;> omega

theorem subd_lt {B : ℕ} (hB : 0 < B) (dP dQ : ℕ → ℕ) (n : ℕ) : subd B dP dQ n < B :=
  Nat.mod_lt _ hB

theorem sub_digit {B : ℕ} (hB : 0 < B) {dP dQ : ℕ → ℕ} (hP : ∀ l, dP l < B)
    (hQ : ∀ l, dQ l < B) (n : ℕ) :
    dP n + B * brw dP dQ (n + 1) = dQ n + brw dP dQ n + subd B dP dQ n := by
  have hb := brw_le dP dQ n
  have h1 := hP n
  have h2 := hQ n
  have hlt : dP n + B - (dQ n + brw dP dQ n) < B ∨ B ≤ dP n + B - (dQ n + brw dP dQ n) := by omega
  unfold subd
  show dP n + B * (if dP n < dQ n + brw dP dQ n then 1 else 0) = _
  by_cases h : dP n < dQ n + brw dP dQ n
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ite_eq_right h]
    have : dP n + B - (dQ n + brw dP dQ n) = (dP n - (dQ n + brw dP dQ n)) + B := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem sub_sum {B : ℕ} (hB : 0 < B) {dP dQ : ℕ → ℕ} (hP : ∀ l, dP l < B)
    (hQ : ∀ l, dQ l < B) (n : ℕ) :
    ∑ l ∈ range n, dP l * B ^ l + brw dP dQ n * B ^ n
      = ∑ l ∈ range n, dQ l * B ^ l + ∑ l ∈ range n, subd B dP dQ l * B ^ l := by
  induction n with
  | zero => simp [brw]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have h := sub_digit hB hP hQ n
    have e : dP n * B ^ n + brw dP dQ (n + 1) * B ^ (n + 1)
        = (dQ n + brw dP dQ n + subd B dP dQ n) * B ^ n := by
      rw [← h]; ring
    nlinarith [e, ih]

/-! ### Hensel division -/

def henQ (B D inv c x : ℕ) : ℕ := ((x + B * D - c) % B * inv) % B

def henN (B D inv c x : ℕ) : ℕ := (D * henQ B D inv c x + c) / B

def henC (B D inv : ℕ) (xs : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => henN B D inv (henC B D inv xs n) (xs n)

def henq (B D inv : ℕ) (xs : ℕ → ℕ) (n : ℕ) : ℕ := henQ B D inv (henC B D inv xs n) (xs n)

theorem henQ_lt {B : ℕ} (hB : 0 < B) (D inv c x : ℕ) : henQ B D inv c x < B :=
  Nat.mod_lt _ hB

theorem hen_step {B D inv : ℕ} (hB : 2 ≤ B) (hinv : D * inv % B = 1) {c x : ℕ}
    (hx : x < B) (hc : c < D) :
    B * henN B D inv c x + x = D * henQ B D inv c x + c := by
  have hB0 : 0 < B := by omega
  have hr : (x + B * D - c) % B ≡ x + B * D - c [MOD B] := Nat.mod_modEq _ _
  have hq : henQ B D inv c x ≡ (x + B * D - c) % B * inv [MOD B] := Nat.mod_modEq _ _
  have hDi : D * inv ≡ 1 [MOD B] := by
    unfold Nat.ModEq; rw [hinv, Nat.mod_eq_of_lt (by omega : 1 < B)]
  have h1 : D * henQ B D inv c x ≡ D * ((x + B * D - c) % B * inv) [MOD B] := hq.mul_left D
  have h2 : D * ((x + B * D - c) % B * inv) = (D * inv) * ((x + B * D - c) % B) := by ring
  have h3 : (D * inv) * ((x + B * D - c) % B) ≡ 1 * ((x + B * D - c) % B) [MOD B] :=
    hDi.mul_right _
  rw [one_mul] at h3
  have h4 : D * henQ B D inv c x ≡ x + B * D - c [MOD B] := by
    rw [h2] at h1
    exact h1.trans (h3.trans hr)
  have hcle : c ≤ x + B * D := by nlinarith
  have h5 : D * henQ B D inv c x + c ≡ x + B * D [MOD B] := by
    have := h4.add_right c
    rwa [Nat.sub_add_cancel hcle] at this
  have h6 : x + B * D ≡ x [MOD B] := by
    unfold Nat.ModEq
    rw [mul_comm B D, Nat.add_mul_mod_self_right]
  have h7 := h5.trans h6
  have h8 : (D * henQ B D inv c x + c) % B = x := by
    have := h7; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hx]
  have h9 := Nat.div_add_mod (D * henQ B D inv c x + c) B
  rw [h8] at h9
  unfold henN
  exact h9

theorem henN_lt {B D inv : ℕ} (hB : 0 < B) {c x : ℕ} (hc : c < D) :
    henN B D inv c x < D := by
  unfold henN
  apply Nat.div_lt_of_lt_mul
  have h1 := henQ_lt hB D inv c x
  have h2 : henQ B D inv c x + 1 ≤ B := h1
  have h3 := Nat.mul_le_mul_left D h2
  nlinarith

theorem henC_lt {B D inv : ℕ} (hB : 0 < B) (hD : 0 < D) (xs : ℕ → ℕ) :
    ∀ n, henC B D inv xs n < D := by
  intro n
  induction n with
  | zero => exact hD
  | succ n ih => exact henN_lt hB ih

theorem hen_sum {B D inv : ℕ} (hB : 2 ≤ B) (hD : 0 < D) (hinv : D * inv % B = 1)
    {xs : ℕ → ℕ} (hx : ∀ l, xs l < B) (n : ℕ) :
    D * ∑ l ∈ range n, henq B D inv xs l * B ^ l
      = ∑ l ∈ range n, xs l * B ^ l + henC B D inv xs n * B ^ n := by
  induction n with
  | zero => simp [henC]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add]
    have h' : B * henC B D inv xs (n + 1) + xs n
        = D * henq B D inv xs n + henC B D inv xs n :=
      hen_step (c := henC B D inv xs n) hB hinv (hx n)
        (henC_lt (inv := inv) (by omega) hD xs n)
    have e : D * (henq B D inv xs n * B ^ n) + henC B D inv xs n * B ^ n
        = xs n * B ^ n + henC B D inv xs (n + 1) * B ^ (n + 1) := by
      calc D * (henq B D inv xs n * B ^ n) + henC B D inv xs n * B ^ n
          = (D * henq B D inv xs n + henC B D inv xs n) * B ^ n := by ring
        _ = (B * henC B D inv xs (n + 1) + xs n) * B ^ n := by rw [h']
        _ = _ := by ring
    nlinarith [e, ih]

theorem hen_final {B D inv w x : ℕ} (hB : 2 ≤ B) (hD : 0 < D) (hinv : D * inv % B = 1)
    (hcop : Nat.Coprime D B) (hx : x < B ^ w) :
    (henC B D inv (fun l => dg B x l) w = 0 ↔ D ∣ x) ∧
    (henC B D inv (fun l => dg B x l) w = 0 →
      ∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l = x / D) := by
  have hB0 : 0 < B := by omega
  have h := hen_sum (B := B) (D := D) (inv := inv) hB hD hinv
    (xs := fun l => dg B x l) (fun l => dg_lt hB0 x l) w
  rw [sum_dg, Nat.mod_eq_of_lt hx] at h
  have hc := henC_lt (inv := inv) hB0 hD (fun l => dg B x l) w
  constructor
  · constructor
    · intro h0
      rw [h0, zero_mul, add_zero] at h
      exact ⟨_, h.symm⟩
    · rintro ⟨m, hm⟩
      have h1 : D ∣ x + henC B D inv (fun l => dg B x l) w * B ^ w := by
        rw [← h]; exact dvd_mul_right _ _
      have h2 : D ∣ henC B D inv (fun l => dg B x l) w * B ^ w := by
        exact (Nat.dvd_add_right (⟨m, hm⟩ : D ∣ x)).mp h1
      have h3 := Nat.Coprime.dvd_of_dvd_mul_right (hcop.pow_right w) h2
      exact Nat.eq_zero_of_dvd_of_lt h3 hc
  · intro h0
    rw [h0, zero_mul, add_zero] at h
    generalize (∑ l ∈ range w, henq B D inv (fun l => dg B x l) l * B ^ l) = Q at h ⊢
    rw [← h]
    exact (Nat.mul_div_cancel_left _ hD).symm

theorem exists_inv {B D : ℕ} (hB : 2 ≤ B) (hcop : Nat.Coprime D B) :
    ∃ inv, D * inv % B = 1 := by
  have : NeZero B := ⟨by omega⟩
  refine ⟨(((ZMod.unitOfCoprime D hcop)⁻¹ : (ZMod B)ˣ) : ZMod B).val, ?_⟩
  have h : ((D * (((ZMod.unitOfCoprime D hcop)⁻¹ : (ZMod B)ˣ) : ZMod B).val : ℕ) : ZMod B)
      = ((1 : ℕ) : ZMod B) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime D hcop, Units.mul_inv]
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [Nat.mod_eq_of_lt (by omega : 1 < B)] at this
  exact this

/-! ### pop/push iteration of a slot -/

def slotAt (B M x : ℕ) (outs : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => slotAt B M x outs n / B + outs n * M

theorem slotAt_lt {B M x : ℕ} (_hB : 0 < B) (hx : x < B * M) {outs : ℕ → ℕ}
    (ho : ∀ l, outs l < B) (n : ℕ) : slotAt B M x outs n < B * M := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    show slotAt B M x outs n / B + outs n * M < B * M
    have h1 : slotAt B M x outs n / B < M := Nat.div_lt_of_lt_mul ih
    have h2 : outs n + 1 ≤ B := ho n
    have h3 := Nat.mul_le_mul_right M h2
    nlinarith

theorem slotAt_formula {B M w x : ℕ} (hB : 0 < B) (hw : 0 < w) (hM : M = B ^ (w - 1))
    (outs : ℕ → ℕ) :
    ∀ n ≤ w, slotAt B M x outs n = x / B ^ n + ∑ l ∈ range n, outs l * B ^ (w - n + l) := by
  intro n
  induction n with
  | zero => intro _; simp [slotAt]
  | succ n ih =>
    intro hn
    have hsum : ∑ l ∈ range n, outs l * B ^ (w - n + l)
        = B * ∑ l ∈ range n, outs l * B ^ (w - (n + 1) + l) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro l _
      have : w - n + l = (w - (n + 1) + l) + 1 := by omega
      rw [this, pow_succ]
      ring
    show slotAt B M x outs n / B + outs n * M = _
    rw [ih (by omega), hsum, Nat.add_mul_div_left _ _ hB, Nat.div_div_eq_div_mul,
      sum_range_succ, ← pow_succ]
    have : w - (n + 1) + n = w - 1 := by omega
    rw [this, hM]
    ring

theorem slotAt_dig {B M w x : ℕ} (hB : 0 < B) (hw : 0 < w) (hM : M = B ^ (w - 1))
    (outs : ℕ → ℕ) {n : ℕ} (hn : n < w) : slotAt B M x outs n % B = dg B x n := by
  rw [slotAt_formula hB hw hM outs n hn.le]
  have hsum : ∑ l ∈ range n, outs l * B ^ (w - n + l)
      = B * ∑ l ∈ range n, outs l * B ^ (w - (n + 1) + l) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    have : w - n + l = (w - (n + 1) + l) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [hsum, Nat.add_mul_mod_self_left]
  rfl

theorem slotAt_final {B M w x : ℕ} (hB : 0 < B) (hw : 0 < w) (hM : M = B ^ (w - 1))
    (outs : ℕ → ℕ) (hx : x < B ^ w) :
    slotAt B M x outs w = ∑ l ∈ range w, outs l * B ^ l := by
  rw [slotAt_formula hB hw hM outs w le_rfl, Nat.div_eq_of_lt hx]
  simp

end Agafonov.Holzer.Aff
