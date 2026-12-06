module
public import Agafonov.Holzer.UnaryPassTrans
public import Agafonov.Holzer.UnaryRMAsg
@[expose] public section

/-!
# General affine digit passes (Theorem 17, register layer)

A two-slot pass evaluating `F = p1 * x1 + p2 * x2 + c0 - (m1 * x1 + m2 * x2 + K)` digit by
digit with a carry stored with the offset `K`.  After the pass the carry register holds
`C` with `F = X + (C - K) * B^w`, where `X < B^w` is the low part of `F`; in write mode slot 1 is
replaced by `X`, in read-only mode both slots are unchanged.  The one-slot variant is obtained
with `x2 = 0`.
-/

namespace Agafonov.Holzer.Aff

open Finset

def gE (B K p1 m1 p2 m2 a b c : ℕ) : ℕ := (p1 * a + p2 * b + c + K * B) - (K + m1 * a + m2 * b)

theorem gE_le {B : ℕ} (hB : 0 < B) {K m1 m2 : ℕ} (hm : m1 + m2 ≤ K) {a b : ℕ} (ha : a < B)
    (hb : b < B) (p1 p2 c : ℕ) :
    K + m1 * a + m2 * b ≤ p1 * a + p2 * b + c + K * B := by
  obtain ⟨t, ht⟩ : ∃ t, K = m1 + m2 + t := ⟨K - (m1 + m2), by omega⟩
  subst ht
  have h1 : m1 * a + m1 ≤ m1 * B := by nlinarith
  have h2 : m2 * b + m2 ≤ m2 * B := by nlinarith
  have h3 : t ≤ t * B := Nat.le_mul_of_pos_right t hB
  nlinarith

theorem gE_div_le {B : ℕ} (hB : 0 < B) {K p1 p2 m1 m2 : ℕ} (hp : p1 + p2 ≤ K)
    (hm : m1 + m2 ≤ K) {a b c : ℕ} (ha : a < B) (hb : b < B) (hc : c ≤ 2 * K) :
    gE B K p1 m1 p2 m2 a b c / B ≤ 2 * K := by
  have hle := gE_le hB hm ha hb p1 p2 c
  apply Nat.div_le_of_le_mul
  unfold gE
  obtain ⟨t, ht⟩ : ∃ t, K = p1 + p2 + t := ⟨K - (p1 + p2), by omega⟩
  have h1 : p1 * a + p1 ≤ p1 * B := by nlinarith
  have h2 : p2 * b + p2 ≤ p2 * B := by nlinarith
  have h3 : t ≤ t * B := Nat.le_mul_of_pos_right t hB
  have h4 : K * B = p1 * B + p2 * B + t * B := by rw [ht]; ring
  have h5 : 2 * K * B = 2 * (K * B) := by ring
  rw [mul_comm B (2 * K), h5]
  omega

def gC (B K p1 m1 p2 m2 c0 x1 x2 : ℕ) : ℕ → ℕ
  | 0 => c0
  | n + 1 => gE B K p1 m1 p2 m2 (dg B x1 n) (dg B x2 n) (gC B K p1 m1 p2 m2 c0 x1 x2 n) / B

def gD (B K p1 m1 p2 m2 c0 x1 x2 n : ℕ) : ℕ :=
  gE B K p1 m1 p2 m2 (dg B x1 n) (dg B x2 n) (gC B K p1 m1 p2 m2 c0 x1 x2 n) % B

theorem gD_lt {B : ℕ} (hB : 0 < B) (K p1 m1 p2 m2 c0 x1 x2 n : ℕ) :
    gD B K p1 m1 p2 m2 c0 x1 x2 n < B := Nat.mod_lt _ hB

theorem g_digit {B : ℕ} (hB : 0 < B) {K p1 p2 m1 m2 : ℕ} (hm : m1 + m2 ≤ K) (c0 x1 x2 n : ℕ) :
    B * gC B K p1 m1 p2 m2 c0 x1 x2 (n + 1) + gD B K p1 m1 p2 m2 c0 x1 x2 n + K
      + m1 * dg B x1 n + m2 * dg B x2 n
      = p1 * dg B x1 n + p2 * dg B x2 n + gC B K p1 m1 p2 m2 c0 x1 x2 n + K * B := by
  have hle := gE_le hB hm (dg_lt hB x1 n) (dg_lt hB x2 n) p1 p2
    (gC B K p1 m1 p2 m2 c0 x1 x2 n)
  have h := Nat.div_add_mod (gE B K p1 m1 p2 m2 (dg B x1 n) (dg B x2 n)
    (gC B K p1 m1 p2 m2 c0 x1 x2 n)) B
  have hE : gE B K p1 m1 p2 m2 (dg B x1 n) (dg B x2 n) (gC B K p1 m1 p2 m2 c0 x1 x2 n)
      + (K + m1 * dg B x1 n + m2 * dg B x2 n)
      = p1 * dg B x1 n + p2 * dg B x2 n + gC B K p1 m1 p2 m2 c0 x1 x2 n + K * B := by
    unfold gE; omega
  show B * (gE B K p1 m1 p2 m2 (dg B x1 n) (dg B x2 n) (gC B K p1 m1 p2 m2 c0 x1 x2 n) / B)
    + gE B K p1 m1 p2 m2 (dg B x1 n) (dg B x2 n) (gC B K p1 m1 p2 m2 c0 x1 x2 n) % B + K
    + m1 * dg B x1 n + m2 * dg B x2 n = _
  omega

theorem g_sum {B : ℕ} (hB : 0 < B) {K p1 p2 m1 m2 : ℕ} (hm : m1 + m2 ≤ K) (c0 x1 x2 n : ℕ) :
    ∑ l ∈ range n, gD B K p1 m1 p2 m2 c0 x1 x2 l * B ^ l
      + gC B K p1 m1 p2 m2 c0 x1 x2 n * B ^ n
      + m1 * (x1 % B ^ n) + m2 * (x2 % B ^ n) + K
      = p1 * (x1 % B ^ n) + p2 * (x2 % B ^ n) + c0 + K * B ^ n := by
  induction n with
  | zero => simp [gC, Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, mod_pow_succ', mod_pow_succ']
    have h := g_digit hB hm (p1 := p1) (p2 := p2) c0 x1 x2 n
    have h' := congrArg (· * B ^ n) h
    have e : B ^ (n + 1) = B ^ n * B := pow_succ _ _
    rw [e]
    nlinarith [h', ih]

theorem g_carry_le {B : ℕ} (hB : 0 < B) {K p1 p2 m1 m2 : ℕ} (hp : p1 + p2 ≤ K)
    (hm : m1 + m2 ≤ K) {c0 : ℕ} (hc0 : c0 ≤ 2 * K) (x1 x2 : ℕ) :
    ∀ n, gC B K p1 m1 p2 m2 c0 x1 x2 n ≤ 2 * K := by
  intro n
  induction n with
  | zero => exact hc0
  | succ n ih => exact gE_div_le hB hp hm (dg_lt hB x1 n) (dg_lt hB x2 n) ih

theorem g_final {B w : ℕ} (hB : 0 < B) {K p1 p2 m1 m2 : ℕ} (hm : m1 + m2 ≤ K) (c0 : ℕ)
    {x1 x2 : ℕ} (hx1 : x1 < B ^ w) (hx2 : x2 < B ^ w) :
    ∑ l ∈ range w, gD B K p1 m1 p2 m2 c0 x1 x2 l * B ^ l < B ^ w ∧
    ∑ l ∈ range w, gD B K p1 m1 p2 m2 c0 x1 x2 l * B ^ l
      + gC B K p1 m1 p2 m2 c0 x1 x2 w * B ^ w + m1 * x1 + m2 * x2 + K
      = p1 * x1 + p2 * x2 + c0 + K * B ^ w := by
  have h := g_sum hB hm (p1 := p1) (p2 := p2) c0 x1 x2 w
  rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at h
  exact ⟨sum_digits_lt hB (d := fun l => gD B K p1 m1 p2 m2 c0 x1 x2 l)
    (fun l => gD_lt hB K p1 m1 p2 m2 c0 x1 x2 l) w, h⟩

end Agafonov.Holzer.Aff
