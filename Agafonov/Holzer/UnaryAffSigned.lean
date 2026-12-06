module
public import Agafonov.Holzer.UnaryAffPure
@[expose] public section

/-!
# Signed affine digit streams (pure part)

`x1 + (ap - am) * x2 + (c0 - K)` evaluated digit by digit with a carry stored with the offset
`K` (so that all registers are natural numbers).
-/

namespace Agafonov.Holzer.Aff

open Finset

def sgE (B K ap am x1 x2 n c : ℕ) : ℕ :=
  (dg B x1 n + ap * dg B x2 n + c + K * B) - (K + am * dg B x2 n)

def sgC (B K ap am c0 x1 x2 : ℕ) : ℕ → ℕ
  | 0 => c0
  | n + 1 => sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n) / B

def sgD (B K ap am c0 x1 x2 n : ℕ) : ℕ :=
  sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n) % B

theorem sgD_lt {B : ℕ} (hB : 0 < B) (K ap am c0 x1 x2 n : ℕ) :
    sgD B K ap am c0 x1 x2 n < B := Nat.mod_lt _ hB

theorem sg_digit {B : ℕ} (hB : 0 < B) {K ap am : ℕ} (hK : am ≤ K) (c0 x1 x2 n : ℕ) :
    B * sgC B K ap am c0 x1 x2 (n + 1) + sgD B K ap am c0 x1 x2 n + K + am * dg B x2 n
      = dg B x1 n + ap * dg B x2 n + sgC B K ap am c0 x1 x2 n + K * B := by
  have hd : dg B x2 n + 1 ≤ B := dg_lt hB x2 n
  have h1 : am * dg B x2 n + am ≤ am * B := by nlinarith
  have h2 : am * B ≤ K * B := Nat.mul_le_mul_right _ hK
  have hle : K + am * dg B x2 n ≤ dg B x1 n + ap * dg B x2 n + sgC B K ap am c0 x1 x2 n + K * B := by
    nlinarith
  have h := Nat.div_add_mod (sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n)) B
  have hE : sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n) + (K + am * dg B x2 n)
      = dg B x1 n + ap * dg B x2 n + sgC B K ap am c0 x1 x2 n + K * B := by
    unfold sgE; omega
  show B * (sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n) / B) + sgE B K ap am x1 x2 n
    (sgC B K ap am c0 x1 x2 n) % B + K + am * dg B x2 n = _
  omega

theorem sg_sum {B : ℕ} (hB : 0 < B) {K ap am : ℕ} (hK : am ≤ K) (c0 x1 x2 : ℕ) (n : ℕ) :
    ∑ l ∈ range n, sgD B K ap am c0 x1 x2 l * B ^ l + sgC B K ap am c0 x1 x2 n * B ^ n
      + am * (x2 % B ^ n) + K
      = x1 % B ^ n + ap * (x2 % B ^ n) + c0 + K * B ^ n := by
  induction n with
  | zero => simp [sgC, Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, mod_pow_succ', mod_pow_succ']
    have h := sg_digit hB hK (ap := ap) c0 x1 x2 n
    have h' := congrArg (· * B ^ n) h
    have e : B ^ (n + 1) = B ^ n * B := pow_succ _ _
    rw [e]
    nlinarith [h', ih]

theorem sg_le {B : ℕ} (hB : 2 ≤ B) {K ap am : ℕ} (hK : am ≤ K) (hKa : ap ≤ K)
    (hz : ap * am = 0) {c0 : ℕ} (hc0 : c0 ≤ 2 * K) (x1 x2 : ℕ) :
    ∀ n, sgC B K ap am c0 x1 x2 n ≤ 2 * K := by
  intro n
  induction n with
  | zero => exact hc0
  | succ n ih =>
    show sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n) / B ≤ 2 * K
    have hB0 : 0 < B := by omega
    have hd1 : dg B x1 n + 1 ≤ B := dg_lt hB0 x1 n
    have hd2 : dg B x2 n + 1 ≤ B := dg_lt hB0 x2 n
    have hlt : sgE B K ap am x1 x2 n (sgC B K ap am c0 x1 x2 n) < B * (2 * K + 1) := by
      unfold sgE
      have e : B * (2 * K + 1) = 2 * (K * B) + B := by ring
      rw [e]
      have h5 : 2 * K ≤ K * B := by nlinarith
      rcases Nat.mul_eq_zero.mp hz with h | h
      · subst h
        simp only [zero_mul]
        omega
      · subst h
        have h3 : ap * dg B x2 n ≤ K * dg B x2 n := Nat.mul_le_mul_right _ hKa
        have h4 : K * dg B x2 n + K ≤ K * B := by nlinarith
        simp only [zero_mul, add_zero]
        omega
    have := Nat.div_lt_of_lt_mul hlt
    omega

theorem sg_final {B w : ℕ} (hB : 0 < B) {K ap am : ℕ} (hK : am ≤ K) {c0 x1 x2 : ℕ}
    (hx2 : x2 < B ^ w) (hx1 : x1 < B ^ w)
    (hlo : am * x2 + K ≤ x1 + ap * x2 + c0)
    (hhi : x1 + ap * x2 + c0 < am * x2 + K + B ^ w) :
    sgC B K ap am c0 x1 x2 w = K ∧
    ∑ l ∈ range w, sgD B K ap am c0 x1 x2 l * B ^ l + am * x2 + K = x1 + ap * x2 + c0 := by
  have h := sg_sum hB hK (ap := ap) c0 x1 x2 w
  rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at h
  have hT := sum_digits_lt hB (d := fun l => sgD B K ap am c0 x1 x2 l)
    (fun l => sgD_lt hB K ap am c0 x1 x2 l) w
  have hP : 0 < B ^ w := pow_pos hB w
  generalize ∑ l ∈ range w, sgD B K ap am c0 x1 x2 l * B ^ l = T at h hT
  generalize sgC B K ap am c0 x1 x2 w = C at h
  have hCK : C = K := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : (C + 1) * B ^ w ≤ K * B ^ w := Nat.mul_le_mul_right _ hl
      nlinarith
    · have : (K + 1) * B ^ w ≤ C * B ^ w := Nat.mul_le_mul_right _ hl
      nlinarith
  subst hCK
  refine ⟨rfl, ?_⟩
  nlinarith

end Agafonov.Holzer.Aff
