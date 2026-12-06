module
public import Agafonov.Holzer.UnaryAlgHens
@[expose] public section

/-!
# Arithmetic of the rotate-and-divide pass (Theorem 17, upper bound)

Dividing `X + hi * B^w` exactly by `B^sh * dd` is done on the `w` low digits only: the low `sh`
digits of `X` are zero, so they are dropped one at a time and replaced, at the top, by the
low digits of `hi`; the Hensel pass then divides by `dd`.  `dvSl` is the content of the slot
after `i` rotations.
-/

namespace Agafonov.Holzer.Alg

open Finset

/-- The slot content after `i` rotations. -/
def dvSl (B x hi w i : ℕ) : ℕ := x / B ^ i + (hi % B ^ i) * B ^ (w - i)

theorem dv_div_aux (B i m T c u : ℕ) (hB : 0 < B) :
    (B * T + c * B ^ (m + 1)) / B + u * B ^ (i + m) = T + (c + B ^ i * u) * B ^ m := by
  have h : B * T + c * B ^ (m + 1) = B * (T + c * B ^ m) := by ring
  rw [h, Nat.mul_div_cancel_left _ hB]
  ring

/-- One rotation. -/
theorem dv_slot_step {B X hi w sh i : ℕ} (hB : 2 ≤ B) (hi' : i < sh) (hsw : sh ≤ w)
    (hd : B ^ sh ∣ X) :
    dvSl B X hi w i / B + (hi / B ^ i % B) * B ^ (w - 1) = dvSl B X hi w (i + 1) := by
  have hB0 : 0 < B := by omega
  obtain ⟨t, rfl⟩ := hd
  obtain ⟨k, hk⟩ : ∃ k, sh = i + 1 + k := ⟨sh - i - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, w = i + 1 + m := ⟨w - i - 1, by omega⟩
  have e1 : B ^ sh * t / B ^ i = B * (B ^ k * t) := by
    have h : B ^ sh * t = B ^ i * (B * (B ^ k * t)) := by rw [hk]; ring
    rw [h, Nat.mul_div_cancel_left _ (pow_pos hB0 i)]
  have e2 : B ^ sh * t / B ^ (i + 1) = B ^ k * t := by
    have h : B ^ sh * t = B ^ (i + 1) * (B ^ k * t) := by rw [hk]; ring
    rw [h, Nat.mul_div_cancel_left _ (pow_pos hB0 _)]
  have e3 : w - i = m + 1 := by omega
  have e4 : w - (i + 1) = m := by omega
  have e5 : w - 1 = i + m := by omega
  unfold dvSl
  rw [e1, e2, e3, e4, e5, Nat.mod_pow_succ]
  exact dv_div_aux B i m (B ^ k * t) (hi % B ^ i) (hi / B ^ i % B) hB0

theorem dv_lt_aux {B a b p m : ℕ} (ha : a < B ^ m) (hb : b < p) :
    a + b * B ^ m < p * B ^ m := by
  have h : (b + 1) * B ^ m ≤ p * B ^ m := Nat.mul_le_mul_right _ hb
  calc a + b * B ^ m < B ^ m + b * B ^ m := by omega
    _ = (b + 1) * B ^ m := by ring
    _ ≤ p * B ^ m := h

theorem dv_sl_lt {B X hi w i : ℕ} (hB : 2 ≤ B) (hiw : i ≤ w) (hX : X < B ^ w) :
    dvSl B X hi w i < B ^ w := by
  have hB0 : 0 < B := by omega
  have h1 : X / B ^ i < B ^ (w - i) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hB0 i)]
    have h : B ^ w = B ^ (w - i) * B ^ i := by rw [← pow_add]; congr 1; omega
    rw [← h]; exact hX
  have h2 := dv_lt_aux h1 (Nat.mod_lt hi (pow_pos hB0 i))
  unfold dvSl
  rwa [← pow_add, show i + (w - i) = w by omega] at h2

theorem dv_sl_zero (B X hi w : ℕ) : dvSl B X hi w 0 = X := by
  simp [dvSl, Nat.mod_one]

theorem dv_dvd {B X hi w sh dd q : ℕ} (hsw : sh ≤ w)
    (hdq : X + hi * B ^ w = B ^ sh * dd * q) : B ^ sh ∣ X := by
  have h1 : B ^ sh ∣ X + hi * B ^ w := ⟨dd * q, by rw [hdq]; ring⟩
  have h2 : B ^ sh ∣ hi * B ^ w := Dvd.dvd.mul_left (pow_dvd_pow B hsw) hi
  exact (Nat.dvd_add_left h2).mp h1

/-- After all rotations the Hensel input is the residue of the exact quotient by `B^sh`. -/
theorem dv_final {B X hi w sh dd q : ℕ} (hB : 2 ≤ B) (hsw : sh ≤ w) (hX : X < B ^ w)
    (hdd : 0 < dd) (hdq : X + hi * B ^ w = B ^ sh * dd * q) :
    ∃ Y, dvSl B X hi w sh = Y % B ^ w ∧ dd ∣ Y ∧ Y / dd = q := by
  have hB0 : 0 < B := by omega
  obtain ⟨t, ht⟩ := dv_dvd hsw hdq
  have hw : B ^ w = B ^ sh * B ^ (w - sh) := by rw [← pow_add]; congr 1; omega
  have hY : B ^ sh * (t + hi * B ^ (w - sh)) = B ^ sh * (dd * q) := by
    have h : B ^ sh * (t + hi * B ^ (w - sh)) = X + hi * B ^ w := by
      rw [ht, hw]; ring
    rw [h, hdq]; ring
  have hYq : t + hi * B ^ (w - sh) = dd * q := Nat.eq_of_mul_eq_mul_left (pow_pos hB0 sh) hY
  refine ⟨t + hi * B ^ (w - sh), ?_, ⟨q, hYq⟩, ?_⟩
  · have key : hi * B ^ (w - sh) = (B ^ sh * (hi / B ^ sh) + hi % B ^ sh) * B ^ (w - sh) := by
      rw [Nat.div_add_mod]
    have hsum : t + hi * B ^ (w - sh) = dvSl B X hi w sh + (hi / B ^ sh) * B ^ w := by
      unfold dvSl
      rw [ht, Nat.mul_div_cancel_left _ (pow_pos hB0 sh), key, hw]
      ring
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (dv_sl_lt hB hsw hX)]
  · rw [hYq]; exact Nat.mul_div_cancel_left _ hdd

end Agafonov.Holzer.Alg
