module
public import Agafonov.Algthermo.AffineSelection
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section

/-!
# Pulling back affine past coordinates

The order on affine forms is the eventual order of their tape addresses.
A lower coordinate expressed in terms of the top coordinate is a past
form, and its earlier reads can be recovered by composition. These are
the coordinate identities in note 35, §§3.2 and 3.4.1.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter

/-- Evaluate an integer affine form before clipping a negative address. -/
def integerAddress (a : AffineForm) (n : ℕ) : ℤ :=
  (a.slope : ℤ) * (n : ℤ) + a.offset

/-- The natural address is eventually the original integer address. -/
theorem eventually_cell_cast (a : AffineForm) :
    ∀ᶠ n in atTop, (a.cell n : ℤ) = integerAddress a n := by
  filter_upwards [eventually_ge_atTop a.offset.natAbs] with n hn
  have hstep : (1 : ℤ) ≤ a.slope := by exact_mod_cast a.positive
  have hn' : (a.offset.natAbs : ℤ) ≤ n := by exact_mod_cast hn
  have hmul : (n : ℤ) ≤ (a.slope : ℤ) * (n : ℤ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hstep (Int.natCast_nonneg n)
  change ((integerAddress a n).toNat : ℤ) = integerAddress a n
  apply Int.toNat_of_nonneg
  have hmin : -(a.offset.natAbs : ℤ) ≤ a.offset := by omega
  unfold integerAddress
  omega

/-- Distinct affine forms are distinguished by their slope and offset. -/
theorem affineForm_pair_injective :
    Function.Injective (fun a : AffineForm => (a.slope, a.offset)) := by
  rintro ⟨a, ha, b⟩ ⟨c, hc, d⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

/-- One form precedes another eventually when its slope is smaller, or
when the slopes coincide and its offset is smaller. -/
theorem eventually_integerAddress_lt {a b : AffineForm}
    (h : a.slope < b.slope ∨ a.slope = b.slope ∧ a.offset < b.offset) :
    ∀ᶠ n in atTop, integerAddress a n < integerAddress b n := by
  rcases h with hd | ⟨he, ho⟩
  · filter_upwards [eventually_ge_atTop (a.offset - b.offset).natAbs.succ] with n hn
    have hdCast : (a.slope : ℤ) < b.slope := by exact_mod_cast hd
    have hd' : (1 : ℤ) ≤ (b.slope : ℤ) - a.slope := by omega
    have hn' : ((a.offset - b.offset).natAbs : ℤ) + 1 ≤ n := by exact_mod_cast hn
    have hbd : a.offset - b.offset ≤ ((a.offset - b.offset).natAbs : ℤ) := by omega
    have H := mul_le_mul_of_nonneg_right hd' (Int.natCast_nonneg n)
    rw [one_mul, sub_mul] at H
    unfold integerAddress
    omega
  · exact Eventually.of_forall fun n => by simpa only [integerAddress, he, add_lt_add_iff_left] using ho

/-- A positive-slope rational past map has slope at most one. -/
theorem pastSlope_le_one (p : PastForm) : p.slope ≤ 1 :=
  p.below.elim le_of_lt fun h => le_of_eq h.1

/-- Composition preserves strictly earlier positive-slope affine forms. -/
def composePastForms (p q : PastForm) : PastForm where
  slope := p.slope * q.slope
  offset := p.slope * q.offset + p.offset
  positive := mul_pos p.positive q.positive
  below := by
    rcases p.below with hp | ⟨hp, ho⟩
    · exact Or.inl (calc
        p.slope * q.slope ≤ p.slope * 1 :=
          mul_le_mul_of_nonneg_left (pastSlope_le_one q) p.positive.le
        _ < 1 := by simpa only [mul_one] using hp)
    · rw [hp, one_mul, one_mul]
      rcases q.below with hq | ⟨hq, hqo⟩
      · exact Or.inl hq
      · exact Or.inr ⟨hq, add_neg hqo ho⟩

/-- The rational change of variables expressing the lower coordinate in
terms of the higher one. -/
def lowerPastForm (a b : AffineForm)
    (h : a.slope < b.slope ∨ a.slope = b.slope ∧ a.offset < b.offset) : PastForm where
  slope := (a.slope : ℚ) / (b.slope : ℚ)
  offset := (a.offset : ℚ) - ((a.slope : ℚ) / (b.slope : ℚ)) * (b.offset : ℚ)
  positive := div_pos (by exact_mod_cast a.positive) (by exact_mod_cast b.positive)
  below := by
    have hpos : (0 : ℚ) < b.slope := by exact_mod_cast b.positive
    rcases h with hlt | ⟨he, ho⟩
    · exact Or.inl ((div_lt_one hpos).mpr (by exact_mod_cast hlt))
    · rw [he, div_self hpos.ne', one_mul]
      exact Or.inr ⟨rfl, sub_neg.mpr (by exact_mod_cast ho)⟩

/-- The lower form applied to the address of the top form equals the
lower physical address once both integer forms are nonnegative. -/
theorem eventually_lowerPastForm_address {a b : AffineForm}
    (h : a.slope < b.slope ∨ a.slope = b.slope ∧ a.offset < b.offset) :
    ∀ᶠ n in atTop,
      (lowerPastForm a b h).slope * (b.cell n : ℚ) + (lowerPastForm a b h).offset =
        (a.cell n : ℚ) := by
  filter_upwards [eventually_cell_cast a, eventually_cell_cast b] with n ha hb
  unfold integerAddress at ha hb
  have ha' : (a.cell n : ℚ) = (a.slope : ℚ) * (n : ℚ) + (a.offset : ℚ) := by
    exact_mod_cast ha
  have hb' : (b.cell n : ℚ) = (b.slope : ℚ) * (n : ℚ) + (b.offset : ℚ) := by
    exact_mod_cast hb
  have hpos : (0 : ℚ) < b.slope := by exact_mod_cast b.positive
  rw [ha', hb']
  dsimp only [lowerPastForm]
  (field_simp [hpos.ne']; ring)

/-- Every past form evaluates strictly below its input beyond a finite
initial segment. -/
theorem eventually_pastForm_below (p : PastForm) :
    ∀ᶠ n : ℕ in atTop, p.slope * (n : ℚ) + p.offset < (n : ℚ) := by
  rcases p.below with h | ⟨hs, ho⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt (p.offset / (1 - p.slope))
    filter_upwards [eventually_ge_atTop K] with n hn
    have hkn : (K : ℚ) ≤ n := by exact_mod_cast hn
    have hp : 0 < 1 - p.slope := sub_pos.mpr h
    have H := (div_lt_iff₀ hp).mp (hK.trans_le hkn)
    linarith
  · exact Eventually.of_forall fun n => by
      rw [hs, one_mul]
      linarith only [ho]

/-- A past read at an integral earlier address retrieves the tape letter. -/
theorem pastRead_eq_some_of_address {A : Type*} (z : ℕ → A) (p : PastForm)
    {s t : ℕ} (hst : s < t) (he : p.slope * (t : ℚ) + p.offset = (s : ℚ)) :
    pastRead z p t = some (z s) := by
  have hq : (s : ℚ) < t := by exact_mod_cast hst
  unfold pastRead
  rw [he]
  simp [hq]

/-- Pulling a read back along an integral earlier address preserves its
value, including the missing symbol for a non-integral address. -/
theorem pastRead_compose_at {A : Type*} (z : ℕ → A) (p q : PastForm)
    {s t : ℕ} (hst : s < t) (he : q.slope * (t : ℚ) + q.offset = (s : ℚ))
    (hp : p.slope * (s : ℚ) + p.offset < (s : ℚ)) :
    pastRead z (composePastForms p q) t = pastRead z p s := by
  have ht : (s : ℚ) < t := by exact_mod_cast hst
  have hc :
      (composePastForms p q).slope * (t : ℚ) + (composePastForms p q).offset =
        p.slope * (s : ℚ) + p.offset := by
    rw [← he]
    dsimp only [composePastForms]
    ring
  unfold pastRead
  rw [hc]
  simp only [hp, hp.trans ht, and_true]

end Agafonov.Algthermo.Affine
