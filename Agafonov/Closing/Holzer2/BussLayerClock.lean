module
public import Agafonov.Closing.Holzer2.DyadicLayerWord
public import Agafonov.Holzer.LayerGapConfigSlots
@[expose] public section

/-!
# Layer and phase clocks in the dyadic layout

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
A fixed macro table is addressed by a residue. The terminal
suffix occupies only the first part of the would-be next layer.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- Every in-range layer inside the repeated macro is selected by
its residue modulo the fixed number of phases. -/
theorem layerGapRounds_mod_lookup (k q T j : ℕ)
    (hj : j < T * layerGapMacroLength k q) :
    (layerGapRounds k q T)[j]? =
      (layerGapMacroPhases k q)[j % layerGapMacroLength k q]? := by
  let H := layerGapMacroLength k q
  induction T with
  | zero => simp at hj
  | succ T ih =>
      have hp : j < T * H + H := by
        rw [Nat.succ_mul] at hj
        exact hj
      rw [layerGapRounds]
      by_cases h : j < T * H
      · rw [List.getElem?_append_left (by rwa [layerGapRounds_length])]
        exact ih h
      · have hle : T * H ≤ j := Nat.le_of_not_gt h
        have hlt : j - T * H < H := by omega
        have hmod : j % H = j - T * H := by
          conv_lhs => rw [← Nat.sub_add_cancel hle]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        rw [List.getElem?_append_right (by rwa [layerGapRounds_length]), layerGapRounds_length]
        conv_rhs => change (layerGapMacroPhases k q)[j % H]?
        rw [hmod]

/-- Layer zero is initialization. The remaining layer numbers use
a fixed residue calculation after subtracting one. -/
theorem dyadicLayerPhase_lookup (k q B l : ℕ)
    (hl : l < B * layerGapMacroLength k q + 1) :
    ((.init :: layerGapRounds k q B) : List (LayerGapConfigPhase k q))[l]? =
      if l = 0 then some .init
      else (layerGapMacroPhases k q)[(l - 1) % layerGapMacroLength k q]? := by
  cases l with
  | zero => rfl
  | succ l =>
      simp only [List.getElem?_cons_succ, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      exact layerGapRounds_mod_lookup k q B l (by omega)

/-- Split the layer number at the row width. The cutoff after the
initial layer is recognized by the entire high field and a zero
test on the low field. -/
theorem dyadicLayerClock_lt {B H l : ℕ} (hB : 0 < B) :
    l < B * H + 1 ↔ l / B < H ∨ (l / B = H ∧ l % B = 0) := by
  have hd := Nat.div_add_mod l B
  have hm := Nat.mod_lt l hB
  constructor
  · intro h
    by_cases he : l / B < H
    · exact Or.inl he
    · have hge : H ≤ l / B := Nat.le_of_not_gt he
      have hle : l / B ≤ H := by
        by_contra hh
        have hx := Nat.mul_le_mul_left B (show H + 1 ≤ l / B by omega)
        rw [Nat.mul_add, Nat.mul_one] at hx
        omega
      have hEq : l / B = H := Nat.le_antisymm hle hge
      rw [hEq] at hd
      exact Or.inr ⟨hEq, by omega⟩
  · rintro (h | ⟨h, hr⟩)
    · have hx := Nat.mul_le_mul_left B (show l / B + 1 ≤ H by omega)
      rw [Nat.mul_add, Nat.mul_one] at hx
      omega
    · rw [h, hr] at hd
      omega

/-- Equality to the terminal layer is a high-field equality and a
one test on the low field. -/
theorem dyadicLayerClock_eq {B H l : ℕ} (hB : 2 ≤ B) :
    l = B * H + 1 ↔ l / B = H ∧ l % B = 1 := by
  constructor
  · rintro rfl
    have he : B * H + 1 = 1 + H * B := by ac_rfl
    rw [he, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt (show 1 < B by omega), Nat.mod_eq_of_lt (show 1 < B by omega),
      Nat.zero_add]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hd, hm⟩
    have he := Nat.div_add_mod l B
    rw [hd, hm] at he
    exact he.symm

/-- In the terminal layer, the low field is already the offset
within the terminal suffix. -/
theorem dyadicTerminalClock_at {B d z : ℕ} (hd : z / dyadicLayerStride B = d)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) :
    dyadicLayerTokenAt edge tag z = dyadicTerminalTokenAt tag (z % dyadicLayerStride B) := by
  have he := Nat.div_add_mod z (dyadicLayerStride B)
  rw [hd, Nat.mul_comm (dyadicLayerStride B) d] at he
  have ht : z - d * dyadicLayerStride B = z % dyadicLayerStride B := by omega
  simp [dyadicLayerTokenAt, hd, ht]

/-- Any complete additional layer lies beyond all the tags and
the closing terminal token. -/
theorem dyadicTerminalClock_past {B d z : ℕ} (hB : 2 ≤ B)
    (hd : d < z / dyadicLayerStride B)
    (edge : Fin d → Fin B → Fin B → Bool) (tag : Fin B → Bool) :
    dyadicLayerTokenAt edge tag z = none := by
  have hn : B + 2 ≤ dyadicLayerStride B := by
    calc
      B + 2 ≤ 2 * B := by omega
      _ ≤ B * (2 * B) := Nat.le_mul_of_pos_left _ (by omega)
  have hm := Nat.mul_le_mul_left (dyadicLayerStride B)
    (show d + 1 ≤ z / dyadicLayerStride B by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (dyadicLayerStride B) d] at hm
  have hz := Nat.div_add_mod z (dyadicLayerStride B)
  have ht : B + 1 < z - d * dyadicLayerStride B := by omega
  unfold dyadicLayerTokenAt dyadicTerminalTokenAt
  rw [dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]


end Agafonov.Closing.Holzer2
