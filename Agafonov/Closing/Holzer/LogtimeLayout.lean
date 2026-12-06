module
public import Agafonov.Holzer.Machine
@[expose] public section

/-!
# Address arithmetic for the layered symbol predicate

Holzer (2002), Lemma 7, and Buss (1987), §§2–3. A length-independent
marker test uses at most two input probes. A layer with a power-of-two
body and one header has an address decoder using one correction to
the quotient and remainder for the body alone.
-/

namespace Agafonov.Closing.Holzer

open Agafonov.Holzer

/-- A marked input observation obtained from at most two random
accesses to ordinary bits (Holzer, Lemma 7). -/
def markedQuery (w : List Bool) (p : ℕ) : Option (HolzerTapeSym Bool) :=
  if p = 0 then some .left
  else
    match w[p-1]? with
    | some a => some (.letter a)
    | none => if p = 1 ∨ (w[p-2]?).isSome then some .right else none

/-- The random-access observation agrees with the actual marked
tape at all physical positions, including the empty input
(Holzer, Lemma 7). -/
theorem markedQuery_read (w : List Bool) (p : Fin (w.length + 2)) :
    markedQuery w p.val = some (HolzerRead w p) := by
  by_cases h0 : p.val = 0
  · simp [markedQuery, HolzerRead, h0]
  · by_cases hr : p.val = w.length + 1
    · have he : w[p.val-1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      rw [markedQuery, ite_eq_right h0, he, HolzerRead, dite_eq_right h0, dite_eq_left hr]
      by_cases h1 : p.val = 1
      · rw [ite_eq_left (Or.inl h1)]
      · have hp : p.val - 2 < w.length := by omega
        rw [ite_eq_left (Or.inr (by simp [List.getElem?_eq_getElem hp]))]
    · have hp : p.val - 1 < w.length := by have := p.isLt; omega
      rw [markedQuery, ite_eq_right h0, List.getElem?_eq_getElem hp, HolzerRead, dite_eq_right h0, dite_eq_right hr]

/-- Positions beyond Right are detected even when the input has
length zero (Holzer, Lemma 7). -/
theorem markedQuery_outside (w : List Bool) (p : ℕ) :
    markedQuery w p = none ↔ w.length + 1 < p := by
  by_cases hp : w.length + 1 < p
  · have h1 : w[p - 1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have h2 : w[p - 2]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [markedQuery, hp, h1, h2, show p ≠ 0 by omega, show p ≠ 1 by omega]
  · have h := markedQuery_read w ⟨p, by omega⟩
    change markedQuery w p = some _ at h
    simp [h, hp]

/-- Split the address at the power-of-two layer body and then
correct for the header (Holzer, Lemma 7). -/
def layerAddress (width address : ℕ) : ℕ × ℕ :=
  let q := address / width
  let r := address % width
  if q ≤ r then (q, r - q) else (q - 1, width + r + 1 - q)

/-- The split-and-correct decoder is exact throughout the layer
range where its provisional quotient is at most the body width
(Holzer, Lemma 7). -/
theorem layerAddress_exact (width address : ℕ) (hw : 0 < width)
    (hq : address / width ≤ width) :
    layerAddress width address = (address / (width + 1), address % (width + 1)) := by
  let q := address / width
  let r := address % width
  have hq' : q ≤ width := hq
  have hr : r < width := Nat.mod_lt _ hw
  have he : width * q + r = address := Nat.div_add_mod _ _
  have encode (j v : ℕ) (hv : v < width + 1) (hj : (width+1) * j + v = address) :
      (j, v) = (address / (width+1), address % (width+1)) := by
    rw [← hj, Nat.mul_add_div (Nat.succ_pos width), Nat.div_eq_of_lt hv, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  change (if q ≤ r then (q, r-q) else (q-1, width+r+1-q)) = _
  by_cases h : q ≤ r
  · rw [ite_eq_left h]
    apply encode _ _ ((Nat.sub_le r q).trans_lt (hr.trans (Nat.lt_succ_self _)))
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [ite_eq_right h]
    have hq0 : q - 1 + 1 = q := by omega
    have hm : width * (q - 1) + width = width * q := by
      rw [← Nat.mul_succ]
      exact congrArg (width * ·) hq0
    apply encode _ _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega


end Agafonov.Closing.Holzer
