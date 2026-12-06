module
public import Agafonov.Holzer.UniformRefReg
public import Agafonov.Holzer.UniformCWStream
public import Agafonov.Holzer.UniformRegToIndexed
@[expose] public section

/-!
# The one-query stream of a position-independent machine

Holzer (2002), Theorem 8. The stream has `k + 1` instructions per time step of
the reference run: `k` reads, one per head, store the symbol under that head in
a slot of the stream state; the last applies the unique enabled action, or sets
the halted flag when the run is blocked. The descriptors are arithmetic
functions of the length and the instruction number.
-/

namespace Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Stream states: control state, halted flag and one symbol slot per head. -/
abbrev RefState (k q : ℕ) := (Fin q × Bool) × (Fin k → Fin 4)

/-- The view stored in the slots. -/
def slotView (sl : Fin k → Fin 4) : HolzerView Bool k := fun i => symOfCode (sl i).val

/-- Store a symbol code in a slot. -/
def setSlot (j : Fin k) (v : Fin 4) (σ : RefState k q) : RefState k q :=
  (σ.1, Function.update σ.2 j v)

/-- Apply the enabled action to the stored view, or halt. -/
def applyMap (M : HolzerMachine Bool k q) (σ : RefState k q) : RefState k q :=
  match act0 M σ.1.1 (slotView σ.2) with
  | none => ((σ.1.1, true), σ.2)
  | some a => ((a.1, σ.1.2), σ.2)

/-- The symbol code of a category: left marker, right marker, false, true. -/
def catSlot (c : ℕ) : Fin 4 := if c = 0 then 0 else if c = 1 then 3 else if c = 2 then 2 else 1

/-- The state map with a given small index. -/
def idxMap (M : HolzerMachine Bool k q) (i : ℕ) : RefState k q → RefState k q :=
  if h : i < 4 * k then setSlot ⟨i / 4, by omega⟩ (catSlot (i % 4))
  else if i = 4 * k then applyMap M else id

/-- The width of the stream. -/
def refB (k q : ℕ) : ℕ := Fintype.card (RefState k q)

/-- The identification of stream states with `Fin (refB k q)`. -/
def refEquiv (k q : ℕ) : RefState k q ≃ Fin (refB k q) := Fintype.equivFin _

/-- Transport of a state map. -/
def liftMap (f : RefState k q → RefState k q) : Fin (refB k q) → Fin (refB k q) :=
  fun s => refEquiv k q (f ((refEquiv k q).symm s))

/-- The map code of a small index. -/
def mapCode (M : HolzerMachine Bool k q) (i : ℕ) : ℕ :=
  (cwMapEncode (liftMap (idxMap M i))).val

/-- Indicator of the left marker. -/
def zInd (p : ℕ) : ℕ := if p = 0 then 1 else 0

/-- Indicator of a position that is not beyond the data. -/
def lInd (n p : ℕ) : ℕ := if p < n + 1 then 1 else 0

/-- The type tag of an instruction reading at `p`. -/
def tagOf (n p : ℕ) : ℕ := (1 - zInd p) * lInd n p

/-- The address of an instruction reading at `p`. -/
def addrOf (n p : ℕ) : ℕ := tagOf n p * (p - 1)

/-- The category of the zero branch. -/
def cat0Of (n p : ℕ) : ℕ := (1 - zInd p) * (1 + lInd n p)

/-- The category of the one branch. -/
def cat1Of (n p : ℕ) : ℕ := (1 - zInd p) * (1 + 2 * lInd n p)

/-- The position of the head addressed by instruction `τ`, zero for the apply slot. -/
def posAt (M : HolzerMachine Bool k q) (n τ : ℕ) : ℕ :=
  ∑ h : Fin k, (if τ % (k + 1) = h.val then 1 else 0) * curN q n (iterN M n (τ / (k + 1))) h.val

theorem cat0Of_le (n p : ℕ) : cat0Of n p ≤ 3 := by
  unfold cat0Of zInd lInd
  split_ifs <;> omega

theorem cat1Of_le (n p : ℕ) : cat1Of n p ≤ 3 := by
  unfold cat1Of zInd lInd
  split_ifs <;> omega

theorem desc_valid_aux (M : HolzerMachine Bool k q) (n p j : ℕ) :
    (tagOf n p = 0 ∧ addrOf n p = 0 ∧
      mapCode M (4 * j + cat0Of n p) = mapCode M (4 * j + cat1Of n p) ∧
      mapCode M (4 * j + cat0Of n p) < refB k q ^ refB k q) ∨
    (tagOf n p = 1 ∧ addrOf n p < n ∧ mapCode M (4 * j + cat0Of n p) < refB k q ^ refB k q ∧
      mapCode M (4 * j + cat1Of n p) < refB k q ^ refB k q) := by
  have hlt : ∀ i, mapCode M i < refB k q ^ refB k q := fun i => (cwMapEncode _).isLt
  by_cases hz : p = 0
  · left
    simp [tagOf, addrOf, cat0Of, cat1Of, zInd, hz, hlt]
  · by_cases hl : p < n + 1
    · right
      refine ⟨?_, ?_, hlt _, hlt _⟩
      · simp [tagOf, zInd, lInd, hz, hl]
      · simp only [addrOf, tagOf, zInd, lInd, hz, hl, ite_true, ite_false]
        omega
    · left
      refine ⟨?_, ?_, ?_, hlt _⟩
      · simp [tagOf, zInd, lInd, hz, hl]
      · simp [addrOf, tagOf, zInd, lInd, hz, hl]
      · simp [cat0Of, cat1Of, zInd, lInd, hz, hl]

/-- The stream of a machine (Holzer, Theorem 8). -/
def refSpec (M : HolzerMachine Bool k q) : CWStreamSpec where
  b := refB k q
  b_pos := Fintype.card_pos_iff.mpr ⟨((M.start, false), fun _ => 0)⟩
  start := refEquiv k q ((M.start, false), fun _ => 0)
  accepting := Finset.univ.filter (fun σ =>
    ((refEquiv k q).symm σ).1.2 = true ∧ ((refEquiv k q).symm σ).1.1 ∈ M.final)
  depth := fun n => (k + 1) * (q * (n + 2) ^ k)
  descriptor := fun n τ =>
    (tagOf n (posAt M n τ), addrOf n (posAt M n τ),
      mapCode M (4 * (τ % (k + 1)) + cat0Of n (posAt M n τ)),
      mapCode M (4 * (τ % (k + 1)) + cat1Of n (posAt M n τ)))
  descriptor_valid := fun n τ _ => desc_valid_aux M n (posAt M n τ) (τ % (k + 1))

section Reg

variable {r : ℕ}

theorem regComp_tagOf {gn gp : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hp : RegComp r gp) :
    RegComp r (fun a => tagOf (gn a) (gp a)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mul (RegComp.sub (RegComp.const r 1) (RegComp.indEq hp (RegComp.const r 0)))
      (RegComp.indLt hp (RegComp.add hn (RegComp.const r 1))))

theorem regComp_addrOf {gn gp : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hp : RegComp r gp) :
    RegComp r (fun a => addrOf (gn a) (gp a)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mul (regComp_tagOf hn hp) (RegComp.sub hp (RegComp.const r 1)))

theorem regComp_cat0Of {gn gp : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hp : RegComp r gp) :
    RegComp r (fun a => cat0Of (gn a) (gp a)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mul (RegComp.sub (RegComp.const r 1) (RegComp.indEq hp (RegComp.const r 0)))
      (RegComp.add (RegComp.const r 1)
        (RegComp.indLt hp (RegComp.add hn (RegComp.const r 1)))))

theorem regComp_cat1Of {gn gp : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hp : RegComp r gp) :
    RegComp r (fun a => cat1Of (gn a) (gp a)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mul (RegComp.sub (RegComp.const r 1) (RegComp.indEq hp (RegComp.const r 0)))
      (RegComp.add (RegComp.const r 1)
        (RegComp.mul (RegComp.const r 2)
          (RegComp.indLt hp (RegComp.add hn (RegComp.const r 1))))))

theorem regComp_posAt (M : HolzerMachine Bool k q) :
    RegComp 2 (fun y => posAt M (y 0) (y 1)) := by
  have hn : RegComp 2 (fun y => y 0) := RegComp.coord 2 0
  have ht : RegComp 2 (fun y => y 1 / (k + 1)) :=
    RegComp.div (RegComp.coord 2 1) (RegComp.const 2 (k + 1))
  have hj : RegComp 2 (fun y => y 1 % (k + 1)) :=
    RegComp.mod (RegComp.coord 2 1) (RegComp.const 2 (k + 1))
  have hX : RegComp 2 (fun y => iterN M (y 0) (y 1 / (k + 1))) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp2 (regComp_iterN M) hn ht)
  have hs : RegComp 2 (fun y => ∑ h : Fin k, (if y 1 % (k + 1) = h.val then 1 else 0) *
      curN q (y 0) (iterN M (y 0) (y 1 / (k + 1))) h.val) :=
    RegComp.finsum (fun h => RegComp.mul (RegComp.indEq hj (RegComp.const 2 h.val))
      (regComp_curN hn hX h.val))
  exact RegComp.of_eq (fun _ => rfl) hs

theorem regComp_mapCode (M : HolzerMachine Bool k q) {g : (Fin r → ℕ) → ℕ}
    (hg : RegComp r g) (hb : ∀ a, g a < 4 * k + 4) :
    RegComp r (fun a => mapCode M (g a)) :=
  RegComp.table_of_lt hg (mapCode M) (4 * k + 4) hb

theorem regComp_descIndex (M : HolzerMachine Bool k q) {cat : ℕ → ℕ → ℕ}
    (hcat : ∀ {r : ℕ} {gn gp : (Fin r → ℕ) → ℕ}, RegComp r gn → RegComp r gp →
      RegComp r (fun a => cat (gn a) (gp a))) (hle : ∀ n p, cat n p ≤ 3) :
    RegComp 2 (fun y => mapCode M (4 * (y 1 % (k + 1)) + cat (y 0) (posAt M (y 0) (y 1)))) := by
  have hj : RegComp 2 (fun y => y 1 % (k + 1)) :=
    RegComp.mod (RegComp.coord 2 1) (RegComp.const 2 (k + 1))
  refine regComp_mapCode M (RegComp.add (RegComp.mul (RegComp.const 2 4) hj)
    (hcat (RegComp.coord 2 0) (regComp_posAt M))) (fun a => ?_)
  have h1 : a 1 % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  have h2 := hle (a 0) (posAt M (a 0) (a 1))
  omega

end Reg

theorem refSpec_indexable (M : HolzerMachine Bool k q) : CWStreamIndexable (refSpec M) := by
  have hdepth : RegComp 1 (fun a => (k + 1) * (q * (a 0 + 2) ^ k)) :=
    RegComp.mul (RegComp.const 1 (k + 1)) (RegComp.mul (RegComp.const 1 q)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k))
  exact ⟨lindexed_of_regComp hdepth,
    lindexed_of_regComp (regComp_tagOf (RegComp.coord 2 0) (regComp_posAt M)),
    lindexed_of_regComp (regComp_addrOf (RegComp.coord 2 0) (regComp_posAt M)),
    lindexed_of_regComp (regComp_descIndex M regComp_cat0Of cat0Of_le),
    lindexed_of_regComp (regComp_descIndex M regComp_cat1Of cat1Of_le)⟩

end

end Agafonov.Holzer
