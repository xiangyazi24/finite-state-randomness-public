module
public import Agafonov.Closing.Holzer2.BussFieldSequence
public import Agafonov.Closing.Holzer2.BussTapeEmbed
@[expose] public section

/-!
# Extract address fields to separate physical tapes

Holzer (2002), Lemma 7. Preserve the ruler and the remaining
quotient while appending one variable-width field to its selected
output tape. Four such tapes carry the column, row, low layer,
and high layer fields.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The four address fields occupy tapes five through eight. -/
def bussAddressFieldPosition (i : Fin 4) : Fin 9 := ⟨5 + i.val, by omega⟩

def addressFieldMap (target : Fin 4) : Fin 6 ↪ Fin 9 where
  toFun i := if i = 5 then bussAddressFieldPosition target else i.castLE (by decide)
  inj' := by
    intro i j he
    have hv := congrArg Fin.val he
    apply Fin.ext
    by_cases hi : i = 5 <;> by_cases hj : j = 5 <;> simp [hi, hj, bussAddressFieldPosition] at hv ⊢ <;> omega

/-- Mount a field extraction sequence while keeping the other
three address fields on separate tapes. -/
def bussAddressField (passes : List ℕ) (target : Fin 4) :
    BussRoutine 1 7 (bussFieldSequence passes).1 :=
  (bussFieldSequence passes).2.embedTapes (addressFieldMap target)

def addressFieldHeads (fields : Fin 4 → List Bool) (i : Fin 9) : ℕ :=
  if hi : 5 ≤ i.val then (fields ⟨i.val - 5, by have := i.isLt; omega⟩).length else 0

def addressFieldCells (fields : Fin 4 → List Bool) (i : Fin 9) (p : ℕ) :
    Option (Bool ⊕ Fin 1) :=
  if hi : 5 ≤ i.val then (fields ⟨i.val - 5, by have := i.isLt; omega⟩)[p]?.map Sum.inl
  else none

/-- The mounted entry has the normal ruler and quotient, together
with the existing output strings on all four field tapes. -/
def bussAddressFieldEntry (passes : List ℕ) (target : Fin 4)
    (address quotient : List Bool) (fields : Fin 4 → List Bool) (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussAddressField passes target).toMachine :=
  bussTapeEmbedConfig (bussFieldSequence passes).2 (addressFieldMap target)
    (bussFieldSequenceEntry passes address quotient (fields target) e mirror addrHead)
    (addressFieldHeads fields) (addressFieldCells fields)

private theorem addressFieldMap_other (target : Fin 4) (i : Fin 9)
    (hi : ¬ ∃ j, addressFieldMap target j = i) (hlarge : 5 ≤ i.val) :
    (⟨i.val - 5, by have := i.isLt; omega⟩ : Fin 4) ≠ target := by
  intro he
  apply hi
  refine ⟨5, Fin.ext ?_⟩
  change 5 + target.val = i.val
  rw [← he]
  change 5 + (i.val - 5) = i.val
  omega

/-- Extract the requested low field into its designated tape.
Its three peers remain at the same heads and contents, and the
mounted machine blocks at the supplied absolute time. -/
theorem bussAddressField_run (passes : List ℕ) (target : Fin 4) (w address quotient : List Bool)
    (fields : Fin 4 → List Bool) (time e mirror addrHead : ℕ) :
    let M := (bussAddressField passes target).toMachine
    let width := bussFieldSequenceWidth e passes
    let steps := bussFieldSequenceSteps e passes
    let extra := bussFieldBits quotient width
    let rest := quotient.take (quotient.length - width)
    let out : Fin 4 → List Bool := Function.update fields target (fields target ++ extra)
    let expected := bussAddressFieldEntry [] target address rest out e mirror addrHead
    ∃ z, bussContinue M w time
        (some (bussAddressFieldEntry passes target address quotient fields e mirror addrHead)) steps =
          some z ∧ holzerLogtimeAction M w (time + steps) z = none ∧
        z.head = expected.head ∧ z.cells = expected.cells := by
  let F := (bussFieldSequence passes).2
  let E := addressFieldMap target
  let h := addressFieldHeads fields
  let c := addressFieldCells fields
  let width := bussFieldSequenceWidth e passes
  let out := Function.update fields target (fields target ++ bussFieldBits quotient width)
  let rest := quotient.take (quotient.length - width)
  obtain ⟨v, hv, hb, hh, hc⟩ :=
    bussFieldSequence_run passes w address quotient (fields target) time e mirror addrHead
  let z := bussTapeEmbedConfig F E v h c
  have hzero : E 0 = 0 := rfl
  refine ⟨z, ?_, (bussTapeEmbed_blocked F E hzero w _ v h c).mpr hb, ?_, ?_⟩
  · have hx := bussTapeEmbed_continue F E hzero w time (bussFieldSequenceSteps e passes)
      (some (bussFieldSequenceEntry passes address quotient (fields target) e mirror addrHead)) h c
    rw [hv] at hx
    exact hx
  · funext i
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [(bussTapeEmbedConfig_image F E v h c j).1, hh]
      change _ = (bussTapeEmbedConfig (bussFieldSequence []).2 E
        (bussFieldSequenceEntry [] address rest (out target) e mirror addrHead)
        (addressFieldHeads out) (addressFieldCells out)).head (E j)
      rw [(bussTapeEmbedConfig_image (bussFieldSequence []).2 E _ _ _ j).1]
      simp only [bussFieldSequenceEntry, out, Function.update_self]
      rfl
    · rw [(bussTapeEmbedConfig_outside F E v h c i hi).1]
      rw [show (bussAddressFieldEntry [] target address rest out e mirror addrHead).head i =
        addressFieldHeads out i from (bussTapeEmbedConfig_outside _ E _ _ _ i hi).1]
      unfold h addressFieldHeads
      split
      · rename_i hlarge
        let j : Fin 4 := ⟨i.val - 5, by have := i.isLt; omega⟩
        have hj : j ≠ target := addressFieldMap_other target i hi hlarge
        change (fields j).length = (out j).length
        rw [show out j = fields j from Function.update_of_ne hj _ _]
      · rfl
  · funext i
    by_cases hi : ∃ j, E j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [(bussTapeEmbedConfig_image F E v h c j).2, hc]
      change _ = (bussTapeEmbedConfig (bussFieldSequence []).2 E
        (bussFieldSequenceEntry [] address rest (out target) e mirror addrHead)
        (addressFieldHeads out) (addressFieldCells out)).cells (E j)
      rw [(bussTapeEmbedConfig_image (bussFieldSequence []).2 E _ _ _ j).2]
      simp only [bussFieldSequenceEntry, out, Function.update_self]
      rfl
    · rw [(bussTapeEmbedConfig_outside F E v h c i hi).2]
      rw [show (bussAddressFieldEntry [] target address rest out e mirror addrHead).cells i =
        addressFieldCells out i from (bussTapeEmbedConfig_outside _ E _ _ _ i hi).2]
      funext p
      unfold c addressFieldCells
      split
      · rename_i hlarge
        let j : Fin 4 := ⟨i.val - 5, by have := i.isLt; omega⟩
        have hj : j ≠ target := addressFieldMap_other target i hi hlarge
        change (fields j)[p]?.map Sum.inl = (out j)[p]?.map Sum.inl
        rw [show out j = fields j from Function.update_of_ne hj _ _]
      · rfl


private theorem addressFieldMap_selected (target : Fin 4) :
    addressFieldMap target 5 = bussAddressFieldPosition target := rfl

private theorem addressFieldMap_lower (target : Fin 4) (j : Fin 5) :
    addressFieldMap target (j.castLE (by decide)) = j.castLE (by decide) := by
  have h : (j.castLE (by decide : 5 ≤ 6) : Fin 6) ≠ 5 := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = 5 at hv
    have hs := j.isLt
    omega
  simp [addressFieldMap, h]

/-- Mounting a field routine preserves each of the five existing
ruler and address tapes in its original position. -/
theorem bussAddressFieldEntry_lower (passes : List ℕ) (target : Fin 4) (j : Fin 5)
    (address quotient : List Bool) (fields : Fin 4 → List Bool) (e mirror addrHead : ℕ) :
    let z := bussAddressFieldEntry passes target address quotient fields e mirror addrHead
    let v := bussFieldSequenceEntry passes address quotient (fields target) e mirror addrHead
    z.head (j.castLE (by decide : 5 ≤ 9)) = v.head (j.castLE (by decide : 5 ≤ 6)) ∧
      z.cells (j.castLE (by decide : 5 ≤ 9)) = v.cells (j.castLE (by decide : 5 ≤ 6)) := by
  let E := addressFieldMap target
  let v := bussFieldSequenceEntry passes address quotient (fields target) e mirror addrHead
  have h := bussTapeEmbedConfig_image (bussFieldSequence passes).2 E v
    (addressFieldHeads fields) (addressFieldCells fields) (j.castLE (by decide : 5 ≤ 6))
  rw [show E (j.castLE (by decide : 5 ≤ 6)) = j.castLE (by decide : 5 ≤ 9)
    from addressFieldMap_lower target j] at h
  exact h

private theorem addressFieldPeer_outside (target peer : Fin 4) (hne : peer ≠ target) :
    ¬ ∃ j, addressFieldMap target j = bussAddressFieldPosition peer := by
  rintro ⟨j, hj⟩
  have hlarge : 5 ≤ (bussAddressFieldPosition peer).val := by
    change 5 ≤ 5 + peer.val
    omega
  by_cases h : j = 5
  · subst j
    rw [addressFieldMap_selected] at hj
    have hv : 5 + target.val = 5 + peer.val := congrArg Fin.val hj
    exact hne (Fin.ext (by omega))
  · have hv := congrArg Fin.val hj
    have hjlt : j.val < 5 := by
      have hn : j.val ≠ 5 := fun h' => h (Fin.ext h')
      have := j.isLt
      omega
    have hjval : (addressFieldMap target j).val = j.val := by simp [addressFieldMap, h]
    rw [hjval] at hv
    omega

/-- In the common entry placement each field tape holds its
supplied bit string, regardless of the next selected tape. -/
theorem bussAddressFieldEntry_slot (passes : List ℕ) (target peer : Fin 4)
    (address quotient : List Bool) (fields : Fin 4 → List Bool) (e mirror addrHead : ℕ) :
    let z := bussAddressFieldEntry passes target address quotient fields e mirror addrHead
    z.head (bussAddressFieldPosition peer) = (fields peer).length ∧
      z.cells (bussAddressFieldPosition peer) = fun p => (fields peer)[p]?.map Sum.inl := by
  let E := addressFieldMap target
  let F := (bussFieldSequence passes).2
  let v := bussFieldSequenceEntry passes address quotient (fields target) e mirror addrHead
  by_cases h : peer = target
  · subst peer
    have he := bussTapeEmbedConfig_image F E v (addressFieldHeads fields) (addressFieldCells fields) 5
    rw [show E 5 = bussAddressFieldPosition target from addressFieldMap_selected target] at he
    exact he
  · have hh := bussTapeEmbedConfig_outside F E v (addressFieldHeads fields) (addressFieldCells fields)
      (bussAddressFieldPosition peer) (addressFieldPeer_outside target peer h)
    have hs : 5 ≤ (bussAddressFieldPosition peer).val := by change 5 ≤ 5 + peer.val; omega
    have hp : (⟨(bussAddressFieldPosition peer).val - 5, by
        have := (bussAddressFieldPosition peer).isLt
        omega⟩ : Fin 4) = peer := Fin.ext (by simp [bussAddressFieldPosition])
    refine ⟨hh.1.trans ?_, hh.2.trans ?_⟩
    · rw [addressFieldHeads, dite_eq_left hs, hp]
    · funext p
      rw [addressFieldCells, dite_eq_left hs, hp]

/-- Every next-field choice shares the same entry heads and cells.
Only its finite control differs. -/
theorem bussAddressFieldEntry_sameTapes (p q : List ℕ) (i j : Fin 4)
    (address quotient : List Bool) (fields : Fin 4 → List Bool) (e mirror addrHead : ℕ) :
    let a := bussAddressFieldEntry p i address quotient fields e mirror addrHead
    let b := bussAddressFieldEntry q j address quotient fields e mirror addrHead
    a.head = b.head ∧ a.cells = b.cells := by
  let a := bussAddressFieldEntry p i address quotient fields e mirror addrHead
  let b := bussAddressFieldEntry q j address quotient fields e mirror addrHead
  have hlower (y : Fin 5) :
      let s : Fin 6 := y.castLE (by decide)
      (bussFieldSequenceEntry p address quotient (fields i) e mirror addrHead).head s =
        (bussFieldSequenceEntry q address quotient (fields j) e mirror addrHead).head s ∧
      (bussFieldSequenceEntry p address quotient (fields i) e mirror addrHead).cells s =
        (bussFieldSequenceEntry q address quotient (fields j) e mirror addrHead).cells s := by
    fin_cases y <;> exact ⟨rfl, rfl⟩
  have h (x : Fin 9) : a.head x = b.head x ∧ a.cells x = b.cells x := by
    by_cases hx : x.val < 5
    · let z : Fin 5 := ⟨x.val, hx⟩
      have hz : z.castLE (by decide : 5 ≤ 9) = x := Fin.ext rfl
      let s : Fin 6 := z.castLE (by decide)
      have ha := bussTapeEmbedConfig_image (bussFieldSequence p).2 (addressFieldMap i)
        (bussFieldSequenceEntry p address quotient (fields i) e mirror addrHead)
        (addressFieldHeads fields) (addressFieldCells fields) s
      have hb := bussTapeEmbedConfig_image (bussFieldSequence q).2 (addressFieldMap j)
        (bussFieldSequenceEntry q address quotient (fields j) e mirror addrHead)
        (addressFieldHeads fields) (addressFieldCells fields) s
      rw [show addressFieldMap i s = x from (addressFieldMap_lower i z).trans hz] at ha
      rw [show addressFieldMap j s = x from (addressFieldMap_lower j z).trans hz] at hb
      have hbhead := hb.1
      have hbcells := hb.2
      change b.head x = _ at hbhead
      change b.cells x = _ at hbcells
      refine ⟨ha.1.trans (?_ : _ = _), ha.2.trans (?_ : _ = _)⟩
      · rw [hbhead]
        exact (hlower z).1
      · rw [hbcells]
        exact (hlower z).2
    · let r : Fin 4 := ⟨x.val - 5, by have := x.isLt; omega⟩
      have hr : bussAddressFieldPosition r = x := Fin.ext (by
        change 5 + (x.val - 5) = x.val
        omega)
      rw [← hr]
      obtain ⟨ha, ha'⟩ := bussAddressFieldEntry_slot p i r address quotient fields e mirror addrHead
      obtain ⟨hb, hb'⟩ := bussAddressFieldEntry_slot q j r address quotient fields e mirror addrHead
      exact ⟨ha.trans hb.symm, ha'.trans hb'.symm⟩
  exact ⟨funext fun x => (h x).1, funext fun x => (h x).2⟩


end

end Agafonov.Closing.Holzer2
