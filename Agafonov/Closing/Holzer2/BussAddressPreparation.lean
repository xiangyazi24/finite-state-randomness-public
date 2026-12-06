module
public import Agafonov.Closing.Holzer2.BussAddressFields
public import Agafonov.Closing.Holzer2.BussCappedReduction
public import Agafonov.Closing.Holzer2.BussControlResume
public import Agafonov.Closing.Holzer2.BussDyadicFields
public import Agafonov.Closing.Holzer2.BussFieldValue
public import Agafonov.Closing.Holzer2.BussRulerMoves
public import Agafonov.Closing.Holzer2.DyadicConfigCodes
@[expose] public section

/-!
# Serial preparation of the four dyadic address fields

Holzer (2002), Lemma 7. A finite list of tape operations appends
successive slices of the quotient to their designated tapes.
The ruler threads through each stage.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The remaining quotient and the four accumulated field strings. -/
structure BussAddressWords where
  /-- The unconsumed high part of the quotient. -/
  quotient : List Bool
  /-- The low-to-high bits accumulated for each address field. -/
  fields : Fin 4 → List Bool

def addressWordsTake (e : ℕ) (s : BussAddressWords) (op : Fin 4 × List ℕ) :
    BussAddressWords :=
  let width := bussFieldSequenceWidth e op.2
  ⟨s.quotient.take (s.quotient.length - width),
    Function.update s.fields op.1 (s.fields op.1 ++ bussFieldBits s.quotient width)⟩

/-- Perform the requested sequence on the numerical tape words. -/
def bussAddressWordsTake (e : ℕ) (ops : List (Fin 4 × List ℕ)) (s : BussAddressWords) :
    BussAddressWords :=
  ops.foldl (addressWordsTake e) s

/-- Exact duration of the sequence, including each stationary dispatch. -/
def bussAddressPreparationSteps (e : ℕ) (ops : List (Fin 4 × List ℕ)) : ℕ :=
  (ops.map (fun op => bussFieldSequenceSteps e op.2 + 1)).sum

def addressPreparationDone : BussRoutine 1 7 1 where
  start := fun _ => 0
  accept := fun _ => true
  query := fun _ => false
  next := fun _ _ _ => none

/-- Compile a fixed sequence of field extractions into local
instructions on the common tape file. -/
def bussAddressPreparation : List (Fin 4 × List ℕ) → Σ c, BussRoutine 1 7 c
  | [] => ⟨1, addressPreparationDone⟩
  | op :: ops =>
      let G := (bussAddressPreparation ops).2
      let M := bussControlCompose (bussAddressField op.2 op.1) G (fun b _ => G.start b)
      ⟨M.control, BussRoutine.ofMachine M⟩

/-- The second stage can use the common tape file without any
copy or rewind between field extractions. -/
def bussAddressPreparationEntry (ops : List (Fin 4 × List ℕ)) (address : List Bool)
    (s : BussAddressWords) (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussAddressPreparation ops).2.toMachine :=
  let z := bussAddressFieldEntry [] 0 address s.quotient s.fields e mirror addrHead
  ⟨(bussAddressPreparation ops).2.start none, z.head, z.cells⟩

/-- The capped sweep hands its tapes directly to the address-field
extractor. All four destinations are blank at this point. -/
theorem bussAddressPreparationEntry_capped (ops : List (Fin 4 × List ℕ)) (F C : ℕ)
    (candidate : Option Bool) (address quotient : List Bool) (e mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) :
    let z := bussCappedPrefixExit F C (T := 7) (by decide) candidate address quotient e mirror rem overflow
    let v := bussAddressPreparationEntry ops address ⟨quotient, fun _ => []⟩ e mirror quotient.length
    z.head = v.head ∧ z.cells = v.cells := by
  let z := bussCappedPrefixExit F C (T := 7) (by decide) candidate address quotient e mirror rem overflow
  let v := bussAddressPreparationEntry ops address ⟨quotient, fun _ => []⟩ e mirror quotient.length
  have hlower (j : Fin 5) :
      let u := bussRulerAddressExit F C candidate address quotient e mirror rem overflow
      let v := bussFieldSequenceEntry [] address quotient [] e mirror quotient.length
      let k : Fin 6 := j.castLE (by decide)
      u.head j = v.head k ∧ u.cells j = v.cells k := by
    fin_cases j <;> exact ⟨rfl, rfl⟩
  have he (i : Fin 9) : z.head i = v.head i ∧ z.cells i = v.cells i := by
    by_cases h : i.val < 5
    · let j : Fin 5 := ⟨i.val, h⟩
      have hi : j.castLE (by decide : 5 ≤ 9) = i := Fin.ext rfl
      rw [← hi]
      have hz := bussCappedPrefixExit_lower F C (T := 7) (by decide) candidate address quotient
        e mirror rem overflow j
      have hv := bussAddressFieldEntry_lower [] 0 j address quotient (fun _ => [])
        e mirror quotient.length
      exact ⟨hz.1.trans ((hlower j).1.trans hv.1.symm),
        hz.2.trans ((hlower j).2.trans hv.2.symm)⟩
    · let j : Fin 4 := ⟨i.val - 5, by have := i.isLt; omega⟩
      have hi : (⟨5 + j.val, by omega⟩ : Fin 9) = i := Fin.ext (by dsimp [j]; omega)
      have hz := bussCappedPrefixExit_upper F C (T := 7) (by decide) candidate address quotient
        e mirror rem overflow i (by omega)
      have hv := bussAddressFieldEntry_slot [] 0 j address quotient (fun _ => [])
        e mirror quotient.length
      rw [← hi] at hz
      rw [← hi]
      exact ⟨hz.1.trans hv.1.symm, hz.2.trans hv.2.symm⟩
  exact ⟨funext fun i => (he i).1, funext fun i => (he i).2⟩

/-- The initial quotient is split exactly as prescribed, with the same
ruler throughout. The finite program stops when its last stage finishes. -/
theorem bussAddressPreparation_run (ops : List (Fin 4 × List ℕ)) (w address : List Bool)
    (s : BussAddressWords) (time e mirror addrHead : ℕ) :
    let M := (bussAddressPreparation ops).2.toMachine
    let steps := bussAddressPreparationSteps e ops
    let out := bussAddressWordsTake e ops s
    let expected := bussAddressPreparationEntry [] address out e mirror addrHead
    ∃ z, bussContinue M w time (some (bussAddressPreparationEntry ops address s e mirror addrHead))
          steps = some z ∧
      holzerLogtimeAction M w (time + steps) z = none ∧
      z.head = expected.head ∧ z.cells = expected.cells := by
  induction ops generalizing time s with
  | nil => exact ⟨bussAddressPreparationEntry [] address s e mirror addrHead, rfl, rfl, rfl, rfl⟩
  | cons op ops ih =>
      let F := bussAddressField op.2 op.1
      let G := (bussAddressPreparation ops).2
      let start : Option Bool → Fin (bussFieldSequence op.2).1 → Fin (bussAddressPreparation ops).1 :=
        fun b _ => G.start b
      let a := bussFieldSequenceSteps e op.2
      let next := addressWordsTake e s op
      let entry := bussAddressFieldEntry op.2 op.1 address s.quotient s.fields e mirror addrHead
      obtain ⟨middle, hfirst, hs₁, hh, hc⟩ :=
        bussAddressField_run op.2 op.1 w address s.quotient s.fields time e mirror addrHead
      obtain ⟨v, hsecond, hs₂, hh₂, hc₂⟩ := ih next (time + a + 1)
      obtain ⟨hhead, hcells⟩ :=
        bussAddressFieldEntry_sameTapes [] [] op.1 0 address next.quotient next.fields e mirror addrHead
      have hmiddle : bussControlRestart G start none middle =
          bussAddressPreparationEntry ops address next e mirror addrHead :=
        bussConfig_eq rfl (hh.trans hhead) (hc.trans hcells)
      rw [← hmiddle] at hsecond
      have hrun := bussControlCompose_continue F G start w none time a
        (bussAddressPreparationSteps e ops) entry middle v hfirst hs₁ hsecond
      let z := bussControlComposeRight F G start none v
      have hsteps : bussAddressPreparationSteps e (op :: ops) =
          a + 1 + bussAddressPreparationSteps e ops := rfl
      refine ⟨z, ?_, ?_, ?_, ?_⟩
      · rw [hsteps]
        have ht := bussAddressFieldEntry_sameTapes [] op.2 0 op.1
          address s.quotient s.fields e mirror addrHead
        have he : bussAddressPreparationEntry (op :: ops) address s e mirror addrHead =
            bussControlComposeLeft F G start none entry := bussConfig_eq rfl ht.1 ht.2
        rw [he]
        exact hrun
      · change holzerLogtimeAction (bussControlCompose F G start) w
          (time + bussAddressPreparationSteps e (op :: ops)) z = none
        have ht : time + bussAddressPreparationSteps e (op :: ops) =
            time + a + 1 + bussAddressPreparationSteps e ops := by rw [hsteps]; omega
        rw [ht]
        exact bussControlComposeRight_blocked F G start w none _ v hs₂
      · exact hh₂
      · exact hc₂


private theorem fieldSequenceSteps_log (passes : List ℕ) :
    ∃ C, ∀ n, bussFieldSequenceSteps (bussRulerExponent n) passes ≤
      C * (Nat.log 2 (n + 2) + 1) := by
  induction passes with
  | nil =>
      exact ⟨0, fun n => by simp [bussFieldSequenceSteps]⟩
  | cons p ps ih =>
      obtain ⟨C, hc⟩ := ih
      refine ⟨6 + (2 * p + 5) + C, fun n => ?_⟩
      let L := Nat.log 2 (n + 2) + 1
      have hL : 1 ≤ L := by dsimp [L]; omega
      have he₀ := bussRulerExponent_time n
      have he : 3 * bussRulerExponent n ≤ 6 * L := by
        change bussRulerExponent n + 2 ≤ 2 * L at he₀
        omega
      have hp : 2 * p + 5 ≤ (2 * p + 5) * L := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * p + 5) hL
      change 3 * bussRulerExponent n + 2 * p + 5 +
        bussFieldSequenceSteps (bussRulerExponent n) ps ≤ (6 + (2 * p + 5) + C) * L
      rw [Nat.add_mul, Nat.add_mul]
      have ht := hc n
      change bussFieldSequenceSteps (bussRulerExponent n) ps ≤ C * L at ht
      calc
        _ = 3 * bussRulerExponent n + (2 * p + 5) +
            bussFieldSequenceSteps (bussRulerExponent n) ps := by omega
        _ ≤ 6 * L + (2 * p + 5) * L + C * L :=
          Nat.add_le_add (Nat.add_le_add he hp) ht

/-- Every fixed schedule of field extractions has logarithmic
duration with the recovered input-length ruler. -/
theorem bussAddressPreparationSteps_log (ops : List (Fin 4 × List ℕ)) :
    ∃ C, ∀ n, bussAddressPreparationSteps (bussRulerExponent n) ops ≤
      C * (Nat.log 2 (n + 2) + 1) := by
  induction ops with
  | nil => exact ⟨0, fun n => by simp [bussAddressPreparationSteps]⟩
  | cons op ops ih =>
      obtain ⟨C, hc⟩ := fieldSequenceSteps_log op.2
      obtain ⟨D, hd⟩ := ih
      refine ⟨C + 1 + D, fun n => ?_⟩
      change bussFieldSequenceSteps (bussRulerExponent n) op.2 + 1 +
        bussAddressPreparationSteps (bussRulerExponent n) ops ≤ _
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have ht := hc n
      have ht' := hd n
      omega

/-- Compile-time contribution to the width of an encoded slot.
Each actual head contributes one more bit per ruler cell. -/
def bussDyadicWidthConstant (k q : ℕ) : ℕ :=
  Nat.log 2 (q + 1) + 1 + 2 * k + (k + 2)

/-- The column, row, and layer fields use a width affine in the ruler. -/
theorem bussDyadicWidth_eq (k q n : ℕ) :
    dyadicConfigWidth k q n = 2 ^ (k * bussRulerExponent n + bussDyadicWidthConstant k q) := by
  rw [dyadicConfigWidth_pow, dyadicPositionBits, bussDyadicWidthConstant, Nat.add_mul,
    Nat.mul_comm (bussRulerExponent n) k]
  congr 1
  omega

/-- Distribute the fixed part of a width across one pass per ruler unit. -/
def bussFieldWidthPasses (k C : ℕ) : List ℕ := C :: List.replicate (k - 1) 0

/-- The repeated sweeps have the intended affine width. -/
theorem bussFieldWidthPasses_eq (e k C : ℕ) (hk : 0 < k) :
    bussFieldSequenceWidth e (bussFieldWidthPasses k C) = k * e + C := by
  unfold bussFieldSequenceWidth bussFieldWidthPasses
  simp only [List.map_cons, List.map_replicate, Nat.add_zero, List.sum_cons, List.sum_replicate,
    nsmul_eq_mul]
  have hm : k * e = (k - 1) * e + e := by
    calc
      _ = (k - 1 + 1) * e := congrArg (fun x => x * e) (by omega)
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  change e + C + (k - 1) * e = k * e + C
  rw [hm]
  ac_rfl

/-- The mounted sweeps produce the column, row, low layer and
high layer fields in that order. The last sweep may zero-fill
any unused high bits of the capped quotient. -/
def bussDyadicAddressPasses (k q lastCount lastConstant : ℕ) : List (Fin 4 × List ℕ) :=
  let C := bussDyadicWidthConstant k q
  [(0, bussFieldWidthPasses k (C + 1)), (1, bussFieldWidthPasses k C),
    (2, bussFieldWidthPasses k C), (3, bussFieldWidthPasses lastCount lastConstant)]

/-- Starting with blank field tapes, the extraction sequence writes
the successive little-endian slices of the supplied quotient. -/
theorem bussDyadicAddressPasses_values (k q e lastCount lastConstant : ℕ)
    (hk : 0 < k) (hlast : 0 < lastCount) (quotient : List Bool) :
    let m := k * e + bussDyadicWidthConstant k q
    let out := bussAddressWordsTake e (bussDyadicAddressPasses k q lastCount lastConstant)
      ⟨quotient, fun _ => []⟩
    let z := bussBinaryValue quotient
    bussLowValue (out.fields 0) = z % 2 ^ (m + 1) ∧
      bussLowValue (out.fields 1) = (z / 2 ^ (m + 1)) % 2 ^ m ∧
      bussLowValue (out.fields 2) = ((z / 2 ^ (m + 1)) / 2 ^ m) % 2 ^ m ∧
      bussLowValue (out.fields 3) =
        (((z / 2 ^ (m + 1)) / 2 ^ m) / 2 ^ m) % 2 ^ (lastCount * e + lastConstant) := by
  simp only [bussAddressWordsTake, bussDyadicAddressPasses, List.foldl_cons, List.foldl_nil,
    addressWordsTake, bussFieldWidthPasses_eq e k _ hk, bussFieldWidthPasses_eq e lastCount _ hlast]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
    Function.update_of_ne h03, Function.update_of_ne h12, Function.update_of_ne h13,
    Function.update_of_ne h23, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
    Function.update_of_ne h03.symm, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
    Function.update_of_ne h23.symm, List.nil_append, bussFieldBits_value, bussFieldHigh_value,
    Nat.add_assoc, and_self]

private theorem quotient_width_bound (q : List Bool) : bussBinaryValue q < 2 ^ q.length := by
  induction q using List.reverseRecOn with
  | nil => decide
  | append_singleton q bit ih =>
      have hb : bit.toNat < 2 := by cases bit <;> decide
      rw [bussBinaryValue_snoc, List.length_append, List.length_singleton, pow_succ']
      omega

/-- Giving the last pass room for the entire capped quotient leaves
its high field untruncated. The two layer fields reassemble the
numerical layer read by the serializer. -/
theorem bussDyadicAddressPasses_layer (k q e lastCount lastConstant : ℕ)
    (hk : 0 < k) (hlast : 0 < lastCount) (quotient : List Bool)
    (hwidth : quotient.length ≤ lastCount * e + lastConstant) :
    let m := k * e + bussDyadicWidthConstant k q
    let S := dyadicLayerStride (2 ^ m)
    let R := dyadicRowStride (2 ^ m)
    let out := bussAddressWordsTake e (bussDyadicAddressPasses k q lastCount lastConstant)
      ⟨quotient, fun _ => []⟩
    let z := bussBinaryValue quotient
    let l := z / S
    bussLowValue (out.fields 0) = z % S % R ∧
    bussLowValue (out.fields 1) = z % S / R ∧
    bussLowValue (out.fields 2) = l % 2 ^ m ∧
    bussLowValue (out.fields 3) = l / 2 ^ m := by
  let m := k * e + bussDyadicWidthConstant k q
  let z := bussBinaryValue quotient
  obtain ⟨hc, hr, hlo, hhi⟩ := bussDyadicAddressPasses_values k q e lastCount lastConstant hk hlast quotient
  have hz : z < 2 ^ (lastCount * e + lastConstant) := (quotient_width_bound quotient).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth)
  have hhigh : ((z / 2 ^ (m + 1)) / 2 ^ m) / 2 ^ m < 2 ^ (lastCount * e + lastConstant) :=
    ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))).trans_lt hz
  have hl : z / dyadicLayerStride (2 ^ m) = (z / 2 ^ (m + 1)) / 2 ^ m := by
    rw [dyadicToken_layer_field, Nat.add_comm m (m + 1), pow_add, Nat.div_div_eq_div_mul]
  refine ⟨hc.trans ?_, hr.trans ?_, hlo.trans ?_, hhi.trans ?_⟩
  · simpa only [bussBinaryField, pow_zero, Nat.div_one] using (dyadicToken_column_field m z).symm
  · exact (dyadicToken_row_field m z).symm
  · rw [hl]
  · rw [hl, Nat.mod_eq_of_lt hhigh]

private theorem bussAddressFieldPosition_injective : Function.Injective bussAddressFieldPosition := by
  intro a b h
  have hv := congrArg (fun i : Fin 9 => i.val) h
  change 5 + a.val = 5 + b.val at hv
  exact Fin.ext (by omega)

private def fieldWidths (e : ℕ) (ops : List (Fin 4 × List ℕ)) (i : Fin 4) : ℕ :=
  (ops.map (fun op => if op.1 = i then bussFieldSequenceWidth e op.2 else 0)).sum

private theorem fieldWords_length (e : ℕ) (ops : List (Fin 4 × List ℕ)) (s : BussAddressWords) (i : Fin 4) :
    ((bussAddressWordsTake e ops s).fields i).length = (s.fields i).length + fieldWidths e ops i := by
  induction ops generalizing s with
  | nil => simp [bussAddressWordsTake, fieldWidths]
  | cons op ops ih =>
      change ((bussAddressWordsTake e ops (addressWordsTake e s op)).fields i).length = _
      rw [ih]
      by_cases h : i = op.1
      · subst i
        simp [addressWordsTake, fieldWidths, bussFieldBits, Nat.add_assoc]
      · have h' : op.1 ≠ i := Ne.symm h
        simp [addressWordsTake, fieldWidths, h, h']

/-- The four dyadic fields are written to their declared widths, with
leading zero fill when the supplied quotient is shorter. -/
theorem bussDyadicAddressPasses_lengths (k q e lastCount lastConstant : ℕ)
    (hk : 0 < k) (hlast : 0 < lastCount) (quotient : List Bool) :
    let m := k * e + bussDyadicWidthConstant k q
    let out := bussAddressWordsTake e (bussDyadicAddressPasses k q lastCount lastConstant)
      ⟨quotient, fun _ => []⟩
    (out.fields 0).length = m + 1 ∧ (out.fields 1).length = m ∧
      (out.fields 2).length = m ∧ (out.fields 3).length = lastCount * e + lastConstant := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  simp only [fieldWords_length, bussDyadicAddressPasses, fieldWidths, List.length_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true,
    ite_eq_right h01, ite_eq_right h02, ite_eq_right h03, ite_eq_right h12, ite_eq_right h13, ite_eq_right h23,
    ite_eq_right h01.symm, ite_eq_right h02.symm, ite_eq_right h03.symm, ite_eq_right h12.symm, ite_eq_right h13.symm, ite_eq_right h23.symm,
    Nat.zero_add, Nat.add_zero, bussFieldWidthPasses_eq e k _ hk,
    bussFieldWidthPasses_eq e lastCount _ hlast, Nat.add_assoc, and_self]

private theorem fieldSequenceWidth_le_steps (e : ℕ) (passes : List ℕ) :
    bussFieldSequenceWidth e passes ≤ bussFieldSequenceSteps e passes := by
  induction passes with
  | nil => rfl
  | cons C passes ih =>
      change e + C + bussFieldSequenceWidth e passes ≤ 3 * e + 2 * C + 5 + bussFieldSequenceSteps e passes
      omega

/-- Starting with blank destinations, each field's width is bounded
by the preparation's elapsed steps. -/
theorem bussAddressWordsTake_width_le (e : ℕ) (ops : List (Fin 4 × List ℕ)) (quotient : List Bool)
    (i : Fin 4) :
    ((bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩).fields i).length ≤
      bussAddressPreparationSteps e ops := by
  rw [fieldWords_length]
  change 0 + fieldWidths e ops i ≤ bussAddressPreparationSteps e ops
  rw [Nat.zero_add]
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      change (if op.1 = i then bussFieldSequenceWidth e op.2 else 0) + fieldWidths e ops i ≤
        bussFieldSequenceSteps e op.2 + 1 + bussAddressPreparationSteps e ops
      have hb := fieldSequenceWidth_le_steps e op.2
      split <;> omega

def addressRewindDistances (ops : List (Fin 4 × List ℕ)) : List (Fin 9 × ℕ) :=
  ops.flatMap (fun op => op.2.map (fun C => (bussAddressFieldPosition op.1, C)))

/-- Rewind every field destination by the distance emitted during
its extraction passes. -/
def bussAddressRewind (ops : List (Fin 4 × List ℕ)) : List (BussRulerMoveSpec 7) :=
  (addressRewindDistances ops).map (fun m => (m.1, m.2, Agafonov.Holzer.Logspace.Move.left))

private theorem rewind_distances (e : ℕ) (ops : List (Fin 4 × List ℕ)) (i : Fin 4) :
    ((addressRewindDistances ops).map (fun m => if m.1 = bussAddressFieldPosition i then e + m.2 else 0)).sum =
      fieldWidths e ops i := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      simp only [addressRewindDistances, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, fieldWidths, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      by_cases h : op.1 = i
      · simp [h, bussFieldSequenceWidth]
      · have he : bussAddressFieldPosition op.1 ≠ bussAddressFieldPosition i := fun he => h (bussAddressFieldPosition_injective he)
        simp [h, he]

/-- After extraction and rewind, each head is again at the blank
following its original field. Initially blank fields start at zero. -/
theorem bussAddressRewind_head (ops : List (Fin 4 × List ℕ)) (address : List Bool)
    (s : BussAddressWords) (e mirror addrHead : ℕ) (i : Fin 4) :
    let out := bussAddressWordsTake e ops s
    let z := bussAddressPreparationEntry [] address out e mirror addrHead
    bussRulerMovesHeads e (bussAddressRewind ops) z.head (bussAddressFieldPosition i) = (s.fields i).length := by
  let out := bussAddressWordsTake e ops s
  let z := bussAddressPreparationEntry [] address out e mirror addrHead
  have hh : z.head (bussAddressFieldPosition i) = (out.fields i).length :=
    (bussAddressFieldEntry_slot [] 0 i address out.quotient out.fields e mirror addrHead).1
  change bussRulerMovesHeads e (bussAddressRewind ops) z.head (bussAddressFieldPosition i) = _
  rw [bussAddressRewind, bussRulerMovesHeads_left, rewind_distances, hh, fieldWords_length,
    Nat.add_sub_cancel]

private theorem addressRewind_target (ops : List (Fin 4 × List ℕ)) :
    ∀ m ∈ bussAddressRewind ops, m.1 ≠ 0 := by
  intro m hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  obtain ⟨op, _, hop⟩ := List.mem_flatMap.mp hu
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hop
  intro he
  have hv := congrArg (fun i : Fin 9 => i.val) he
  change 5 + op.1.val = 0 at hv
  omega

abbrev addressRewindRoutine (ops : List (Fin 4 × List ℕ)) :=
  BussRoutine.ofMachine (bussRulerMoves (bussAddressRewind ops))

/-- Extract the address fields and bring the scan heads back to the
first bit of each field. -/
abbrev bussAddressExtract (ops : List (Fin 4 × List ℕ)) : HolzerLogtimeMachine :=
  let G := addressRewindRoutine ops
  bussControlCompose (bussAddressPreparation ops).2 G (fun b _ => G.start b)

/-- Start extraction with the capped quotient and blank field tapes. -/
def bussAddressExtractEntry (ops : List (Fin 4 × List ℕ)) (address quotient : List Bool)
    (e mirror addrHead : ℕ) : HolzerLogtimeConfig (bussAddressExtract ops) :=
  let F := (bussAddressPreparation ops).2
  let G := addressRewindRoutine ops
  bussControlComposeLeft F G (fun b _ => G.start b) none
    (bussAddressPreparationEntry ops address ⟨quotient, fun _ => []⟩ e mirror addrHead)

/-- Each extracted field is readable from the origin at the stopped
configuration and the preparation and rewind take their exact times. -/
theorem bussAddressExtract_run (ops : List (Fin 4 × List ℕ)) (w address quotient : List Bool)
    (time e mirror addrHead : ℕ) :
    let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
    let steps := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
    ∃ z, bussContinue (bussAddressExtract ops) w time
      (some (bussAddressExtractEntry ops address quotient e mirror addrHead)) steps = some z ∧
      holzerLogtimeAction (bussAddressExtract ops) w (time + steps) z = none ∧
      z.head 0 = e + 1 ∧ z.cells 0 = bussRulerIndexTape e ∧
      ∀ i : Fin 4, z.head (bussAddressFieldPosition i) = 0 ∧
        z.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl := by
  let s : BussAddressWords := ⟨quotient, fun _ => []⟩
  let out := bussAddressWordsTake e ops s
  let F := (bussAddressPreparation ops).2
  let G := addressRewindRoutine ops
  let send : Option Bool → Fin (bussAddressPreparation ops).1 → Fin (bussRulerMoves (bussAddressRewind ops)).control :=
    fun b _ => G.start b
  let a := bussAddressPreparationSteps e ops
  let b := bussRulerMovesSteps e (bussAddressRewind ops)
  let expected := bussAddressPreparationEntry [] address out e mirror addrHead
  obtain ⟨middle, hm, hb, hh, hc⟩ := bussAddressPreparation_run ops w address s time e mirror addrHead
  have hruler := bussAddressFieldEntry_lower [] 0 0 address out.quotient out.fields e mirror addrHead
  have hhead : middle.head 0 = e + 1 := by
    rw [hh]
    exact hruler.1
  have hcell : middle.cells 0 = bussRulerIndexTape e := by
    rw [hc]
    exact hruler.2
  obtain ⟨v, hv, hvb, vh, vc⟩ := bussRulerMoves_run (bussAddressRewind ops) w (time + a + 1)
    none e middle.head middle.cells (addressRewind_target ops) hhead hcell
  let z := bussControlComposeRight F G send none v
  have hrun := bussControlCompose_continue F G send w none time a b
    (bussAddressPreparationEntry ops address s e mirror addrHead) middle v hm hb hv
  refine ⟨z, hrun, ?_, ?_, ?_, ?_⟩
  · have hs := bussControlComposeRight_blocked F G send w none _ v hvb
    simpa only [Nat.add_assoc] using hs
  · change v.head 0 = e + 1
    rw [vh, bussRulerMovesHeads_zero e _ _ (addressRewind_target ops), hhead]
  · exact (congrFun vc 0).trans hcell
  · intro i
    have hs := bussAddressRewind_head ops address s e mirror addrHead i
    have ht := bussAddressFieldEntry_slot [] 0 i address out.quotient out.fields e mirror addrHead
    change v.head (bussAddressFieldPosition i) = 0 ∧ v.cells (bussAddressFieldPosition i) = _
    rw [vh, vc, hh, hc]
    exact ⟨hs, ht.2⟩

private theorem rewind_steps_log (moves : List (BussRulerMoveSpec 7)) :
    ∃ C, ∀ n, bussRulerMovesSteps (bussRulerExponent n) moves ≤
      C * (Nat.log 2 (n + 2) + 1) := by
  induction moves with
  | nil => exact ⟨0, by intro n; simp [bussRulerMovesSteps]⟩
  | cons move moves ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨4 + (move.2.1 + 6) + C, fun n => ?_⟩
      let L := Nat.log 2 (n + 2) + 1
      have hL : 1 ≤ L := by dsimp [L]; omega
      have he := bussRulerExponent_time n
      change bussRulerExponent n + 2 ≤ 2 * L at he
      have hconstant : move.2.1 + 6 ≤ (move.2.1 + 6) * L := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (move.2.1 + 6) hL
      have htail := hC n
      change 2 * bussRulerExponent n + move.2.1 + 6 +
        bussRulerMovesSteps (bussRulerExponent n) moves ≤ (4 + (move.2.1 + 6) + C) * L
      rw [Nat.add_mul, Nat.add_mul]
      change bussRulerMovesSteps (bussRulerExponent n) moves ≤ C * L at htail
      omega

/-- Extracting and rewinding a fixed address schedule takes time
bounded by a constant times the length of the input ruler. -/
theorem bussAddressExtract_log (ops : List (Fin 4 × List ℕ)) :
    ∃ C, ∀ n,
      bussAddressPreparationSteps (bussRulerExponent n) ops + 1 +
          bussRulerMovesSteps (bussRulerExponent n) (bussAddressRewind ops) ≤
        C * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨C, hC⟩ := bussAddressPreparationSteps_log ops
  obtain ⟨D, hD⟩ := rewind_steps_log (bussAddressRewind ops)
  refine ⟨C + 1 + D, fun n => ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hc := hC n
  have hd := hD n
  omega


end

end Agafonov.Closing.Holzer2
