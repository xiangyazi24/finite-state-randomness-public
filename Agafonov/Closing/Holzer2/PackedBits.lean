module
public import Agafonov.Closing.Holzer2.PackedScan
public import Agafonov.Holzer.LayerGapConfigSlots
@[expose] public section

/-!
# Binary ripple updates in interleaved coordinates

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 4.
Each group supplies one bit of each virtual high coordinate. The
carry or borrow for one coordinate passes through groups in order.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

def groupEquiv (b : ℕ) : (Fin b → Fin 2) ≃ Fin (2 ^ b) :=
  layerGapDigitsEquiv 2 b (by decide)

/-- A group's bit at the specified coordinate (Monien, Lemma 4). -/
def groupBit {b : ℕ} (d : Fin (2 ^ b)) (i : Fin b) : Fin 2 :=
  (groupEquiv b).symm d i

/-- Evaluate one bit track of the group sequence (Monien, Lemma 4). -/
def groupTrack {b : ℕ} (i : Fin b) (ds : List (Fin (2 ^ b))) : ℕ :=
  packedGroups (ds.map fun d => groupBit d i)

private theorem track_cons {b : ℕ} (i : Fin b) (d : Fin (2 ^ b)) (ds : List (Fin (2 ^ b))) :
    groupTrack i (d :: ds) = (groupBit d i).val + 2 * groupTrack i ds := rfl

/-- A bit track fits in as many bits as there are groups (Monien, Lemma 4). -/
theorem groupTrack_lt {b : ℕ} (i : Fin b) (ds : List (Fin (2 ^ b))) :
    groupTrack i ds < 2 ^ ds.length := by
  simpa only [groupTrack, List.length_map] using
    (packedGroups_lt (ds.map fun d => groupBit d i))

def replaceBit {b : ℕ} (d : Fin (2 ^ b)) (i : Fin b) (bit : Fin 2) : Fin (2 ^ b) :=
  groupEquiv b (Function.update ((groupEquiv b).symm d) i bit)

private theorem replaceBit_read {b : ℕ} (d : Fin (2 ^ b)) (i j : Fin b) (bit : Fin 2) :
    groupBit (replaceBit d i bit) j = Function.update (groupBit d) i bit j := by
  simp only [groupBit, replaceBit, Equiv.symm_apply_apply]
  rfl

/-- The initial high digits are zero and only the stop bit is set
(Monien, Lemma 4). -/
def packedSeed {b : ℕ} (marker : Fin b) : Fin (2 ^ b) :=
  groupEquiv b (fun i => if i = marker then 1 else 0)

def zeroGroup (b : ℕ) : Fin (2 ^ b) :=
  groupEquiv b (fun _ => 0)

private theorem zeroGroup_value (b : ℕ) : (zeroGroup b).val = 0 := by
  change headRadixValue 2 (fun _ : Fin b => (0 : Fin 2)) = 0
  simp [headRadixValue]

private theorem packedSeed_bit {b : ℕ} (marker i : Fin b) :
    groupBit (packedSeed marker) i = if i = marker then 1 else 0 := by
  simp [groupBit, packedSeed]

private theorem zeroGroup_bit (b : ℕ) (i : Fin b) : groupBit (zeroGroup b) i = 0 := by
  simp [groupBit, zeroGroup]

/-- The low groups are all zero before the first simulated step
(Monien, Lemma 4). -/
def seedGroups {b : ℕ} (marker : Fin b) (r : ℕ) : List (Fin (2 ^ b)) :=
  List.replicate r (zeroGroup b) ++ [packedSeed marker]

/-- The seed has the required number of bit groups (Monien, Lemma 4). -/
theorem seedGroups_length {b : ℕ} (marker : Fin b) (r : ℕ) :
    (seedGroups marker r).length = r + 1 := by simp [seedGroups]

/-- The high place value times the marked group is the initial packed
coordinate (Monien, Lemma 4). -/
theorem seedGroups_value {b : ℕ} (marker : Fin b) (r : ℕ) :
    packedGroups (seedGroups marker r) = (packedSeed marker).val * (2 ^ b) ^ r := by
  have hz (s : ℕ) : packedGroups (List.replicate s (zeroGroup b)) = 0 := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.replicate_succ]
      change (zeroGroup b).val + 2 ^ b * packedGroups (List.replicate s (zeroGroup b)) = 0
      rw [zeroGroup_value, ih]
      simp
  have hsingle : packedGroups [packedSeed marker] = (packedSeed marker).val := by
    change (packedSeed marker).val + 2 ^ b * 0 = _
    simp
  simp [seedGroups, packedGroups_append, hz, hsingle, Nat.mul_comm]

/-- The seed has a single stop bit at the top (Monien, Lemma 4). -/
theorem seedGroups_terminated {b : ℕ} (marker : Fin b) (r : ℕ) :
    GroupTerminated (fun d => decide ((groupBit d marker).val = 1)) (seedGroups marker r) := by
  induction r with
  | zero =>
    exact .last _ (by simp [packedSeed_bit])
  | succ r ih =>
    simpa only [seedGroups, List.replicate_succ, List.cons_append] using
      (GroupTerminated.more (zeroGroup b) (seedGroups marker r) (by simp [zeroGroup_bit]) ih)

/-- Every simulated head starts with a zero high digit (Monien, Lemma 4). -/
theorem seedGroups_track {b : ℕ} (marker i : Fin b) (h : i ≠ marker) (r : ℕ) :
    groupTrack i (seedGroups marker r) = 0 := by
  induction r with
  | zero => simp [seedGroups, groupTrack, packedSeed_bit, h, packedGroups]
  | succ r ih =>
    change groupTrack i (List.replicate (r + 1) (zeroGroup b) ++ [packedSeed marker]) = 0
    rw [List.replicate_succ, List.cons_append, track_cons, zeroGroup_bit]
    change 0 + 2 * groupTrack i (seedGroups marker r) = 0
    rw [ih]

/-- State of one ripple update. The final flags describe the produced
track (Monien, Lemma 4). -/
structure RippleState where
  pending : Bool
  zero : Bool
  full : Bool
  deriving DecidableEq, Fintype

/-- The carry or borrow starts pending and both output flags start true. -/
def rippleStart : RippleState := ⟨true, true, true⟩

def rippleBit (s : RippleState) (old : Fin 2) : Fin 2 :=
  if s.pending then ⟨1 - old.val, by omega⟩ else old

def rippleNext (up : Bool) (s : RippleState) (old : Fin 2) : RippleState :=
  let bit := rippleBit s old
  ⟨s.pending && (if up then decide (old.val = 1) else decide (old.val = 0)),
    s.zero && decide (bit.val = 0), s.full && decide (bit.val = 1)⟩

/-- Change a single bit of one group and propagate the finite ripple
state (Monien, Lemma 4). -/
def rippleGroup {b : ℕ} (up : Bool) (i : Fin b) (s : RippleState)
    (d : Fin (2 ^ b)) : Fin (2 ^ b) × RippleState :=
  let old := groupBit d i
  (replaceBit d i (rippleBit s old), rippleNext up s old)

private theorem rippleGroup_bit {b : ℕ} (up : Bool) (i : Fin b)
    (s : RippleState) (d : Fin (2 ^ b)) :
    groupBit (rippleGroup up i s d).1 i = rippleBit s (groupBit d i) := by
  simp [rippleGroup, replaceBit_read]

private theorem rippleGroup_other {b : ℕ} (up : Bool) (i j : Fin b) (h : j ≠ i)
    (s : RippleState) (d : Fin (2 ^ b)) :
    groupBit (rippleGroup up i s d).1 j = groupBit d j := by
  simp [rippleGroup, replaceBit_read, h]

private theorem rippleBit_balance (up : Bool) (s : RippleState) (old : Fin 2) :
    (rippleBit s old).val +
        (if up then 2 * (rippleNext up s old).pending.toNat else s.pending.toNat) =
      old.val + (if up then s.pending.toNat else 2 * (rippleNext up s old).pending.toNat) := by
  rcases s with ⟨p, z, m⟩
  fin_cases old <;> cases up <;> cases p <;> rfl

/-- The scan keeps the number of groups fixed (Monien, Lemma 4). -/
theorem scanGroups_length {B : ℕ} {σ : Type} (update : σ → Fin B → Fin B × σ)
    (s : σ) (ds : List (Fin B)) :
    (scanGroups update s ds).1.length = ds.length := by
  induction ds generalizing s with
  | nil => rfl
  | cons d rest ih => simp [scanGroups, ih]

/-- The binary update changes just its selected track (Monien, Lemma 4). -/
theorem rippleTrack_other {b : ℕ} (up : Bool) (i j : Fin b) (h : j ≠ i)
    (s : RippleState) (ds : List (Fin (2 ^ b))) :
    groupTrack j (scanGroups (rippleGroup up i) s ds).1 = groupTrack j ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d rest ih =>
    simp only [scanGroups, track_cons, rippleGroup_other up i j h, ih]

/-- A stop bit on a different track retains its unique position
(Monien, Lemma 4). -/
theorem rippleGroup_terminated {b : ℕ} (up : Bool) (i marker : Fin b) (h : marker ≠ i)
    (s : RippleState) {ds : List (Fin (2 ^ b))}
    (hd : GroupTerminated (fun d => decide ((groupBit d marker).val = 1)) ds) :
    GroupTerminated (fun d => decide ((groupBit d marker).val = 1))
      (scanGroups (rippleGroup up i) s ds).1 := by
  induction hd generalizing s with
  | last d hd =>
    refine .last _ ?_
    simpa only [rippleGroup_other up i marker h] using hd
  | more d ds hd _ ih =>
    refine .more _ _ ?_ (ih _)
    simpa only [rippleGroup_other up i marker h] using hd

/-- The carry or borrow balance for the complete selected track
(Monien, Lemma 4). -/
theorem rippleTrack_balance {b : ℕ} (up : Bool) (i : Fin b)
    (s : RippleState) (ds : List (Fin (2 ^ b))) :
    let result := scanGroups (rippleGroup up i) s ds
    groupTrack i result.1 +
        (if up then 2 ^ ds.length * result.2.pending.toNat else s.pending.toNat) =
      groupTrack i ds +
        (if up then s.pending.toNat else 2 ^ ds.length * result.2.pending.toNat) := by
  induction ds generalizing s with
  | nil => cases up <;> simp [scanGroups, groupTrack]
  | cons d rest ih =>
    have hb := rippleBit_balance up s (groupBit d i)
    have hr := ih (rippleNext up s (groupBit d i))
    simp only [scanGroups, track_cons, rippleGroup_bit, List.length_cons, pow_succ',
      Nat.mul_assoc]
    rw [show (rippleGroup up i s d).2 = rippleNext up s (groupBit d i) from rfl]
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb hr ⊢ <;> omega

/-- The scan detects a zero output digit, with the incoming zero flag
accounting for any earlier processed groups (Monien, Lemma 4). -/
theorem rippleTrack_zero {b : ℕ} (up : Bool) (i : Fin b)
    (s : RippleState) (ds : List (Fin (2 ^ b))) :
    let result := scanGroups (rippleGroup up i) s ds
    result.2.zero = (s.zero && decide (groupTrack i result.1 = 0)) := by
  induction ds generalizing s with
  | nil => simp [scanGroups, groupTrack, packedGroups]
  | cons d rest ih =>
    have hr := ih (rippleNext up s (groupBit d i))
    simp only [scanGroups, track_cons, rippleGroup_bit]
    rw [show (rippleGroup up i s d).2 = rippleNext up s (groupBit d i) from rfl, hr]
    simp only [rippleNext, Bool.and_assoc]
    let bit := rippleBit s (groupBit d i)
    let tail := groupTrack i (scanGroups (rippleGroup up i)
      (rippleNext up s (groupBit d i)) rest).1
    change (s.zero && (decide (bit.val = 0) && decide (tail = 0))) =
      (s.zero && decide (bit.val + 2 * tail = 0))
    have hiff : bit.val + 2 * tail = 0 ↔ bit.val = 0 ∧ tail = 0 := by omega
    apply congrArg (fun flag => s.zero && flag)
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact hiff.symm

/-- The scan detects a maximal output digit, with the incoming full flag
accounting for any earlier processed groups (Monien, Lemma 4). -/
theorem rippleTrack_full {b : ℕ} (up : Bool) (i : Fin b)
    (s : RippleState) (ds : List (Fin (2 ^ b))) :
    let result := scanGroups (rippleGroup up i) s ds
    result.2.full = (s.full && decide (groupTrack i result.1 + 1 = 2 ^ ds.length)) := by
  induction ds generalizing s with
  | nil => simp [scanGroups, groupTrack, packedGroups]
  | cons d rest ih =>
    have hr := ih (rippleNext up s (groupBit d i))
    simp only [scanGroups, track_cons, rippleGroup_bit, List.length_cons, pow_succ']
    rw [show (rippleGroup up i s d).2 = rippleNext up s (groupBit d i) from rfl, hr]
    simp only [rippleNext, Bool.and_assoc]
    let bit := rippleBit s (groupBit d i)
    let tail := groupTrack i (scanGroups (rippleGroup up i)
      (rippleNext up s (groupBit d i)) rest).1
    change (s.full && (decide (bit.val = 1) && decide (tail + 1 = 2 ^ rest.length))) =
      (s.full && decide (bit.val + 2 * tail + 1 = 2 * 2 ^ rest.length))
    have hb := bit.isLt
    have hiff : bit.val + 2 * tail + 1 = 2 * 2 ^ rest.length ↔
        bit.val = 1 ∧ tail + 1 = 2 ^ rest.length := by omega
    apply congrArg (fun flag => s.full && flag)
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact hiff.symm

/-- A legal increment adds one to the selected high digit (Monien, Lemma 4). -/
theorem rippleTrack_increment {b : ℕ} (i : Fin b) (ds : List (Fin (2 ^ b)))
    (h : groupTrack i ds + 1 < 2 ^ ds.length) :
    groupTrack i (scanGroups (rippleGroup true i) rippleStart ds).1 =
      groupTrack i ds + 1 := by
  let result := scanGroups (rippleGroup true i) rippleStart ds
  have he : groupTrack i result.1 + 2 ^ ds.length * result.2.pending.toNat =
      groupTrack i ds + 1 := by
    simpa only [result, rippleStart, Bool.toNat_true, ite_true] using
      (rippleTrack_balance true i rippleStart ds)
  change groupTrack i result.1 = groupTrack i ds + 1
  cases hp : result.2.pending <;> simp only [hp, Bool.toNat_true,
    Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at he <;> omega

/-- A legal decrement subtracts one from the selected high digit
(Monien, Lemma 4). -/
theorem rippleTrack_decrement {b : ℕ} (i : Fin b) (ds : List (Fin (2 ^ b)))
    (h : 0 < groupTrack i ds) :
    groupTrack i (scanGroups (rippleGroup false i) rippleStart ds).1 + 1 =
      groupTrack i ds := by
  let result := scanGroups (rippleGroup false i) rippleStart ds
  have he : groupTrack i result.1 + 1 =
      groupTrack i ds + 2 ^ ds.length * result.2.pending.toNat := by
    simpa only [result, rippleStart, Bool.toNat_true, Bool.false_eq_true, ite_false] using
      (rippleTrack_balance false i rippleStart ds)
  have hb := groupTrack_lt i result.1
  rw [show result.1.length = ds.length from scanGroups_length _ _ _] at hb
  change groupTrack i result.1 + 1 = groupTrack i ds
  cases hp : result.2.pending <;> simp only [hp, Bool.toNat_true,
    Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at he <;> omega


end Agafonov.Closing.Holzer2
