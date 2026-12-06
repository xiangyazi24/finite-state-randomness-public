module
public import Agafonov.Closing.Holzer2.PackedSimulation
public import Agafonov.Closing.Holzer2.PaddingStart
@[expose] public section

/-!
# Two-head simulation on an exponentially padded unary word

In Monien's padding from length `2 ^ r` to length `2 ^ (b * r)`,
one head stores `r` groups of `b` bits. Each virtual coordinate uses
one track, and the last track marks the top group. A second head
serves as scratch during one complete ripple scan per moving coordinate.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private abbrev PaddedMark := HolzerTapeSym (Fin 1)
private abbrev PaddedState (k q : ℕ) := Fin q × HolzerView (Fin 1) k

local instance twoHeadPaddingSymbolFintype : Fintype (HolzerTapeSym (Fin 1)) := holzerPackTapeFintype (Fin 1)

private def paddedWord (r : ℕ) : List (Fin 1) := List.replicate (2 ^ r) 0

private theorem paddedWord_length (r : ℕ) : (paddedWord r).length = 2 ^ r :=
  List.length_replicate

private def paddedCoord (U : ℕ) (m : PaddedMark) (p x : ℕ) : Prop :=
  match m with
  | .left => p = 0 ∧ x + 1 = U
  | .letter _ => p = x + 1
  | .right => p = U + 1 ∧ x = 0

private theorem paddedCoord_read {x : List (Fin 1)} {p : Fin (x.length + 2)}
    {m : PaddedMark} {v : ℕ} (hv : v < x.length)
    (h : paddedCoord x.length m p.val v) : m = HolzerRead x p := by
  cases m with
  | left => rw [HolzerRead, dite_eq_left h.1]
  | right =>
    have he := h.1
    have hleft : p.val ≠ 0 := by omega
    rw [HolzerRead, dite_eq_right hleft, dite_eq_left he]
  | letter a =>
    have he : p.val = v + 1 := h
    have hleft : p.val ≠ 0 := by omega
    have hright : p.val ≠ x.length + 1 := by omega
    rw [HolzerRead, dite_eq_right hleft, dite_eq_right hright]
    exact congrArg HolzerTapeSym.letter (Subsingleton.elim _ _)

private def paddedRightMark (m : PaddedMark) (f : Bool) : PaddedMark :=
  if m = .left then .letter 0 else if f then .right else .letter 0

private def paddedLeftMark (m : PaddedMark) (f : Bool) : PaddedMark :=
  if m = .right then .letter 0 else if f then .left else .letter 0

private theorem paddedCoord_right {U p p' x y : ℕ} {m : PaddedMark} {f : Bool}
    (h : paddedCoord U m p x) (hx : x < U) (hy : y < U)
    (hbal : y + (if f then U else 0) = x + 1)
    (hp : p' = p + 1) (hm : m ≠ .right) :
    paddedCoord U (paddedRightMark m f) p' y := by
  cases m with
  | right => exact (hm rfl).elim
  | left =>
    obtain ⟨hp0, hu⟩ := h
    change paddedCoord U (.letter 0) p' y
    change p' = y + 1
    cases f
    · change y + 0 = x + 1 at hbal
      omega
    · change y + U = x + 1 at hbal
      omega
  | letter a =>
    have ha : HolzerTapeSym.letter a ≠ .left := by
      intro he
      cases he
    rw [paddedRightMark, ite_eq_right ha]
    have hpos : p = x + 1 := h
    cases f
    · change y + 0 = x + 1 at hbal
      change p' = y + 1
      omega
    · change y + U = x + 1 at hbal
      exact ⟨by omega, by omega⟩

private theorem paddedCoord_left {U p p' x y : ℕ} {m : PaddedMark} {f : Bool}
    (h : paddedCoord U m p x) (hy : y < U)
    (hbal : y + 1 = x + (if f then U else 0))
    (hp : p' + 1 = p) (hm : m ≠ .left) :
    paddedCoord U (paddedLeftMark m f) p' y := by
  cases m with
  | left => exact (hm rfl).elim
  | right =>
    obtain ⟨hpU, hz⟩ := h
    change paddedCoord U (.letter 0) p' y
    change p' = y + 1
    cases f
    · change y + 1 = x + 0 at hbal
      omega
    · change y + 1 = x + U at hbal
      omega
  | letter a =>
    have ha : HolzerTapeSym.letter a ≠ .right := by
      intro he
      cases he
    rw [paddedLeftMark, ite_eq_right ha]
    have hpos : p = x + 1 := h
    cases f
    · change y + 1 = x + 0 at hbal
      change p' = y + 1
      omega
    · change y + 1 = x + U at hbal
      exact ⟨by omega, by omega⟩

private def paddedStore {k b : ℕ} (hb : k < b) (w : List Bool) (r : ℕ)
    (c : Fin 2 → ℕ) (ds : List (Fin (2 ^ b))) : Prop :=
  ds.length = r ∧ GroupTerminated (packedStop (packedMarker hb)) ds ∧
    w.length = (2 ^ b) ^ r ∧ c 0 = packedGroups ds ∧ c 1 = 0

private def paddedScan {k b : ℕ} (hb : k < b) (up : Bool) (i : Fin k) :
    HeadProg 2 RippleState :=
  scanPackedGroups (Nat.two_pow_pos b) 0 1 (packedStop (packedMarker hb))
    (rippleGroup up (packedTrack hb i)) rippleStart

private theorem ct_paddedScan {k b r : ℕ} (hb : k < b) {w : List Bool}
    (up : Bool) (i : Fin k) (c : Fin 2 → ℕ) (ds : List (Fin (2 ^ b)))
    (hc : paddedStore hb w r c ds) :
    CTr w (paddedScan hb up i) c (fun out z =>
      let result := scanGroups (rippleGroup up (packedTrack hb i)) rippleStart ds
      out = result.2 ∧ paddedStore hb w r z result.1 ∧
        ∀ j : Fin k, j ≠ i → groupTrack (packedTrack hb j) result.1 =
          groupTrack (packedTrack hb j) ds) := by
  obtain ⟨hlen, hstop, hN, hu, hs⟩ := hc
  have hN' : w.length = (2 ^ b) ^ (ds.length + ([] : List (Fin (2 ^ b))).length) := by
    simpa only [List.length_nil, Nat.add_zero, hlen] using hN
  have hu' : c 0 = packedGroups (ds ++ []) := by simpa only [List.append_nil] using hu
  refine ct_weaken (ct_scanPackedGroups (Nat.two_pow_pos b) 0 1 (by decide)
    (packedStop (packedMarker hb)) (rippleGroup up (packedTrack hb i))
    hstop [] hN' rippleStart c hu' hs) ?_
  rintro out z ⟨ho, hz, hzs, _⟩
  refine ⟨ho, ⟨(scanGroups_length _ _ _).trans hlen, ?_, hN, ?_, hzs⟩, ?_⟩
  · exact rippleGroup_terminated up _ _ (packedMarker_ne hb i) rippleStart hstop
  · simpa only [List.nil_append] using hz
  · intro j hj
    have hji : packedTrack hb j ≠ packedTrack hb i := by
      intro h
      have he : j.val = i.val := congrArg (fun v : Fin b => v.val) h
      exact hj (Fin.ext he)
    exact rippleTrack_other up _ _ hji rippleStart ds

private theorem paddedScan_right_balance {k b r : ℕ} (hb : k < b)
    (i : Fin k) (ds : List (Fin (2 ^ b))) (hr : ds.length = r) :
    let res := scanGroups (rippleGroup true (packedTrack hb i)) rippleStart ds
    groupTrack (packedTrack hb i) res.1 + (if res.2.pending then 2 ^ r else 0) =
      groupTrack (packedTrack hb i) ds + 1 := by
  let res := scanGroups (rippleGroup true (packedTrack hb i)) rippleStart ds
  change groupTrack (packedTrack hb i) res.1 + (if res.2.pending then 2 ^ r else 0) =
    groupTrack (packedTrack hb i) ds + 1
  have h := rippleTrack_balance true (packedTrack hb i) rippleStart ds
  change groupTrack (packedTrack hb i) res.1 + 2 ^ ds.length * res.2.pending.toNat =
    groupTrack (packedTrack hb i) ds + 1 at h
  rw [hr] at h
  cases hp : res.2.pending
  · rw [hp, Bool.toNat_false, Nat.mul_zero] at h
    exact h
  · rw [hp, Bool.toNat_true, Nat.mul_one] at h
    exact h

private theorem paddedScan_left_balance {k b r : ℕ} (hb : k < b)
    (i : Fin k) (ds : List (Fin (2 ^ b))) (hr : ds.length = r) :
    let res := scanGroups (rippleGroup false (packedTrack hb i)) rippleStart ds
    groupTrack (packedTrack hb i) res.1 + 1 =
      groupTrack (packedTrack hb i) ds + (if res.2.pending then 2 ^ r else 0) := by
  let res := scanGroups (rippleGroup false (packedTrack hb i)) rippleStart ds
  change groupTrack (packedTrack hb i) res.1 + 1 =
    groupTrack (packedTrack hb i) ds + (if res.2.pending then 2 ^ r else 0)
  have h := rippleTrack_balance false (packedTrack hb i) rippleStart ds
  change groupTrack (packedTrack hb i) res.1 + 1 =
    groupTrack (packedTrack hb i) ds + 2 ^ ds.length * res.2.pending.toNat at h
  rw [hr] at h
  cases hp : res.2.pending
  · rw [hp, Bool.toNat_false, Nat.mul_zero] at h
    exact h
  · rw [hp, Bool.toNat_true, Nat.mul_one] at h
    exact h

private def paddedMoveCoord {k b : ℕ} (hb : k < b) (i : Fin k) (m : PaddedMark) :
    HolzerDir → HeadProg 2 PaddedMark
  | .stay => .ret m
  | .right => headBind (paddedScan hb true i) fun out => .ret (paddedRightMark m out.pending)
  | .left => headBind (paddedScan hb false i) fun out => .ret (paddedLeftMark m out.pending)

private theorem ct_paddedMoveCoord {k b r : ℕ} (hb : k < b) {w : List Bool}
    (i : Fin k) (m : PaddedMark) (dir : HolzerDir) (p p' : ℕ)
    (c : Fin 2 → ℕ) (ds : List (Fin (2 ^ b)))
    (hstore : paddedStore hb w r c ds)
    (hc : paddedCoord (2 ^ r) m p (groupTrack (packedTrack hb i) ds))
    (hmove : (p' : ℤ) = (p : ℤ) + HolzerOffset dir)
    (hl : m = .left → dir ≠ .left) (hr : m = .right → dir ≠ .right) :
    CTr w (paddedMoveCoord hb i m dir) c (fun m' z =>
      ∃ es, paddedStore hb w r z es ∧
        paddedCoord (2 ^ r) m' p' (groupTrack (packedTrack hb i) es) ∧
        ∀ j : Fin k, j ≠ i → groupTrack (packedTrack hb j) es =
          groupTrack (packedTrack hb j) ds) := by
  have hin := (groupTrack_lt (packedTrack hb i) ds).trans_eq
    (congrArg (fun n => (2 : ℕ) ^ n) hstore.1)
  cases dir with
  | stay =>
    simp only [HolzerOffset, add_zero] at hmove
    have hp : p' = p := by omega
    subst p'
    exact ct_ret ⟨ds, hstore, hc, fun _ _ => rfl⟩
  | right =>
    have hp : p' = p + 1 := by
      simp only [HolzerOffset] at hmove
      omega
    refine ct_bind (ct_paddedScan hb true i c ds hstore) ?_
    rintro out z _ ⟨hout, hz, hframe⟩
    subst out
    refine ct_ret ⟨_, hz, ?_, hframe⟩
    exact paddedCoord_right hc hin ((groupTrack_lt (packedTrack hb i) _).trans_eq
        (congrArg (fun n => (2 : ℕ) ^ n) hz.1))
      (paddedScan_right_balance hb i ds hstore.1) hp (fun hm => hr hm rfl)
  | left =>
    have hp : p' + 1 = p := by
      simp only [HolzerOffset] at hmove
      omega
    refine ct_bind (ct_paddedScan hb false i c ds hstore) ?_
    rintro out z _ ⟨hout, hz, hframe⟩
    subst out
    refine ct_ret ⟨_, hz, ?_, hframe⟩
    exact paddedCoord_left hc ((groupTrack_lt (packedTrack hb i) _).trans_eq
        (congrArg (fun n => (2 : ℕ) ^ n) hz.1))
      (paddedScan_left_balance hb i ds hstore.1) hp (fun hm => hl hm rfl)

private def twoHeadPaddedRep {k q b : ℕ} (hb : k < b) (r : ℕ) {w : List Bool}
    (c : HolzerConfig k q (paddedWord r).length) (s : PaddedState k q)
    (u : HeadPos 2 w.length) : Prop :=
  s.1 = c.state ∧ ∃ ds, paddedStore hb w r (cvOf u) ds ∧
    ∀ i, paddedCoord (2 ^ r) (s.2 i) (c.pos i).val (groupTrack (packedTrack hb i) ds)

private theorem paddedRead_mark {k b r : ℕ} (hb : k < b)
    (i : Fin k) (m : PaddedMark) (p : Fin ((paddedWord r).length + 2))
    (ds : List (Fin (2 ^ b))) (hlen : ds.length = r)
    (h : paddedCoord (2 ^ r) m p.val (groupTrack (packedTrack hb i) ds)) :
    m = HolzerRead (paddedWord r) p := by
  have he := (congrArg (fun n => (2 : ℕ) ^ n) hlen).trans (paddedWord_length r).symm
  have hbnd := (groupTrack_lt (packedTrack hb i) ds).trans_eq he
  exact paddedCoord_read hbnd (Eq.mpr (congrArg
    (fun n => paddedCoord n m p.val (groupTrack (packedTrack hb i) ds))
    (paddedWord_length r)) h)

private def paddedMoveStep {k b : ℕ} (hb : k < b) (m : Fin k → HolzerDir)
    (i : Fin k) (view : HolzerView (Fin 1) k) : HeadProg 2 (HolzerView (Fin 1) k) :=
  headBind (paddedMoveCoord hb i (view i) (m i)) fun mark =>
    .ret (Function.update view i mark)

private def paddedAction {k q b : ℕ} (hb : k < b) (s : PaddedState k q)
    (a : HolzerAction k q) : HeadProg 2 (PaddedState k q) :=
  headBind (headTupleSeq (paddedMoveStep hb a.2) s.2) fun view =>
    .ret (a.1, view)

private theorem ct_twoHeadPaddedAction {k q b r : ℕ} (hb : k < b) {w : List Bool}
    (M : HolzerMachine (Fin 1) k q) (s : PaddedState k q) (a : HolzerAction k q)
    (p p' : HolzerConfig k q (paddedWord r).length) (c : Fin 2 → ℕ)
    (hc : ∃ ds, paddedStore hb w r c ds ∧
      ∀ i, paddedCoord (2 ^ r) (s.2 i) (p.pos i).val (groupTrack (packedTrack hb i) ds))
    (hmove : HolzerLocalStep M.instruction (paddedWord r) p a p') :
    CTr w (paddedAction hb s a) c (fun t z => t.1 = p'.state ∧
      ∃ ds, paddedStore hb w r z ds ∧
        ∀ i, paddedCoord (2 ^ r) (t.2 i) (p'.pos i).val (groupTrack (packedTrack hb i) ds)) := by
  let I (stage : ℕ) (view : HolzerView (Fin 1) k) (z : Fin 2 → ℕ) : Prop :=
    ∃ ds, paddedStore hb w r z ds ∧
      ∀ i, paddedCoord (2 ^ r) (view i)
        (if i.val < stage then (p'.pos i).val else (p.pos i).val) (groupTrack (packedTrack hb i) ds)
  have hinit : I 0 s.2 c := by
    obtain ⟨ds, hs, hcoord⟩ := hc
    refine ⟨ds, hs, fun i => ?_⟩
    simpa only [Nat.not_lt_zero, ite_false] using hcoord i
  have hstep (i : Fin k) (view : HolzerView (Fin 1) k) (z : Fin 2 → ℕ)
      (hi : I i.val view z) :
      CTr w (paddedMoveStep hb a.2 i view) z (I (i.val + 1)) := by
    obtain ⟨ds, hs, hcoords⟩ := hi
    have hcurrent : paddedCoord (2 ^ r) (view i) (p.pos i).val
        (groupTrack (packedTrack hb i) ds) := by
      simpa only [lt_irrefl, ite_false] using hcoords i
    have hview := paddedRead_mark hb i (view i) (p.pos i) ds hs.1 hcurrent
    have hlegal := hmove.1.2 i
    unfold paddedMoveStep
    refine ct_bind (ct_paddedMoveCoord hb i (view i) (a.2 i) (p.pos i).val (p'.pos i).val
      z ds hs hcurrent (hmove.2.2 i) (fun h => hlegal.1 (hview.symm.trans h))
      (fun h => hlegal.2 (hview.symm.trans h))) ?_
    rintro mark v _ ⟨es, hv, hcoord, hframe⟩
    refine ct_ret ⟨es, hv, fun j => ?_⟩
    by_cases he : j = i
    · subst j
      simpa only [Function.update_self, Nat.lt_succ_self, ite_true] using hcoord
    · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simpa only [Function.update_of_ne he, hlt, hframe j he] using hcoords j
  unfold paddedAction
  refine ct_bind (ct_headTupleSeq (paddedMoveStep hb a.2) I
    (fun i view z _ => hstep i view z) s.2 c hinit) ?_
  rintro view z _ ⟨ds, hz, hcoords⟩
  refine ct_ret ⟨hmove.2.1.symm, ds, hz, fun i => ?_⟩
  have hi := hcoords i
  rwa [ite_eq_left i.isLt] at hi

private theorem twoHeadPaddedMacros {k q b : ℕ} (hb : k < b) (r : ℕ) (w : List Bool)
    (M : HolzerMachine (Fin 1) k q) :
    UnarySimulationMacros M (paddedWord r) w Prod.fst
      (fun s : PaddedState k q => .ret s.2) (paddedAction hb) (twoHeadPaddedRep hb r) := by
  constructor
  · intro c s u h
    exact h.1
  · intro c s u h
    apply transfer_returns_ret
    refine ⟨funext fun i => ?_, h⟩
    obtain ⟨ds, hstore, hcoord⟩ := h.2
    exact paddedRead_mark hb i (s.2 i) (c.pos i) ds hstore.1 (hcoord i)
  · intro c s u a z h hmove
    exact ct_twoHeadPaddedAction hb M s a c z (cvOf u) h.2 hmove u rfl

private def twoHeadPaddedInit {k b : ℕ} (hb : k < b) : HeadProg 2 Unit :=
  appendGroup (2 ^ b) 0 1 (packedSeed (packedMarker hb)).val

private def twoHeadPaddedStart {k q : ℕ} (M : HolzerMachine (Fin 1) k q) : PaddedState k q :=
  (M.start, fun _ => .letter 0)

private theorem twoHeadPaddedInit_returns {k q b : ℕ} (hb : k < b)
    (M : HolzerMachine (Fin 1) k q) {w : List Bool} (r : ℕ)
    (hN : w.length = 2 ^ (b * (r + 1))) (u : HeadPos 2 w.length) (hu : cvOf u = fun _ => 0) :
    TransferReturns w (twoHeadPaddedInit hb) u (fun _ v =>
      twoHeadPaddedRep hb (r + 1) (HolzerInitial M.start) (twoHeadPaddedStart M) v) := by
  let seed := packedSeed (packedMarker hb)
  have hpow : w.length = (2 ^ b) ^ (r + 1) := by rw [hN, pow_mul]
  have hmul : w.length = 2 ^ b * (2 ^ b) ^ r := by rw [hpow, pow_succ']
  have hcap : (fun _ : Fin 2 => 0) 0 + seed.val * (2 ^ b) ^ r ≤ w.length + 1 := by
    change 0 + seed.val * (2 ^ b) ^ r ≤ w.length + 1
    rw [Nat.zero_add, hmul]
    exact (Nat.mul_le_mul_right _ seed.isLt.le).trans (Nat.le_succ _)
  refine transfer_returns_weaken
    (ct_appendGroup (Nat.two_pow_pos b) hmul 0 1 (by decide) seed.val (fun _ => 0) hcap u hu) ?_
  rintro _ v ⟨hv, hs, _⟩
  refine ⟨rfl, seedGroups (packedMarker hb) r, ⟨seedGroups_length _ _,
    seedGroups_terminated _ _, hpow, ?_, hs⟩, fun i => ?_⟩
  · change cvOf v 0 = packedGroups (seedGroups (packedMarker hb) r)
    rw [seedGroups_value]
    simpa only [Nat.zero_add] using hv
  · have htrack := seedGroups_track (packedMarker hb) (packedTrack hb i)
      (packedMarker_ne hb i).symm r
    change 1 = groupTrack (packedTrack hb i) (seedGroups (packedMarker hb) r) + 1
    rw [htrack]

private def twoHeadPaddedMain {k q b : ℕ} (hb : k < b) (M : HolzerMachine (Fin 1) k q) :
    HeadProg 2 Bool :=
  headSeq (twoHeadPaddedInit hb)
    (.loop inferInstance (unarySimulationBody M Prod.fst
      (fun s : PaddedState k q => .ret s.2) (paddedAction hb)) (twoHeadPaddedStart M))

private theorem twoHeadPaddedMain_accepts {k q b : ℕ} (hb : k < b)
    (M : HolzerMachine (Fin 1) k q) {w : List Bool} (r : ℕ)
    (hN : w.length = 2 ^ (b * (r + 1))) (u : HeadPos 2 w.length) (hu : cvOf u = fun _ => 0) :
    (∃ v, HeadExec w (twoHeadPaddedMain hb M) u true v) ↔ HolzerUniformAccepts M (paddedWord (r + 1)) := by
  unfold twoHeadPaddedMain headSeq
  refine exec_accept_bind (twoHeadPaddedInit_returns hb M r hN u hu) ?_
  intro _ v hrep
  exact unarySimulation_loop_accepts
    (unarySimulationBody_round (twoHeadPaddedMacros hb (r + 1) w M)) hrep

private def twoHeadPaddedProgram {k q b : ℕ} (hb : k < b)
    (M : HolzerMachine (Fin 1) k q) : HeadProg 2 Bool := by
  classical
  exact paddingDispatch b (Nat.zero_lt_of_lt hb) 0 1
    (decide (HolzerUniformAccepts M (paddedWord 0))) (twoHeadPaddedMain hb M)

private theorem twoHeadPaddedProgram_accepts {k q b : ℕ} (hb : k < b)
    (M : HolzerMachine (Fin 1) k q) (w : List Bool) :
    (∃ v, HeadExec w (twoHeadPaddedProgram hb M) (headOrigin 2 w.length) true v) ↔
      ∃ r, w.length = 2 ^ (b * r) ∧ HolzerUniformAccepts M (paddedWord r) := by
  classical
  unfold twoHeadPaddedProgram
  refine paddingDispatch_accepts b (Nat.zero_lt_of_lt hb) 0 1 (by decide) _ _
    (fun r => HolzerUniformAccepts M (paddedWord r)) ?_ ?_ _
  · exact decide_eq_true_iff
  · exact twoHeadPaddedMain_accepts hb M

/-- An arbitrary unary nondeterministic `k`-head language has a
two-head padding as soon as the padding exponent `b` exceeds `k`. -/
theorem monien_pad_two {k b : ℕ} {L : Set (List (Fin 1))} (hb : k < b)
    (hL : L ∈ HolzerUniformClass (Fin 1) k false false) :
    holzerUnaryPad b L ∈ HolzerUniformClass (Fin 1) 2 false false := by
  obtain ⟨_, _, _, q, M, _, _, hM⟩ := hL
  have hP := unary_nfa_class_of_headProg (by decide : 0 < 2) (twoHeadPaddedProgram hb M)
  suffices hl : {w : List (Fin 1) | ∃ v, HeadExec (unaryToBool w) (twoHeadPaddedProgram hb M)
      (headOrigin 2 (unaryToBool w).length) true v} = holzerUnaryPad b L by
    simpa only [hl] using hP
  ext w
  change (∃ v, HeadExec (unaryToBool w) (twoHeadPaddedProgram hb M)
    (headOrigin 2 (unaryToBool w).length) true v) ↔ w ∈ holzerUnaryPad b L
  rw [twoHeadPaddedProgram_accepts]
  change (∃ r, (unaryToBool w).length = 2 ^ (b * r) ∧
    paddedWord r ∈ HolzerUniformLanguage M) ↔ w ∈ holzerUnaryPad b L
  rw [hM, unaryToBool_length]
  constructor
  · rintro ⟨r, hr, hmem⟩
    exact (unaryPad_word_iff L (Nat.zero_lt_of_lt hb) r w hr).mpr hmem
  · rintro ⟨r, hr, hw⟩
    exact ⟨r, by rw [hw, List.length_replicate], hr⟩

/-- The three-head supplier of Monien's padding lemma for languages
in the union of the unary nondeterministic head classes. -/
theorem monien_pad_three {L : Set (List (Fin 1))}
    (hL : ∃ k, L ∈ HolzerUniformClass (Fin 1) k false false) (b₀ : ℕ) :
    ∃ b, b₀ ≤ b ∧ holzerUnaryPad b L ∈ HolzerUniformClass (Fin 1) 3 false false := by
  obtain ⟨k, hL⟩ := hL
  let b := max b₀ (k + 1)
  exact ⟨b, le_max_left _ _, holzerUniform_twoWay_mono false (by decide : 2 ≤ 3)
    (monien_pad_two ((Nat.lt_succ_self k).trans_le (le_max_right _ _)) hL)⟩


end

end Agafonov.Closing.Holzer2
