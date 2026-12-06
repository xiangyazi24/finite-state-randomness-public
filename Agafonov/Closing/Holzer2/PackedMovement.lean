module
public import Agafonov.Closing.Holzer2.PackedBits
@[expose] public section

/-!
# Marker crossings with interleaved high coordinates

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 4.
At a crossing the affected low head serves as scratch. Its final
position is fixed by the direction of the carry or borrow.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

/-- Read the stop bit shared by all scans (Monien, Lemma 4). -/
def packedStop {b : ℕ} (marker : Fin b) (d : Fin (2 ^ b)) : Bool :=
  decide ((groupBit d marker).val = 1)

def crossingReset {K : ℕ} (up : Bool) (s : Fin K) : HeadProg K Unit :=
  if up then incN s 2 else headSeq (lengthH s) (mvH s .left)

private theorem ct_crossingReset {K : ℕ} {w : List Bool}
    (up : Bool) (s : Fin K) (c : Fin K → ℕ) (hs : c s = 0) (hN : 0 < w.length) :
    CTr w (crossingReset up s) c
      (fun _ z => z s = (if up then 2 else w.length - 1) ∧
        ∀ i, i ≠ s → z i = c i) := by
  cases up
  · unfold crossingReset
    simp only [Bool.false_eq_true, ite_false]
    refine ct_seq (ct_lengthH s c) ?_
    intro v _ ⟨hv, hvf⟩
    refine ct_weaken (ct_dec' s v (by omega)) ?_
    intro _ z ⟨hz, hzf⟩
    exact ⟨by omega, fun i hi => (hzf i hi).trans (hvf i hi)⟩
  · refine ct_weaken (ct_incN s 2 c (by omega)) ?_
    intro _ z ⟨hz, hf⟩
    refine ⟨?_, hf⟩
    change z s = 2
    omega

def packedCrossing {K b : ℕ} (up : Bool) (marker i : Fin b)
    (u s : Fin K) : HeadProg K (Bool × Bool) :=
  headSeq (clrH s) (headBind
    (scanPackedGroups (by positivity : 0 < 2 ^ b) u s (packedStop marker)
      (rippleGroup up i) rippleStart) fun flags =>
    headSeq (crossingReset up s) (.ret (flags.zero, flags.full)))

private theorem ct_packedCrossing {K b : ℕ} {w : List Bool}
    (up : Bool) (marker i : Fin b) (u s : Fin K) (hus : u ≠ s)
    {ds : List (Fin (2 ^ b))} (hmark : GroupTerminated (packedStop marker) ds)
    (hN : w.length = (2 ^ b) ^ ds.length) (c : Fin K → ℕ) (hu : c u = packedGroups ds) :
    let result := scanGroups (rippleGroup up i) rippleStart ds
    CTr w (packedCrossing up marker i u s) c
      (fun flags z => flags = (result.2.zero, result.2.full) ∧
        z u = packedGroups result.1 ∧
        z s = (if up then 2 else w.length - 1) ∧
        ∀ a, a ≠ u → a ≠ s → z a = c a) := by
  have hpos : 0 < w.length := by rw [hN]; positivity
  unfold packedCrossing
  refine ct_seq (ct_clr s c) ?_
  intro v _ ⟨hvs, hvf⟩
  have hvu : v u = packedGroups (ds ++ []) := by simp [hvf u hus, hu]
  refine ct_bind
    (ct_scanPackedGroups (by positivity) u s hus (packedStop marker)
      (rippleGroup up i) hmark [] (by simpa using hN) rippleStart v hvu hvs) ?_
  intro flags z _ ⟨hf, hzu, hzs, hzf⟩
  refine ct_seq (ct_crossingReset up s z hzs hpos) ?_
  intro y _ ⟨hys, hyf⟩
  refine ct_ret ⟨by rw [hf], ?_, hys, ?_⟩
  · simpa only [List.nil_append, hyf u hus] using hzu
  · intro a hau has
    rw [hyf a has, hzf a hau has, hvf a has]

/-- Positions related to a virtual coordinate across one move
(Monien, Lemma 4). -/
def PackedMovePost {K b : ℕ} (w : List Bool) (marker i : Fin b) (u s : Fin K)
    (ds : List (Fin (2 ^ b))) (dest : ℕ) (c : Fin K → ℕ)
    (flags : Bool × Bool) (z : Fin K → ℕ) : Prop :=
  ∃ es : List (Fin (2 ^ b)), es.length = ds.length ∧
    GroupTerminated (packedStop marker) es ∧ z u = packedGroups es ∧
    (∀ j, j ≠ i → groupTrack j es = groupTrack j ds) ∧
    z s + groupTrack i es * w.length = dest ∧
    (flags.1 = true ↔ groupTrack i es = 0) ∧
    (flags.2 = true ↔ groupTrack i es + 1 = 2 ^ ds.length) ∧
    ∀ a, a ≠ u → a ≠ s → z a = c a

/-- One virtual move with a packed high digit (Monien, Lemma 4). -/
def packedMove {K b : ℕ} (up : Bool) (marker i : Fin b) (u s : Fin K)
    (flags : Bool × Bool) : HeadProg K (Bool × Bool) :=
  headBind (.read s) fun a =>
    if a = (if up then .rightEnd else .leftEnd) then packedCrossing up marker i u s
    else headSeq (mvH s (if up then .right else .left)) (.ret flags)

private theorem crossing_result {K b : ℕ} {w : List Bool}
    (up : Bool) (marker i : Fin b) (hmi : marker ≠ i) (u s : Fin K) (hus : u ≠ s)
    {ds : List (Fin (2 ^ b))} (hmark : GroupTerminated (packedStop marker) ds)
    (hN : w.length = (2 ^ b) ^ ds.length) (c : Fin K → ℕ) (hu : c u = packedGroups ds)
    (dest : ℕ) (hdest : dest ≤ 2 ^ ds.length * w.length + 1)
    (hs : c s = (if up then w.length + 1 else 0))
    (hm : if up then dest = c s + groupTrack i ds * w.length + 1
      else dest + 1 = c s + groupTrack i ds * w.length) :
    CTr w (packedCrossing up marker i u s) c (PackedMovePost w marker i u s ds dest c) := by
  let result := scanGroups (rippleGroup up i) rippleStart ds
  have hl : result.1.length = ds.length := scanGroups_length _ _ _
  have hh (z : Fin K → ℕ) (hz : z s = (if up then 2 else w.length - 1)) :
      z s + groupTrack i result.1 * w.length = dest := by
    have hn : 0 < w.length := by rw [hN]; positivity
    cases up
    · simp only [Bool.false_eq_true, ite_false] at hz hs hm
      have hi : 0 < groupTrack i ds := by
        by_contra h
        rw [show groupTrack i ds = 0 by omega, Nat.zero_mul, hs, Nat.zero_add] at hm
        omega
      have hr : groupTrack i result.1 + 1 = groupTrack i ds :=
        rippleTrack_decrement i ds hi
      have he := congrArg (fun d : ℕ => d * w.length) hr
      simp only [Nat.add_mul, Nat.one_mul] at he
      omega
    · simp only [ite_true] at hz hs hm
      have hi : groupTrack i ds + 1 < 2 ^ ds.length := by
        by_contra h
        have hk : 2 ^ ds.length ≤ groupTrack i ds + 1 := by omega
        have he := Nat.mul_le_mul_right w.length hk
        simp only [Nat.add_mul, Nat.one_mul] at he
        omega
      have hr : groupTrack i result.1 = groupTrack i ds + 1 :=
        rippleTrack_increment i ds hi
      rw [hr, Nat.add_mul, Nat.one_mul]
      omega
  refine ct_weaken (ct_packedCrossing up marker i u s hus hmark hN c hu) ?_
  intro flags z ⟨hf, hzu, hzs, hzf⟩
  refine ⟨result.1, hl, rippleGroup_terminated up i marker hmi rippleStart hmark,
    hzu, fun j hj => rippleTrack_other up i j hj rippleStart ds, hh z hzs, ?_, ?_, hzf⟩
  · rw [hf]
    have he := rippleTrack_zero up i rippleStart ds
    change result.2.zero = (true && decide (groupTrack i result.1 = 0)) at he
    change result.2.zero = true ↔ groupTrack i result.1 = 0
    rw [he, Bool.true_and, decide_eq_true_iff]
  · rw [hf]
    have he := rippleTrack_full up i rippleStart ds
    change result.2.full = (true && decide (groupTrack i result.1 + 1 = 2 ^ ds.length)) at he
    change result.2.full = true ↔ groupTrack i result.1 + 1 = 2 ^ ds.length
    rw [he, Bool.true_and, decide_eq_true_iff]

/-- Physical movement implements the requested legal virtual motion
and restores the digit invariants (Monien, Lemma 4). -/
theorem ct_packedMove {K b : ℕ} {w : List Bool}
    (up : Bool) (marker i : Fin b) (hmi : marker ≠ i) (u s : Fin K) (hus : u ≠ s)
    {ds : List (Fin (2 ^ b))} (hmark : GroupTerminated (packedStop marker) ds)
    (hN : w.length = (2 ^ b) ^ ds.length) (c : Fin K → ℕ) (hu : c u = packedGroups ds)
    (flags : Bool × Bool)
    (hz : flags.1 = true ↔ groupTrack i ds = 0)
    (hf : flags.2 = true ↔ groupTrack i ds + 1 = 2 ^ ds.length)
    (dest : ℕ) (hdest : dest ≤ 2 ^ ds.length * w.length + 1)
    (hm : if up then dest = c s + groupTrack i ds * w.length + 1
      else dest + 1 = c s + groupTrack i ds * w.length) :
    CTr w (packedMove up marker i u s flags) c (PackedMovePost w marker i u s ds dest c) := by
  unfold packedMove
  refine ct_bind (ct_read s c) ?_
  intro a v hb ⟨rfl, hleft, hright⟩
  by_cases he : a = (if up then .rightEnd else .leftEnd)
  · rw [ite_eq_left he]
    refine crossing_result up marker i hmi u s hus hmark hN v hu dest hdest ?_ hm
    cases up
    · exact hleft.mp he
    · exact hright.mp he
  · rw [ite_eq_right he]
    cases up
    · have hc : 1 ≤ v s := by
        by_contra h
        exact he (hleft.mpr (by omega))
      refine ct_seq (ct_dec' s v hc) ?_
      intro y _ ⟨hy, hyf⟩
      refine ct_ret ⟨ds, rfl, hmark, (hyf u hus).trans hu, fun _ _ => rfl, ?_, hz, hf,
        fun j _ hj => hyf j hj⟩
      simp only [Bool.false_eq_true, ite_false] at hm
      omega
    · have hc : v s < w.length + 1 := by
        by_contra h
        exact he (hright.mpr (by have := hb s; omega))
      refine ct_seq (ct_inc' s v hc) ?_
      intro y _ ⟨hy, hyf⟩
      refine ct_ret ⟨ds, rfl, hmark, (hyf u hus).trans hu, fun _ _ => rfl, ?_, hz, hf,
        fun j _ hj => hyf j hj⟩
      simp only [ite_true] at hm
      omega


end Agafonov.Closing.Holzer2
