module
public import Agafonov.Closing.Holzer.PaddedPositions
public import Agafonov.Closing.Holzer2.PackedMovement
public import Agafonov.Closing.Holzer2.HeadTuple
public import Agafonov.Closing.Holzer2.UnarySimulation
@[expose] public section

/-!
# Simulation using interleaved high coordinates

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 4.
The original heads store low coordinates, and one extra head encodes all
high bits. Finite control stores the flags for virtual endmarkers.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Closing.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

local instance packedSimulationSymbolFintype : Fintype (HolzerTapeSym (Fin 1)) :=
  holzerPackTapeFintype (Fin 1)

/-- Index of the track of a simulated head (Monien, Lemma 4). -/
def packedTrack {j b : ℕ} (hb : j < b) (i : Fin j) : Fin b :=
  ⟨i.val, i.isLt.trans hb⟩

/-- The last track supplies the stop bit (Monien, Lemma 4). -/
def packedMarker {j b : ℕ} (hb : j < b) : Fin b :=
  ⟨b - 1, by omega⟩

/-- The stop track is disjoint from every simulated head (Monien, Lemma 4). -/
theorem packedMarker_ne {j b : ℕ} (hb : j < b) (i : Fin j) :
    packedMarker hb ≠ packedTrack hb i := by
  intro h
  have hv := congrArg Fin.val h
  change b - 1 = i.val at hv
  have := i.isLt
  omega

/-- A physical low head is distinct from the packed head (Monien, Lemma 4). -/
theorem low_ne_packed {j : ℕ} (i : Fin j) : i.castSucc ≠ Fin.last j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = j at hv
  exact (Nat.ne_of_lt i.isLt) hv

/-- The two marker flags of every simulated head (Monien, Lemma 4). -/
abbrev PackedFlags (j : ℕ) := Fin j → Bool × Bool

/-- A tuple of low positions and the packed head represents the
complete virtual position tuple (Monien, Lemma 4). -/
def PackedCoordinates {j b : ℕ} (hb : j < b) (r N : ℕ)
    (p : Fin j → ℕ) (f : PackedFlags j) (c : Fin (j + 1) → ℕ) : Prop :=
  ∃ ds : List (Fin (2 ^ b)), ds.length = r ∧
    GroupTerminated (packedStop (packedMarker hb)) ds ∧
    c (Fin.last j) = packedGroups ds ∧
    ∀ i, let high := groupTrack (packedTrack hb i) ds
      p i = c i.castSucc + high * N ∧
      ((f i).1 = true ↔ high = 0) ∧ ((f i).2 = true ↔ high + 1 = 2 ^ r)

def packedDir {j b : ℕ} (hb : j < b) (dir : HolzerDir) (i : Fin j)
    (f : PackedFlags j) : HeadProg (j + 1) (PackedFlags j) :=
  match dir with
  | .stay => .ret f
  | .left => headBind (packedMove false (packedMarker hb) (packedTrack hb i)
      (Fin.last j) i.castSucc (f i)) fun bits => .ret (Function.update f i bits)
  | .right => headBind (packedMove true (packedMarker hb) (packedTrack hb i)
      (Fin.last j) i.castSucc (f i)) fun bits => .ret (Function.update f i bits)

private theorem packedCoordinates_after {j b : ℕ} (hb : j < b) {w : List Bool}
    {r dest : ℕ} {p : Fin j → ℕ} {f : PackedFlags j} {c z : Fin (j + 1) → ℕ}
    (i : Fin j) {bits : Bool × Bool} {ds : List (Fin (2 ^ b))}
    (hr : ds.length = r)
    (hpos : ∀ a, let high := groupTrack (packedTrack hb a) ds
      p a = c a.castSucc + high * w.length ∧
      ((f a).1 = true ↔ high = 0) ∧ ((f a).2 = true ↔ high + 1 = 2 ^ r))
    (h : PackedMovePost w (packedMarker hb) (packedTrack hb i) (Fin.last j) i.castSucc ds
      dest c bits z) :
    PackedCoordinates hb r w.length (Function.update p i dest) (Function.update f i bits) z := by
  obtain ⟨es, hlen, hmark, hpacked, hhigh, heq, hzero, hfull, hframe⟩ := h
  refine ⟨es, hlen.trans hr, hmark, hpacked, ?_⟩
  intro a
  by_cases hai : a = i
  · subst a
    simp only [Function.update_self]
    rw [hr] at hfull
    exact ⟨heq.symm, hzero, hfull⟩
  · have htrack : packedTrack hb a ≠ packedTrack hb i := by
      intro h'
      have he : a.val = i.val := congrArg (fun v : Fin b => v.val) h'
      exact hai (Fin.ext he)
    have hlow : a.castSucc ≠ i.castSucc := by
      intro h'
      have he : a.val = i.val := congrArg (fun v : Fin (j + 1) => v.val) h'
      exact hai (Fin.ext he)
    simp only [Function.update_of_ne hai, hhigh _ htrack, hframe _ (low_ne_packed a) hlow]
    exact hpos a

private theorem ct_packedDir {j b : ℕ} (hb : j < b) {w : List Bool}
    {r : ℕ} (hN : w.length = (2 ^ b) ^ r)
    (dir : HolzerDir) (i : Fin j) (f : PackedFlags j) (c : Fin (j + 1) → ℕ)
    {p : Fin j → ℕ} (hp : PackedCoordinates hb r w.length p f c)
    (dest : ℕ) (hdest : dest ≤ 2 ^ r * w.length + 1)
    (hmove : (dest : ℤ) = (p i : ℤ) + HolzerOffset dir) :
    CTr w (packedDir hb dir i f) c
      (PackedCoordinates hb r w.length (Function.update p i dest)) := by
  obtain ⟨ds, hr, hmark, hpacked, hpos⟩ := hp
  have hN' : w.length = (2 ^ b) ^ ds.length := by rwa [hr]
  have hdest' : dest ≤ 2 ^ ds.length * w.length + 1 := by rwa [hr]
  have hflag := (hpos i).2.2
  rw [← hr] at hflag
  have hgeom := (hpos i).1
  cases dir with
  | stay =>
    simp only [HolzerOffset] at hmove
    have he : dest = p i := by omega
    rw [he, Function.update_eq_self]
    exact ct_ret ⟨ds, hr, hmark, hpacked, hpos⟩
  | left =>
    have he : dest + 1 = c i.castSucc + groupTrack (packedTrack hb i) ds * w.length := by
      simp only [HolzerOffset] at hmove
      omega
    refine ct_bind (ct_packedMove false (packedMarker hb) (packedTrack hb i) (packedMarker_ne hb i)
      (Fin.last j) i.castSucc (low_ne_packed i).symm hmark hN' c hpacked
      (f i) (hpos i).2.1 hflag dest hdest' he) ?_
    intro bits z _ hz
    exact ct_ret (packedCoordinates_after hb i hr hpos hz)
  | right =>
    have he : dest = c i.castSucc + groupTrack (packedTrack hb i) ds * w.length + 1 := by
      simp only [HolzerOffset] at hmove
      omega
    refine ct_bind (ct_packedMove true (packedMarker hb) (packedTrack hb i) (packedMarker_ne hb i)
      (Fin.last j) i.castSucc (low_ne_packed i).symm hmark hN' c hpacked
      (f i) (hpos i).2.1 hflag dest hdest' he) ?_
    intro bits z _ hz
    exact ct_ret (packedCoordinates_after hb i hr hpos hz)

def packedObserveOne {j : ℕ} (f : PackedFlags j) (i : Fin j) :
    HeadProg (j + 1) (HolzerTapeSym (Fin 1)) :=
  headBind (.read i.castSucc) fun a =>
    .ret (if a = .leftEnd ∧ (f i).1 = true then .left
      else if a = .rightEnd ∧ (f i).2 = true then .right else .letter 0)

private theorem ct_packedObserveOne {j b : ℕ} (hb : j < b)
    {w : List Bool} {x : List (Fin 1)} {r q : ℕ}
    (hN : 0 < w.length) (hx : x.length = 2 ^ r * w.length)
    (p : HolzerConfig j q x.length) (f : PackedFlags j) (c : Fin (j + 1) → ℕ)
    (hc : ∀ i, c i ≤ w.length + 1) (hp : PackedCoordinates hb r w.length (HolzerPositions p) f c)
    (i : Fin j) :
    CTr w (packedObserveOne f i) c (fun a v => a = HolzerObserve x p i ∧ v = c) := by
  obtain ⟨ds, hr, _, _, hp⟩ := hp
  let hi := groupTrack (packedTrack hb i) ds
  have hib : hi < 2 ^ r := by
    rw [← hr]
    exact groupTrack_lt _ _
  let u : PaddedPosition w.length (2 ^ r) :=
    ⟨⟨c i.castSucc, by have := hc i.castSucc; omega⟩, ⟨hi, hib⟩⟩
  have hvirt : u.virtual = (p.pos i).val := (hp i).1.symm
  refine ct_bind (ct_read i.castSucc c) ?_
  intro a v _ ⟨hv, hleft, hright⟩
  subst v
  have hl : a = .leftEnd ∧ (f i).1 = true ↔ (p.pos i).val = 0 := by
    rw [← hvirt, virtual_left hN, hleft, (hp i).2.1]
  have ho : a = .rightEnd ∧ (f i).2 = true ↔ (p.pos i).val = x.length + 1 := by
    rw [← hvirt, hx, virtual_right hN, hright, (hp i).2.2]
  refine ct_ret ⟨?_, rfl⟩
  unfold HolzerObserve HolzerRead
  by_cases h0 : (p.pos i).val = 0
  · simp [h0, hl]
  · by_cases h1 : (p.pos i).val = x.length + 1
    · simp [h1, hl, ho]
    · simp only [hl, ho, h0, h1, ite_false]
      congr 1
      exact Subsingleton.elim _ _

/-- Representation of a virtual unary configuration (Monien, Lemma 4). -/
def PackedConfiguration {j q b : ℕ} (hb : j < b) (r : ℕ)
    (x : List (Fin 1)) (w : List Bool) (p : HolzerConfig j q x.length)
    (f : Fin q × PackedFlags j) (c : HeadPos (j + 1) w.length) : Prop :=
  f.1 = p.state ∧ PackedCoordinates hb r w.length (HolzerPositions p) f.2 (cvOf c)

/-- Read all virtual positions before any original action is chosen
(Monien, Lemma 4). -/
def packedObserve {j q : ℕ} (f : Fin q × PackedFlags j) :
    HeadProg (j + 1) (HolzerView (Fin 1) j) :=
  headReadTuple (packedObserveOne f.2)

/-- Perform one already selected action, visiting its coordinates
in order (Monien, Lemma 4). -/
def packedAction {j q b : ℕ} (hb : j < b) (f : Fin q × PackedFlags j)
    (a : HolzerAction j q) : HeadProg (j + 1) (Fin q × PackedFlags j) :=
  headBind (headTupleSeq (fun i => packedDir hb (a.2 i) i) f.2) fun flags =>
    .ret (a.1, flags)

private def hybridPositions {j q l : ℕ} (p p' : HolzerConfig j q l) (m : ℕ) : Fin j → ℕ :=
  fun i => if i.val < m then (p'.pos i).val else (p.pos i).val

private theorem hybridPositions_update {j q l : ℕ} (p p' : HolzerConfig j q l) (i : Fin j) :
    Function.update (hybridPositions p p' i.val) i (p'.pos i).val =
      hybridPositions p p' (i.val + 1) := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [hybridPositions]
  · have hv : a.val ≠ i.val := fun h => ha (Fin.ext h)
    have hal : a.val < i.val + 1 ↔ a.val < i.val := by omega
    simp [Function.update_of_ne ha, hybridPositions, hal]

/-- The packed observation and movement macros realize one exact
nondeterministic source round (Monien, Lemma 4). -/
theorem packedSimulationMacros {j q b r : ℕ} (hb : j < b)
    (M : HolzerMachine (Fin 1) j q) (x : List (Fin 1)) (w : List Bool)
    (hN : w.length = (2 ^ b) ^ r) (hx : x.length = 2 ^ r * w.length) :
    UnarySimulationMacros M x w Prod.fst packedObserve (packedAction hb)
      (PackedConfiguration hb r x w) := by
  have hn : 0 < w.length := by rw [hN]; positivity
  constructor
  · intro p f c h
    exact h.1
  · intro p f c h
    apply headReadTuple_returns _ (HolzerObserve x p) (PackedConfiguration hb r x w p f) ?_ c h
    intro i v hv
    refine transfer_returns_weaken
      (ct_packedObserveOne hb hn hx p f.2 (cvOf v) (cvOf_le v) hv.2 i v rfl) ?_
    intro a z hz
    exact ⟨hz.1, hv.1, hz.2.symm ▸ hv.2⟩
  · intro p f c a p' hp ha
    let I (m : ℕ) := PackedCoordinates hb r w.length (hybridPositions p p' m)
    have hzero : hybridPositions p p' 0 = HolzerPositions p := by
      funext i
      change (if i.val < 0 then (p'.pos i).val else (p.pos i).val) = (p.pos i).val
      rw [ite_eq_right (Nat.not_lt_zero _)]
    have hinit : I 0 f.2 (cvOf c) := by
      change PackedCoordinates hb r w.length (hybridPositions p p' 0) f.2 (cvOf c)
      rw [hzero]
      exact hp.2
    have hre : CTr w (headTupleSeq (fun i => packedDir hb (a.2 i) i) f.2) (cvOf c) (I j) := by
      refine ct_headTupleSeq _ I ?_ _ _ hinit
      intro i flags pos _ hi
      have hdest : (p'.pos i).val ≤ 2 ^ r * w.length + 1 := by
        rw [← hx]
        have := (p'.pos i).isLt
        omega
      have hmove : ((p'.pos i).val : ℤ) =
          ((hybridPositions p p' i.val i : ℕ) : ℤ) + HolzerOffset (a.2 i) := by
        simpa [hybridPositions] using ha.2.2 i
      have hdir := ct_packedDir hb hN (a.2 i) i flags pos hi _ hdest hmove
      rwa [hybridPositions_update] at hdir
    have hlast : hybridPositions p p' j = HolzerPositions p' := by
      funext i
      simp [hybridPositions, HolzerPositions, i.isLt]
    have hrun : CTr w (packedAction hb f a) (cvOf c)
        (fun t z => t.1 = p'.state ∧ PackedCoordinates hb r w.length (HolzerPositions p') t.2 z) := by
      unfold packedAction
      refine ct_bind hre ?_
      intro flags z _ hz
      refine ct_ret ⟨ha.2.1.symm, ?_⟩
      rwa [← hlast]
    exact hrun c rfl


end

end Agafonov.Closing.Holzer2
