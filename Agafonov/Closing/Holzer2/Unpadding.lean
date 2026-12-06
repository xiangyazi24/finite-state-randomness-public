module
public import Agafonov.Closing.Holzer2.HeadTuple
public import Agafonov.Closing.Holzer2.PaddingPower
public import Agafonov.Closing.Holzer2.UnarySimulation
public import Agafonov.Closing.Holzer2.UnpaddedDigits
public import Agafonov.Holzer.NondeterministicHierarchy
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-!
# Exact-head unpadding of unary automata

Monien (1980), Lemma 3. Each virtual head occupies one disjoint
block of physical radix digits. An interior position stores its index
from the first letter. The left marker uses maximal digits and the
right marker uses zero digits. A move across or adjacent to a marker
is then one ordinary carry or borrow.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

abbrev UnpaddingMark := HolzerTapeSym (Fin 1)

local instance unpaddingSymbolFintype : Fintype UnpaddingMark := holzerPackTapeFintype (Fin 1)

private def unpaddingReg {k : ℕ} (d : ℕ) (i : Fin k) : HeadReg (d * k) d where
  toFun j := finProdFinEquiv (j, i)
  inj' := by
    intro _ _ h
    exact congrArg Prod.fst (finProdFinEquiv.injective h)

private theorem unpaddingReg_apart {d k : ℕ} {i j : Fin k} (h : i ≠ j) (a b : Fin d) :
    unpaddingReg d i a ≠ unpaddingReg d j b := by
  intro he
  apply h
  exact congrArg Prod.snd (finProdFinEquiv.injective he)

private def unpaddingCoord (U : ℕ) (mark : UnpaddingMark) (p x : ℕ) : Prop :=
  match mark with
  | .left => p = 0 ∧ x + 1 = U
  | .letter _ => p = x + 1
  | .right => p = U + 1 ∧ x = 0

private def unpaddingCoordRep {K d n : ℕ} (hn : 0 < n) (D : HeadReg K d)
    (mark : UnpaddingMark) (p : ℕ) (c : Fin K → ℕ) : Prop :=
  UnpaddedBound n D c ∧ unpaddingCoord (n ^ d) mark p (unpaddedValue n hn D c)

private theorem unpaddingCoordRep_congr {K d n : ℕ} (hn : 0 < n) (D : HeadReg K d)
    (mark : UnpaddingMark) (p : ℕ) {c q : Fin K → ℕ} (he : ∀ i, q (D i) = c (D i)) :
    unpaddingCoordRep hn D mark p q ↔ unpaddingCoordRep hn D mark p c := by
  have hvalue : unpaddedValue n hn D q = unpaddedValue n hn D c := by
    change headRadixValue n (fun j => ⟨q (D j) % n, Nat.mod_lt _ hn⟩) =
      headRadixValue n (fun j => ⟨c (D j) % n, Nat.mod_lt _ hn⟩)
    apply congrArg (headRadixValue n (d := d))
    funext i
    apply Fin.ext
    change q (D i) % n = c (D i) % n
    rw [he i]
  have hbound : UnpaddedBound n D q ↔ UnpaddedBound n D c := by
    constructor <;> intro h j
    · rw [← he j]
      exact h j
    · rw [he j]
      exact h j
  change (UnpaddedBound n D q ∧ unpaddingCoord (n ^ d) mark p (unpaddedValue n hn D q)) ↔
    UnpaddedBound n D c ∧ unpaddingCoord (n ^ d) mark p (unpaddedValue n hn D c)
  rw [hbound, hvalue]

private theorem unpaddingCoord_read {x : List (Fin 1)} {p : Fin (x.length + 2)}
    {m : UnpaddingMark} {v : ℕ} (hv : v < x.length)
    (h : unpaddingCoord x.length m p.val v) : m = HolzerRead x p := by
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

private def unpaddingRightMark (m : UnpaddingMark) (f : Bool) : UnpaddingMark :=
  if m = .left then .letter 0 else if f then .right else .letter 0

private def unpaddingLeftMark (m : UnpaddingMark) (f : Bool) : UnpaddingMark :=
  if m = .right then .letter 0 else if f then .left else .letter 0

private theorem unpaddingCoord_right {U p p' x y : ℕ} {m : UnpaddingMark} {f : Bool}
    (h : unpaddingCoord U m p x) (hx : x < U) (hf : f = decide (x + 1 = U))
    (hy : y = (x + 1) % U) (hp : p' = p + 1) (hm : m ≠ .right) :
    unpaddingCoord U (unpaddingRightMark m f) p' y := by
  have hflag : f = true ↔ x + 1 = U := by rw [hf, decide_eq_true_iff]
  cases m with
  | right => exact (hm rfl).elim
  | left =>
    obtain ⟨hp0, hu⟩ := h
    rw [unpaddingRightMark, ite_eq_left rfl]
    rw [hu, Nat.mod_self] at hy
    change p' = y + 1
    omega
  | letter a =>
    have ha : HolzerTapeSym.letter a ≠ .left := by
      intro he
      cases he
    rw [unpaddingRightMark, ite_eq_right ha]
    have hpos : p = x + 1 := h
    by_cases hwrap : f = true
    · rw [ite_eq_left hwrap]
      have hu := hflag.mp hwrap
      rw [hu, Nat.mod_self] at hy
      exact ⟨by omega, hy⟩
    · rw [ite_eq_right hwrap]
      have hne : x + 1 ≠ U := fun he => hwrap (hflag.mpr he)
      have hlt : x + 1 < U := by omega
      rw [Nat.mod_eq_of_lt hlt] at hy
      change p' = y + 1
      omega

private theorem unpaddingCoord_left {U p p' x y : ℕ} {m : UnpaddingMark} {f : Bool}
    (h : unpaddingCoord U m p x) (hx : x < U) (hf : f = decide (x = 0))
    (hy : y = (x + (U - 1)) % U) (hp : p' + 1 = p) (hm : m ≠ .left) :
    unpaddingCoord U (unpaddingLeftMark m f) p' y := by
  have hflag : f = true ↔ x = 0 := by rw [hf, decide_eq_true_iff]
  have hmax : U - 1 < U := by omega
  cases m with
  | left => exact (hm rfl).elim
  | right =>
    obtain ⟨hpU, hzero⟩ := h
    rw [unpaddingLeftMark, ite_eq_left rfl]
    rw [hzero, Nat.zero_add, Nat.mod_eq_of_lt hmax] at hy
    change p' = y + 1
    omega
  | letter a =>
    have ha : HolzerTapeSym.letter a ≠ .right := by
      intro he
      cases he
    rw [unpaddingLeftMark, ite_eq_right ha]
    have hpos : p = x + 1 := h
    by_cases hwrap : f = true
    · rw [ite_eq_left hwrap]
      have hzero := hflag.mp hwrap
      rw [hzero, Nat.zero_add, Nat.mod_eq_of_lt hmax] at hy
      exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hwrap]
      have hne : x ≠ 0 := fun he => hwrap (hflag.mpr he)
      rw [show x + (U - 1) = (x - 1) + U by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show x - 1 < U by omega)] at hy
      change p' = y + 1
      omega

private def unpaddingMoveCoord {K d : ℕ} (D : HeadReg K d) (m : UnpaddingMark) :
    HolzerDir → HeadProg K UnpaddingMark
  | .stay => .ret m
  | .right => headBind (unpaddedCarry true d D) fun f => .ret (unpaddingRightMark m f)
  | .left => headBind (unpaddedCarry false d D) fun f => .ret (unpaddingLeftMark m f)

private theorem ct_unpaddingMoveCoord {K d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (D : HeadReg K d) (m : UnpaddingMark) (dir : HolzerDir) (p p' : ℕ) (c : Fin K → ℕ)
    (hc : unpaddingCoordRep hn D m p c)
    (hmove : (p' : ℤ) = (p : ℤ) + HolzerOffset dir)
    (hl : m = .left → dir ≠ .left) (hr : m = .right → dir ≠ .right) :
    CTr w (unpaddingMoveCoord D m dir) c
      (fun m' q => unpaddingCoordRep hn D m' p' q ∧ UnpaddedFrame D c q) := by
  cases dir with
  | stay =>
    simp only [HolzerOffset, add_zero] at hmove
    have hp : p' = p := by omega
    subst p'
    exact ct_ret ⟨hc, fun _ _ => rfl⟩
  | right =>
    have hp : p' = p + 1 := by
      simp only [HolzerOffset] at hmove
      omega
    refine ct_bind (ct_unpaddedInc hn D c hc.1) ?_
    rintro f q _ ⟨hq, hframe, hf, hy⟩
    exact ct_ret ⟨⟨hq, unpaddingCoord_right hc.2 (unpaddedValue_bound hn D c) hf hy hp
      (fun hm => hr hm rfl)⟩, hframe⟩
  | left =>
    have hp : p' + 1 = p := by
      simp only [HolzerOffset] at hmove
      omega
    refine ct_bind (ct_unpaddedDec hn D c hc.1) ?_
    rintro f q _ ⟨hq, hframe, hf, hy⟩
    exact ct_ret ⟨⟨hq, unpaddingCoord_left hc.2 (unpaddedValue_bound hn D c) hf hy hp
      (fun hm => hl hm rfl)⟩, hframe⟩

private abbrev UnpaddingState (k q : ℕ) := Fin q × HolzerView (Fin 1) k

private def unpaddingWord (d : ℕ) (w : List Bool) : List (Fin 1) :=
  List.replicate (w.length ^ d) 0

@[simp] private theorem unpaddingWord_length (d : ℕ) (w : List Bool) :
    (unpaddingWord d w).length = w.length ^ d := List.length_replicate

private def unpaddingRep {k q : ℕ} (d : ℕ) {w : List Bool} (hn : 0 < w.length)
    (c : HolzerConfig k q (unpaddingWord d w).length) (s : UnpaddingState k q)
    (u : HeadPos (d * k) w.length) : Prop :=
  s.1 = c.state ∧
    ∀ i, unpaddingCoordRep hn (unpaddingReg d i) (s.2 i) (c.pos i).val (cvOf u)

private def unpaddingMoveStep {k : ℕ} (d : ℕ) (m : Fin k → HolzerDir)
    (i : Fin k) (view : HolzerView (Fin 1) k) :
    HeadProg (d * k) (HolzerView (Fin 1) k) :=
  headBind (unpaddingMoveCoord (unpaddingReg d i) (view i) (m i)) fun mark =>
    .ret (Function.update view i mark)

private def unpaddingMove {k q : ℕ} (d : ℕ) (s : UnpaddingState k q)
    (a : HolzerAction k q) : HeadProg (d * k) (UnpaddingState k q) :=
  headBind (headTupleSeq (unpaddingMoveStep d a.2) s.2) fun view =>
    .ret (a.1, view)

private theorem unpaddingRead_mark {k : ℕ} (d : ℕ) {w : List Bool} (hn : 0 < w.length)
    (i : Fin k) (m : UnpaddingMark) (p : Fin ((unpaddingWord d w).length + 2))
    (c : Fin (d * k) → ℕ) (h : unpaddingCoordRep hn (unpaddingReg d i) m p.val c) :
    m = HolzerRead (unpaddingWord d w) p := by
  have hlen := unpaddingWord_length d w
  have hb := (unpaddedValue_bound hn (unpaddingReg d i) c).trans_eq hlen.symm
  exact unpaddingCoord_read hb (Eq.mpr (congrArg
    (fun n => unpaddingCoord n m p.val (unpaddedValue w.length hn (unpaddingReg d i) c))
    hlen) h.2)

private theorem ct_unpaddingMove {k q : ℕ} (d : ℕ) {w : List Bool} (hn : 0 < w.length)
    (M : HolzerMachine (Fin 1) k q) (s : UnpaddingState k q) (a : HolzerAction k q)
    (p p' : HolzerConfig k q (unpaddingWord d w).length) (c : Fin (d * k) → ℕ)
    (hc : ∀ i, unpaddingCoordRep hn (unpaddingReg d i) (s.2 i) (p.pos i).val c)
    (hmove : HolzerLocalStep M.instruction (unpaddingWord d w) p a p') :
    CTr w (unpaddingMove d s a) c (fun t z => t.1 = p'.state ∧
      ∀ i, unpaddingCoordRep hn (unpaddingReg d i) (t.2 i) (p'.pos i).val z) := by
  let I (stage : ℕ) (view : HolzerView (Fin 1) k) (z : Fin (d * k) → ℕ) : Prop :=
    ∀ i, unpaddingCoordRep hn (unpaddingReg d i) (view i)
      (if i.val < stage then (p'.pos i).val else (p.pos i).val) z
  have hinit : I 0 s.2 c := by
    intro i
    simpa only [Nat.not_lt_zero, ite_false] using hc i
  have hstep (i : Fin k) (view : HolzerView (Fin 1) k) (z : Fin (d * k) → ℕ)
      (hi : I i.val view z) :
      CTr w (unpaddingMoveStep d a.2 i view) z (I (i.val + 1)) := by
    have hcurrent : unpaddingCoordRep hn (unpaddingReg d i) (view i) (p.pos i).val z := by
      simpa only [lt_irrefl, ite_false] using hi i
    have hview := unpaddingRead_mark d hn i (view i) (p.pos i) z hcurrent
    have hlegal := hmove.1.2 i
    unfold unpaddingMoveStep
    refine ct_bind (ct_unpaddingMoveCoord hn (unpaddingReg d i) (view i) (a.2 i)
      (p.pos i).val (p'.pos i).val z hcurrent (hmove.2.2 i)
      (fun h => hlegal.1 (hview.symm.trans h)) (fun h => hlegal.2 (hview.symm.trans h))) ?_
    rintro mark v _ ⟨hcoord, hframe⟩
    apply ct_ret
    intro j
    by_cases he : j = i
    · subst j
      simpa only [Function.update_self, Nat.lt_succ_self, ite_true] using hcoord
    · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      have hpos :
          (if j.val < i.val + 1 then (p'.pos j).val else (p.pos j).val) =
            (if j.val < i.val then (p'.pos j).val else (p.pos j).val) := by
        by_cases h : j.val < i.val
        · simp only [ite_eq_left h, ite_eq_left (show j.val < i.val + 1 by omega)]
        · simp only [ite_eq_right h, ite_eq_right (show ¬j.val < i.val + 1 by omega)]
      rw [Function.update_of_ne he, hpos]
      apply (unpaddingCoordRep_congr hn (unpaddingReg d j) _ _ ?_).mpr (hi j)
      intro l
      apply hframe
      rintro ⟨b, hb⟩
      exact unpaddingReg_apart he l b hb.symm
  unfold unpaddingMove
  refine ct_bind (ct_headTupleSeq (unpaddingMoveStep d a.2) I
    (fun i view z _ => hstep i view z) s.2 c hinit) ?_
  intro view z _ hfinal
  refine ct_ret ⟨hmove.2.1.symm, fun i => ?_⟩
  have hi := hfinal i
  rwa [ite_eq_left i.isLt] at hi

private theorem unpaddingMacros {k q : ℕ} (d : ℕ) {w : List Bool} (hn : 0 < w.length)
    (M : HolzerMachine (Fin 1) k q) :
    UnarySimulationMacros M (unpaddingWord d w) w Prod.fst
      (fun s : UnpaddingState k q => .ret s.2) (unpaddingMove d) (unpaddingRep d hn) := by
  constructor
  · intro c s u h
    exact h.1
  · intro c s u h
    apply transfer_returns_ret
    refine ⟨funext fun i => ?_, h⟩
    exact unpaddingRead_mark d hn i (s.2 i) (c.pos i) (cvOf u) (h.2 i)
  · intro c s u a z h hmove
    exact ct_unpaddingMove d hn M s a c z (cvOf u) h.2 hmove u rfl

private def unpaddingAllHeads (K : ℕ) : HeadReg K K :=
  Function.Embedding.refl (Fin K)

private def unpaddingInit {k q : ℕ} (d : ℕ) (hheads : 2 ≤ d * k)
    (M : HolzerMachine (Fin 1) k q) : HeadProg (d * k) (Option (UnpaddingState k q)) :=
  headSeq (headClearDigits (d * k) (unpaddingAllHeads (d * k))) <|
    headBind (paddingPower 1 Nat.zero_lt_one ⟨0, by omega⟩ ⟨1, by omega⟩) fun ok =>
      .ret (if ok then some (M.start, fun _ => .letter 0) else none)

private def UnpaddingLength (w : List Bool) : Prop := ∃ r : ℕ, w.length = 2 ^ r

private theorem unpaddingInit_returns {k q : ℕ} (d : ℕ) (hheads : 2 ≤ d * k)
    (M : HolzerMachine (Fin 1) k q) (w : List Bool) :
    TransferReturns w (unpaddingInit d hheads M) (headOrigin (d * k) w.length)
      (fun o u => match o with
        | none => ¬ UnpaddingLength w
        | some s => ∃ hn : 0 < w.length, UnpaddingLength w ∧
            unpaddingRep d hn (HolzerInitial M.start) s u) := by
  unfold unpaddingInit
  refine transfer_returns_bind
    (transfer_returns_contract (headClearDigits_spec (unpaddingAllHeads (d * k))) w
      (headOrigin (d * k) w.length) trivial) ?_
  rintro _ u ⟨_, hz⟩
  have hzero := (headRegValue_zero_iff (unpaddingAllHeads (d * k)) u).mp hz
  have hu : cvOf u = fun _ => 0 := funext hzero
  let i : Fin (d * k) := ⟨0, by omega⟩
  let j : Fin (d * k) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  refine transfer_returns_bind (ct_paddingPower 1 Nat.zero_lt_one i j hij w u hu) ?_
  rintro ok v ⟨hok, hv⟩
  have he : ok = true ↔ UnpaddingLength w := by
    simpa only [UnpaddingLength, Nat.one_mul] using hok
  apply transfer_returns_ret
  cases ok with
  | false =>
    change ¬ UnpaddingLength w
    intro h
    have hf := he.mpr h
    cases hf
  | true =>
    have hvalid := he.mp rfl
    obtain ⟨r, hr⟩ := hvalid
    have hn : 0 < w.length := by
      rw [hr]
      exact Nat.two_pow_pos r
    refine ⟨hn, ⟨r, hr⟩, rfl, fun i => ?_⟩
    have hb : UnpaddedBound w.length (unpaddingReg d i) (cvOf v) := by
      intro a
      rw [hv]
      exact hn
    have hval := (unpaddedValue_zero_iff hn (unpaddingReg d i) (cvOf v) hb).mpr
      (fun a => congrFun hv (unpaddingReg d i a))
    refine ⟨hb, ?_⟩
    change 1 = unpaddedValue w.length hn (unpaddingReg d i) (cvOf v) + 1
    rw [hval]

private def unpaddingProgram {k q : ℕ} (d : ℕ) (hheads : 2 ≤ d * k)
    (M : HolzerMachine (Fin 1) k q) : HeadProg (d * k) Bool :=
  unarySimulationProgram (unpaddingInit d hheads M)
    (unarySimulationBody M Prod.fst (fun s => .ret s.2) (unpaddingMove d))

private theorem unpaddingProgram_accepts {k q : ℕ} (d : ℕ) (hheads : 2 ≤ d * k)
    (M : HolzerMachine (Fin 1) k q) (w : List Bool) :
    (∃ v, HeadExec w (unpaddingProgram d hheads M) (headOrigin (d * k) w.length) true v) ↔
      UnpaddingLength w ∧ HolzerUniformAccepts M (unpaddingWord d w) := by
  have hinit := unpaddingInit_returns d hheads M w
  constructor
  · rintro ⟨v, hv⟩
    rw [unpaddingProgram, unarySimulationProgram, headExec_bind_iff] at hv
    obtain ⟨o, u, hu, hsim⟩ := hv
    cases o with
    | none =>
      have he := (headExec_ret_iff w false true u v).mp hsim
      cases he.1
    | some s =>
      obtain ⟨hn, hvalid, hrep⟩ := hinit.2 _ _ hu
      exact ⟨hvalid, (unarySimulation_loop_accepts
        (unarySimulationBody_round (unpaddingMacros d hn M)) hrep).mp ⟨v, hsim⟩⟩
  · rintro ⟨hvalid, haccept⟩
    obtain ⟨o, u, hu⟩ := hinit.1
    cases o with
    | none => exact (hinit.2 _ _ hu hvalid).elim
    | some s =>
      obtain ⟨hn, _, hrep⟩ := hinit.2 _ _ hu
      obtain ⟨v, hv⟩ := (unarySimulation_loop_accepts
        (unarySimulationBody_round (unpaddingMacros d hn M)) hrep).mpr haccept
      exact ⟨v, HeadExec.bind hu hv⟩

private theorem unpadding_unary_word (w : List (Fin 1)) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a = 0 := Subsingleton.elim _ _
    calc
      a :: w = 0 :: List.replicate w.length 0 := congrArg₂ List.cons ha ih
      _ = List.replicate (a :: w).length 0 := rfl

/-- Monien's Lemma 3 for languages supported on unary power-of-two lengths.
Removing the exponent multiplier `d` uses exactly `d * k` heads. -/
theorem monien_unpad {L : Set (List (Fin 1))}
    (hsupport : ∀ w ∈ L, ∃ r : ℕ, w.length = 2 ^ r)
    (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hL : holzerUnaryPad d L ∈ HolzerUniformClass (Fin 1) k false false) :
    L ∈ HolzerUniformClass (Fin 1) (d * k) false false := by
  obtain ⟨_, _, _, q, M, _, _, hML⟩ := hL
  have hheads : 2 ≤ d * k := by
    have hle := Nat.le_mul_of_pos_right d (lt_of_lt_of_le (by decide : 0 < 2) hk)
    omega
  have hp := unary_nfa_class_of_headProg (show 0 < d * k by omega)
    (unpaddingProgram d hheads M)
  suffices heq : {w : List (Fin 1) | ∃ v,
      HeadExec (unaryToBool w) (unpaddingProgram d hheads M)
        (headOrigin (d * k) (unaryToBool w).length) true v} = L by
    simpa only [heq] using hp
  ext w
  change (∃ v, HeadExec (unaryToBool w) (unpaddingProgram d hheads M)
    (headOrigin (d * k) (unaryToBool w).length) true v) ↔ w ∈ L
  rw [unpaddingProgram_accepts]
  change (UnpaddingLength (unaryToBool w) ∧
    unpaddingWord d (unaryToBool w) ∈ HolzerUniformLanguage M) ↔ w ∈ L
  rw [hML]
  have hword (r : ℕ) (hr : w.length = 2 ^ r) :
      unpaddingWord d (unaryToBool w) = List.replicate (2 ^ (d * r)) 0 := by
    unfold unpaddingWord
    rw [unaryToBool_length, hr, ← pow_mul, Nat.mul_comm r d]
  constructor
  · rintro ⟨⟨r, hr⟩, hpad⟩
    have hr' : w.length = 2 ^ r := (unaryToBool_length w).symm.trans hr
    obtain ⟨s, hs, hpad⟩ := hpad
    have hpowers : (2 : ℕ) ^ (d * r) = 2 ^ (d * s) := by
      have he := congrArg List.length ((hword r hr').symm.trans hpad)
      simpa only [List.length_replicate] using he
    have hexp := Nat.pow_right_injective (show 1 < (2 : ℕ) by omega) hpowers
    have hrs : r = s := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hexp
    rw [unpadding_unary_word w, hr', hrs]
    exact hs
  · intro hw
    obtain ⟨r, hr⟩ := hsupport w hw
    refine ⟨⟨r, (unaryToBool_length w).trans hr⟩, ⟨r, ?_, hword r hr⟩⟩
    rwa [← hr, ← unpadding_unary_word w]


end

end Agafonov.Closing.Holzer2
