module
public import Agafonov.Closing.Holzer2.UnaryNfaCountedScan
public import Agafonov.Closing.Holzer2.BoundedRegisterLoop
@[expose] public section

/-!
# Inductive counting over head registers

Immerman, *Nondeterministic Space Is Closed Under Complementation*,
Theorem 1. Each layer counts the vertices certified by the preceding
layer. The final pass detects any reachable accepting vertex.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- Distinct registers for the path witness and streaming pass, in a
file that also stores input length, code, previous count, and two
registers for the target loop. -/
def unaryNfaCountRegisters : UnaryNfaScanRegisters 13 where
  path := ⟨Fin.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun i : Fin 13 => i.val) h)⟩
  marked := 7
  marked_ne i h := by
    have he : 7 = i.val := congrArg Fin.val h
    omega


private theorem countFrame_at {a b : Fin 13 → ℕ} (h : UnaryNfaScanFrame unaryNfaCountRegisters a b)
    (i : Fin 13) (hi : i ≠ 1 ∧ i ≠ 7 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6) :
    b i = a i :=
  h i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2

/-- Guards for the numerical tests with fixed input length and machine code. -/
def UnaryNfaCountInput (n code : ℕ) (a : Fin 13 → ℕ) : Prop := a 8 = n ∧ a 9 = code

private theorem countInput_frame {a b : Fin 13 → ℕ} {n code : ℕ}
    (h : UnaryNfaScanFrame unaryNfaCountRegisters a b) (ha : UnaryNfaCountInput n code a) :
    UnaryNfaCountInput n code b :=
  ⟨(countFrame_at h 8 (by decide)).trans ha.1, (countFrame_at h 9 (by decide)).trans ha.2⟩

def countNextTest {K d : ℕ} (L : UniformRegLayout K d (13 + 2))
    (edgeTest queryTest : HeadProg K Bool) : HeadProg K Unit :=
  headBind (unaryNfaCountedScan L unaryNfaCountRegisters 10 edgeTest queryTest) fun hit =>
    if hit then (RCmd.inc 12).compile L else .ret ()

def countNextLayer {K d : ℕ} (L : UniformRegLayout K d (13 + 2))
    (edgeTest queryTest : HeadProg K Bool) : HeadProg K Unit :=
  headSeq ((RCmd.seq (.clear 11) (.clear 12)).compile L)
    (headSeq (boundedRegisterLoop L 11 3 (countNextTest L edgeTest queryTest))
      ((RCmd.copy 10 12).compile L))

private theorem countNextLayer_returns {K d N n code : ℕ}
    (L : UniformRegLayout K d (13 + 2)) {w : List Bool}
    (edge : Fin N → Fin N → Bool) (start : Fin N)
    {edgeTest queryTest : HeadProg K Bool}
    (het : UnaryNfaPathEdgeSpecAt L unaryNfaCountRegisters.path w edge edgeTest (UnaryNfaCountInput n code))
    (hqt : ∀ target : Fin N, UnaryNfaScanQuerySpecAt L unaryNfaCountRegisters w (reachQuery edge target)
      queryTest (fun a => UnaryNfaCountInput n code a ∧ a 11 = target.val))
    {a : Fin 13 → ℕ} {p : HeadPos K w.length} (hp : RInv L p a)
    (ha : UnaryNfaCountInput n code a) (hsource : a 0 = start.val) (hlimit : a 3 = N)
    (hprev : a 10 = reachableCount edge start (a 2)) :
    TransferReturns w (countNextLayer L edgeTest queryTest) p
      (fun _ q => ∃ b, RInv L q b ∧ UnaryNfaCountInput n code b ∧
        b 0 = start.val ∧ b 3 = N ∧ b 2 = a 2 ∧
        b 10 = reachableCount edge start (a 2 + 1)) := by
  let I (i : ℕ) (b : Fin 13 → ℕ) : Prop :=
    UnaryNfaCountInput n code b ∧ b 0 = start.val ∧ b 2 = a 2 ∧ b 10 = a 10 ∧
      ReachNextCount edge start (a 2) (a 10) i (b 12)
  have hbody (b : Fin 13 → ℕ) (u : HeadPos K w.length)
      (hb : RInv L u b) (hlim : b 3 = N) (hi : b 11 < N) (hI : I (b 11) b) :
      TransferReturns w (countNextTest L edgeTest queryTest) u (fun _ q =>
        ∃ c, RInv L q c ∧ c 3 = N ∧ c 11 = b 11 ∧
          I (b 11 + 1) (uniformRegWrite c 11 (b 11 + 1))) := by
    let target : Fin N := ⟨b 11, hi⟩
    obtain ⟨hin, hsrc, htime, hold, hprefix⟩ := hI
    have het' : UnaryNfaPathEdgeSpecAt L unaryNfaCountRegisters.path w edge edgeTest
        (fun x => UnaryNfaCountInput n code x ∧ x 11 = target.val) :=
      fun x p s t hx h => het x p s t hx h.1
    have harg : b 10 = reachableCount edge start (b 2) := by rw [hold, htime, hprev]
    have hstable {x y : Fin 13 → ℕ} (hf : UnaryNfaScanFrame unaryNfaCountRegisters x y)
        (hx : UnaryNfaCountInput n code x ∧ x 11 = target.val) :
        UnaryNfaCountInput n code y ∧ y 11 = target.val :=
      ⟨countInput_frame hf hx.1, (countFrame_at hf 11 (by decide)).trans hx.2⟩
    unfold countNextTest
    refine transfer_returns_bind (unaryNfaCountedScan_returns L unaryNfaCountRegisters 10
      (fun h => countFrame_at h 10 (by decide)) het' (hqt target) hstable
      ⟨hin, rfl⟩ start hb hsrc hlim harg) ?_
    rintro bit q ⟨c, hc, hf, hquery⟩
    have hclass : ReachClassify edge start (a 2) (a 10) target bit := by
      change ReachMarkScan edge start (b 2) (reachQuery edge target) N (b 10) bit at hquery
      unfold ReachClassify
      rwa [htime, hold] at hquery
    have hstep := ReachNextCount.advance hi bit hprefix hclass
    have hci := countFrame_at hf 11 (by decide)
    have hcl := countFrame_at hf 3 (by decide)
    have hcc := countFrame_at hf 12 (by decide)
    have hcs := countFrame_at hf 0 (by decide)
    have hct := countFrame_at hf 2 (by decide)
    have hcp := countFrame_at hf 10 (by decide)
    have hcin := countInput_frame hf hin
    have hincrement : c 12 + 1 < headCap w.length d := by
      have hcap := headRegValue_bound (L.reg (rI (3 : Fin 13))) q
      rw [hc.1, hcl, hlim] at hcap
      have hbnd := (reachNextCount_bounds hprev hprefix).2
      omega
    cases bit with
    | false =>
        apply transfer_returns_ret
        refine ⟨c, hc, hcl.trans hlim, hci, ?_⟩
        simp only [I, UnaryNfaCountInput, uniformRegWrite_ne _ _ (by decide : (8 : Fin 13) ≠ 11),
          uniformRegWrite_ne _ _ (by decide : (9 : Fin 13) ≠ 11),
          uniformRegWrite_ne _ _ (by decide : (0 : Fin 13) ≠ 11),
          uniformRegWrite_ne _ _ (by decide : (2 : Fin 13) ≠ 11),
          uniformRegWrite_ne _ _ (by decide : (10 : Fin 13) ≠ 11),
          uniformRegWrite_ne _ _ (by decide : (12 : Fin 13) ≠ 11)]
        exact ⟨hcin, hcs.trans hsrc, hct.trans htime, hcp.trans hold, by
          simpa only [Bool.toNat_false, Nat.add_zero, hcc] using hstep⟩
    | true =>
        refine transfer_returns_weaken
          (transfer_of_sound L w (.inc 12) q hc (RRun.sound L w (.inc 12 c hincrement))) ?_
        intro _ _ hz
        refine ⟨_, hz, ?_, ?_, ?_⟩
        · rw [uniformRegWrite_ne _ _ (by decide : (3 : Fin 13) ≠ 12), hcl, hlim]
        · rw [uniformRegWrite_ne _ _ (by decide : (11 : Fin 13) ≠ 12), hci]
        · simp only [I, UnaryNfaCountInput, uniformRegWrite_ne _ _ (by decide : (8 : Fin 13) ≠ 11),
            uniformRegWrite_ne _ _ (by decide : (9 : Fin 13) ≠ 11),
            uniformRegWrite_ne _ _ (by decide : (0 : Fin 13) ≠ 11),
            uniformRegWrite_ne _ _ (by decide : (2 : Fin 13) ≠ 11),
            uniformRegWrite_ne _ _ (by decide : (10 : Fin 13) ≠ 11),
            uniformRegWrite_ne _ _ (by decide : (12 : Fin 13) ≠ 11),
            uniformRegWrite_ne _ _ (by decide : (8 : Fin 13) ≠ 12),
            uniformRegWrite_ne _ _ (by decide : (9 : Fin 13) ≠ 12),
            uniformRegWrite_ne _ _ (by decide : (0 : Fin 13) ≠ 12),
            uniformRegWrite_ne _ _ (by decide : (2 : Fin 13) ≠ 12),
            uniformRegWrite_ne _ _ (by decide : (10 : Fin 13) ≠ 12), uniformRegWrite_self]
          exact ⟨hcin, hcs.trans hsrc, hct.trans htime, hcp.trans hold, by
            simpa only [Bool.toNat_true, hcc] using hstep⟩
  unfold countNextLayer headSeq
  have hinit := RRun.seq (C := headCap w.length d) (.clear (11 : Fin 13) a)
    (.clear 12 (uniformRegWrite a 11 0))
  refine transfer_returns_bind (transfer_of_sound L w _ p hp (RRun.sound L w hinit)) ?_
  intro _ u hu
  let a0 := uniformRegWrite (uniformRegWrite a 11 0) 12 0
  change RInv L u a0 at hu
  have ha0 (i : Fin 13) (hi : i ≠ 11) (hj : i ≠ 12) : a0 i = a i := by
    dsimp only [a0]
    rw [uniformRegWrite_ne _ _ hj, uniformRegWrite_ne _ _ hi]
  have hi0 : a0 11 = 0 := by
    dsimp only [a0]
    rw [uniformRegWrite_ne _ _ (by decide : (11 : Fin 13) ≠ 12), uniformRegWrite_self]
  have ha0I : I (a0 11) a0 := by
    refine ⟨⟨(ha0 8 (by decide) (by decide)).trans ha.1,
      (ha0 9 (by decide) (by decide)).trans ha.2⟩,
      (ha0 0 (by decide) (by decide)).trans hsource, ha0 2 (by decide) (by decide),
      ha0 10 (by decide) (by decide), ?_⟩
    rw [hi0]
    change ReachNextCount edge start (a 2) (a 10) 0
      (uniformRegWrite (uniformRegWrite a 11 0) 12 0 12)
    rw [uniformRegWrite_self]
    exact .start
  refine transfer_returns_bind (boundedRegisterLoop_returns L 11 3 (by decide)
    (countNextTest L edgeTest queryTest) N I hbody hu
    ((ha0 3 (by decide) (by decide)).trans hlimit) (by rw [hi0]; exact Nat.zero_le _) ha0I) ?_
  rintro _ q ⟨b, hb, hbl, _, hin, hbs, hbt, _, hn⟩
  have hcopy := RRun.copy (C := headCap w.length d) (10 : Fin 13) 12 b (by decide)
  refine transfer_returns_weaken (transfer_of_sound L w _ q hb (RRun.sound L w hcopy)) ?_
  intro _ _ hz
  refine ⟨_, hz, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (uniformRegWrite_ne _ _ (by decide : (8 : Fin 13) ≠ 10)).trans hin.1
  · exact (uniformRegWrite_ne _ _ (by decide : (9 : Fin 13) ≠ 10)).trans hin.2
  · exact (uniformRegWrite_ne _ _ (by decide : (0 : Fin 13) ≠ 10)).trans hbs
  · exact (uniformRegWrite_ne _ _ (by decide : (3 : Fin 13) ≠ 10)).trans hbl
  · exact (uniformRegWrite_ne _ _ (by decide : (2 : Fin 13) ≠ 10)).trans hbt
  · rw [uniformRegWrite_self]
    exact reachNextCount_sound hprev hn

/-- After initialization, count layers up to the number of vertices,
then test whether any reachable vertex is a blocked final configuration. -/
def unaryNfaCountProgram {K d : ℕ} (L : UniformRegLayout K d (13 + 2))
    (edgeTest queryTest acceptTest : HeadProg K Bool) : HeadProg K Bool :=
  headSeq (boundedRegisterLoop L 2 3 (countNextLayer L edgeTest queryTest))
    (unaryNfaCountedScan L unaryNfaCountRegisters 10 edgeTest acceptTest)

/-- With data registers initialized, the returned hit bit is exactly
the existential reachability query (Immerman, Theorem 1). -/
theorem unaryNfaCountProgram_returns {K d N n code : ℕ}
    (L : UniformRegLayout K d (13 + 2)) {w : List Bool}
    (edge : Fin N → Fin N → Bool) (start : Fin N) (accept : Fin N → Bool)
    {edgeTest queryTest acceptTest : HeadProg K Bool}
    (het : UnaryNfaPathEdgeSpecAt L unaryNfaCountRegisters.path w edge edgeTest (UnaryNfaCountInput n code))
    (hqt : ∀ target : Fin N, UnaryNfaScanQuerySpecAt L unaryNfaCountRegisters w (reachQuery edge target)
      queryTest (fun a => UnaryNfaCountInput n code a ∧ a 11 = target.val))
    (hat : UnaryNfaScanQuerySpecAt L unaryNfaCountRegisters w accept acceptTest (UnaryNfaCountInput n code))
    {a : Fin 13 → ℕ} {p : HeadPos K w.length} (hp : RInv L p a)
    (ha : UnaryNfaCountInput n code a) (hsrc : a 0 = start.val) (hlim : a 3 = N)
    (hzero : a 2 = 0) (hone : a 10 = 1) :
    TransferReturns w (unaryNfaCountProgram L edgeTest queryTest acceptTest) p
      (fun hit _ => hit = true ↔ ∃ v t, CountReach edge start t v ∧ accept v = true) := by
  let I (t : ℕ) (b : Fin 13 → ℕ) : Prop :=
    UnaryNfaCountInput n code b ∧ b 0 = start.val ∧ b 10 = reachableCount edge start t
  have hbody (b : Fin 13 → ℕ) (u : HeadPos K w.length)
      (hb : RInv L u b) (hbl : b 3 = N) (_ : b 2 < N) (hi : I (b 2) b) :
      TransferReturns w (countNextLayer L edgeTest queryTest) u (fun _ q =>
        ∃ c, RInv L q c ∧ c 3 = N ∧ c 2 = b 2 ∧
          I (b 2 + 1) (uniformRegWrite c 2 (b 2 + 1))) := by
    refine transfer_returns_weaken (countNextLayer_returns L edge start het hqt hb
      hi.1 hi.2.1 hbl hi.2.2) ?_
    rintro _ _ ⟨c, hc, hin, hcs, hcl, hct, hprev⟩
    refine ⟨c, hc, hcl, hct, ?_⟩
    exact ⟨⟨(uniformRegWrite_ne _ _ (by decide : (8 : Fin 13) ≠ 2)).trans hin.1,
      (uniformRegWrite_ne _ _ (by decide : (9 : Fin 13) ≠ 2)).trans hin.2⟩,
      (uniformRegWrite_ne _ _ (by decide : (0 : Fin 13) ≠ 2)).trans hcs,
      (uniformRegWrite_ne _ _ (by decide : (10 : Fin 13) ≠ 2)).trans hprev⟩
  have hI : I (a 2) a := ⟨ha, hsrc, by rw [hzero, hone, reachableCount_zero]⟩
  unfold unaryNfaCountProgram headSeq
  refine transfer_returns_bind (boundedRegisterLoop_returns L 2 3 (by decide)
    (countNextLayer L edgeTest queryTest) N I hbody hp hlim (by omega) hI) ?_
  rintro _ q ⟨b, hb, hbl, hbt, hin, hbs, hprev⟩
  have hexpected : b 10 = reachableCount edge start (b 2) := by rwa [hbt]
  refine transfer_returns_weaken (unaryNfaCountedScan_returns L unaryNfaCountRegisters 10
    (fun h => countFrame_at h 10 (by decide)) het hat
    (fun hf => countInput_frame hf) hin start hb hbs hbl hexpected) ?_
  rintro hit _ ⟨_, _, _, hs⟩
  change ReachMarkScan edge start (b 2) accept N (b 10) hit at hs
  rw [hbt] at hs hexpected
  constructor
  · intro h
    obtain ⟨v, _, hr, hv⟩ := ((reachMarkScan_sound hs).2.2 hexpected).mp h
    exact ⟨v, N, hr, hv⟩
  · rintro ⟨v, t, hr, hv⟩
    exact ((reachMarkScan_sound hs).2.2 hexpected).mpr
      ⟨v, v.isLt, (countReach_horizon_iff edge start v).mpr ⟨t, hr⟩, hv⟩


end Agafonov.Closing.Holzer2
