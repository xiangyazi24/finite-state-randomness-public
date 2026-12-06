module
public import Agafonov.Closing.Holzer2.UnaryNfaPathProgram
@[expose] public section

/-!
# Streaming marks in head registers

The path target is the current scan index. A branch can skip the
index or certify a bounded path before incrementing the marked count.
The finite control remembers whether any marked vertex met the query.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- The path routine's registers and a separate count of marked vertices. -/
structure UnaryNfaScanRegisters (m : ℕ) where
  /-- Path registers. Its target serves as the current scan index. -/
  path : UnaryNfaPathRegisters m
  /-- Counter for vertices marked so far. -/
  marked : Fin m
  /-- The count is outside the entire path register block. -/
  marked_ne : ∀ i, marked ≠ path i

/-- The next vertex to visit, also the destination of a path witness. -/
abbrev UnaryNfaScanRegisters.index {m : ℕ} (R : UnaryNfaScanRegisters m) : Fin m :=
  R.path.target

/-- The scan preserves every register outside the scan counters and the
path witness's three working registers. -/
def UnaryNfaScanFrame {m : ℕ} (R : UnaryNfaScanRegisters m) (a b : Fin m → ℕ) : Prop :=
  ∀ i, i ≠ R.index → i ≠ R.marked → i ≠ R.path.elapsed → i ≠ R.path.current →
    i ≠ R.path.candidate → b i = a i

private theorem scanFrame_trans {m : ℕ} {R : UnaryNfaScanRegisters m} {a b c : Fin m → ℕ}
    (hab : UnaryNfaScanFrame R a b) (hbc : UnaryNfaScanFrame R b c) : UnaryNfaScanFrame R a c :=
  fun i h₁ h₂ h₃ h₄ h₅ => (hbc i h₁ h₂ h₃ h₄ h₅).trans (hab i h₁ h₂ h₃ h₄ h₅)

private theorem scanPath_neq {m : ℕ} (R : UnaryNfaScanRegisters m)
    {i j : Fin 7} (hi : i.val < 4) (hj : 4 ≤ j.val) : R.path i ≠ R.path j := by
  intro e
  have h := congrArg Fin.val (R.path.injective e)
  omega

private theorem scanFrame_controls {m : ℕ} {R : UnaryNfaScanRegisters m} {a b : Fin m → ℕ}
    (h : UnaryNfaScanFrame R a b) {i : Fin 7} (hi : i.val < 4) (hne : i ≠ 1) :
    b (R.path i) = a (R.path i) :=
  h _ (R.path.injective.ne hne) (R.marked_ne i).symm
    (scanPath_neq R hi (by decide : 4 ≤ (4 : Fin 7).val))
    (scanPath_neq R hi (by decide : 4 ≤ (5 : Fin 7).val))
    (scanPath_neq R hi (by decide : 4 ≤ (6 : Fin 7).val))

private theorem scanPath_controls {m : ℕ} {R : UnaryNfaScanRegisters m} {a b : Fin m → ℕ}
    (h : UnaryNfaPathFrame R.path a b) {i : Fin 7} (hi : i.val < 4) :
    b (R.path i) = a (R.path i) :=
  h _ (scanPath_neq R hi (by decide : 4 ≤ (4 : Fin 7).val))
    (scanPath_neq R hi (by decide : 4 ≤ (5 : Fin 7).val))
    (scanPath_neq R hi (by decide : 4 ≤ (6 : Fin 7).val))

private theorem scanPath_marked {m : ℕ} {R : UnaryNfaScanRegisters m} {a b : Fin m → ℕ}
    (h : UnaryNfaPathFrame R.path a b) : b R.marked = a R.marked :=
  h _ (R.marked_ne 4) (R.marked_ne 5) (R.marked_ne 6)

private theorem scanPath_frame {m : ℕ} {R : UnaryNfaScanRegisters m} {a b : Fin m → ℕ}
    (h : UnaryNfaPathFrame R.path a b) : UnaryNfaScanFrame R a b :=
  fun i _ _ hi hj hk => h i hi hj hk

/-- On allowed numerical states, the caller's query tests the current
vertex and preserves the represented state. -/
def UnaryNfaScanQuerySpecAt {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (w : List Bool) (query : Fin N → Bool)
    (test : HeadProg K Bool) (Allowed : (Fin m → ℕ) → Prop) : Prop :=
  ∀ (a : Fin m → ℕ) (p : HeadPos K w.length) (v : Fin N),
    RInv L p a → Allowed a → a R.path.limit = N → a R.index = v.val →
    TransferReturns w test p (fun ans q => RInv L q a ∧ ans = query v)

/-- An unguarded query tests the current vertex on every represented
state and preserves the represented registers. -/
def UnaryNfaScanQuerySpec {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (w : List Bool) (query : Fin N → Bool)
    (test : HeadProg K Bool) : Prop :=
  ∀ (a : Fin m → ℕ) (p : HeadPos K w.length) (v : Fin N),
    RInv L p a → a R.path.limit = N → a R.index = v.val →
    TransferReturns w test p (fun ans q => RInv L q a ∧ ans = query v)

private theorem unaryNfaScanQuerySpec_trivial {K m d N : ℕ} {L : UniformRegLayout K d (m + 2)}
    {R : UnaryNfaScanRegisters m} {w : List Bool} {query : Fin N → Bool} {test : HeadProg K Bool}
    (h : UnaryNfaScanQuerySpec L R w query test) :
    UnaryNfaScanQuerySpecAt L R w query test (fun _ => True) :=
  fun a p v hp _ => h a p v hp

private theorem unaryNfaScanEdgeSpec_trivial {K m d N : ℕ} {L : UniformRegLayout K d (m + 2)}
    {R : UnaryNfaScanRegisters m} {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    (h : UnaryNfaPathEdgeSpec L R.path w edge test) :
    UnaryNfaPathEdgeSpecAt L R.path w edge test (fun _ => True) :=
  fun a p x y hp _ => h a p x y hp

def unaryNfaScanInitCmd {m : ℕ} (R : UnaryNfaScanRegisters m) : RCmd m :=
  .seq (.clear R.marked) (.clear R.index)

private def unaryNfaScanInitState {m : ℕ} (R : UnaryNfaScanRegisters m)
    (a : Fin m → ℕ) : Fin m → ℕ :=
  uniformRegWrite (uniformRegWrite a R.marked 0) R.index 0

private theorem unaryNfaScanInit_frame {m : ℕ} (R : UnaryNfaScanRegisters m)
    (a : Fin m → ℕ) : UnaryNfaScanFrame R a (unaryNfaScanInitState R a) := by
  intro i hi hc _ _ _
  rw [unaryNfaScanInitState, uniformRegWrite_ne _ _ hi, uniformRegWrite_ne _ _ hc]

private theorem unaryNfaScanInit_registers {m : ℕ} (R : UnaryNfaScanRegisters m)
    (a : Fin m → ℕ) : unaryNfaScanInitState R a R.index = 0 ∧ unaryNfaScanInitState R a R.marked = 0 := by
  constructor
  · rw [unaryNfaScanInitState, uniformRegWrite_self]
  · rw [unaryNfaScanInitState, uniformRegWrite_ne _ _ (R.marked_ne 1), uniformRegWrite_self]

private theorem unaryNfaScanInit_returns {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {a : Fin m → ℕ} {p : HeadPos K w.length}
    (hp : RInv L p a) :
    TransferReturns w ((unaryNfaScanInitCmd R).compile L) p (fun _ q => RInv L q (unaryNfaScanInitState R a)) :=
  transfer_of_sound L w _ p hp (RRun.sound L w
    (.seq (.clear R.marked a) (.clear R.index (uniformRegWrite a R.marked 0))))

def unaryNfaScanAdvanceCmd {m : ℕ} (R : UnaryNfaScanRegisters m) (mark : Bool) : RCmd m :=
  if mark then .seq (.inc R.marked) (.inc R.index) else .inc R.index

private def unaryNfaScanAdvanceState {m : ℕ} (R : UnaryNfaScanRegisters m) (mark : Bool)
    (a : Fin m → ℕ) : Fin m → ℕ :=
  uniformRegWrite (if mark then uniformRegWrite a R.marked (a R.marked + 1) else a)
    R.index (a R.index + 1)

private theorem unaryNfaScanAdvance_frame {m : ℕ} (R : UnaryNfaScanRegisters m)
    (mark : Bool) (a : Fin m → ℕ) : UnaryNfaScanFrame R a (unaryNfaScanAdvanceState R mark a) := by
  intro i hi hc _ _ _
  cases mark
  · exact uniformRegWrite_ne _ _ hi
  · exact (uniformRegWrite_ne _ _ hi).trans (uniformRegWrite_ne _ _ hc)

private theorem unaryNfaScanAdvance_registers {m : ℕ} (R : UnaryNfaScanRegisters m)
    (mark : Bool) (a : Fin m → ℕ) :
    unaryNfaScanAdvanceState R mark a R.index = a R.index + 1 ∧
      unaryNfaScanAdvanceState R mark a R.marked = a R.marked + mark.toNat := by
  constructor
  · rw [unaryNfaScanAdvanceState, uniformRegWrite_self]
  · rw [unaryNfaScanAdvanceState, uniformRegWrite_ne _ _ (R.marked_ne 1)]
    cases mark
    · rfl
    · exact uniformRegWrite_self _ _ _

private theorem unaryNfaScanAdvance_returns {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (mark : Bool) {w : List Bool} {a : Fin m → ℕ}
    {p : HeadPos K w.length} (hp : RInv L p a) (hlt : a R.index < a R.path.limit)
    (hcount : a R.marked ≤ a R.index) :
    TransferReturns w ((unaryNfaScanAdvanceCmd R mark).compile L) p
      (fun _ q => RInv L q (unaryNfaScanAdvanceState R mark a)) := by
  have hb := headRegValue_bound (L.reg (rI R.path.limit)) p
  rw [hp.1 R.path.limit] at hb
  cases mark with
  | false =>
    exact transfer_of_sound L w _ p hp (RRun.sound L w (.inc R.index a (by omega)))
  | true =>
    have hc : uniformRegWrite a R.marked (a R.marked + 1) R.index + 1 < headCap w.length d := by
      rw [uniformRegWrite_ne _ _ (R.marked_ne 1).symm]
      change a R.index + 1 < headCap w.length d
      omega
    have hrun := RRun.seq (.inc R.marked a (by omega))
      (.inc R.index (uniformRegWrite a R.marked (a R.marked + 1)) hc)
    rw [uniformRegWrite_ne _ _ (R.marked_ne 1).symm] at hrun
    exact transfer_of_sound L w _ p hp (RRun.sound L w hrun)

def unaryNfaScanBody {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (edgeTest queryTest : HeadProg K Bool) (hit : Bool) :
    HeadProg K (Bool ⊕ Bool) :=
  headBind ((RCond.lt R.index R.path.limit).compile L) fun more =>
    if more then
      headBind (.pick (Finset.univ : Finset Bool)) fun mark =>
        if mark then
          headBind (unaryNfaPathProgram L R.path edgeTest) fun found =>
            if found then
              headBind queryTest fun ans =>
                headSeq ((unaryNfaScanAdvanceCmd R true).compile L) (.ret (.inl (hit || ans)))
            else .fail
        else headSeq ((unaryNfaScanAdvanceCmd R false).compile L) (.ret (.inl hit))
    else .ret (.inr hit)

/-- Run the ordered scan from zero marked vertices and return the
accumulated query bit. -/
def unaryNfaScanProgram {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (edgeTest queryTest : HeadProg K Bool) : HeadProg K Bool :=
  headSeq ((unaryNfaScanInitCmd R).compile L)
    (.loop inferInstance (unaryNfaScanBody L R edgeTest queryTest) false)

private theorem unaryNfaScanBody_sound {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (het : UnaryNfaPathEdgeSpecAt L R.path w edge edgeTest Allowed)
    (hqt : UnaryNfaScanQuerySpecAt L R w query queryTest Allowed)
    (hstable : ∀ {a b}, UnaryNfaScanFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (ha : Allowed a)
    (start : Fin N) (hit : Bool) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    (hs : ReachMarkScan edge start (a R.path.length) query (a R.index) (a R.marked) hit)
    {out : Bool ⊕ Bool} (h : HeadExec w (unaryNfaScanBody L R edgeTest queryTest hit) p out q) :
    match out with
    | .inl hit' => ∃ b, RInv L q b ∧ UnaryNfaScanFrame R a b ∧
        ReachMarkScan edge start (a R.path.length) query (b R.index) (b R.marked) hit'
    | .inr ans => ans = hit ∧ q = p ∧ a R.index = N := by
  unfold unaryNfaScanBody at h
  obtain ⟨more, u, hc, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
  obtain ⟨rfl, hcmp⟩ := (transfer_cond L w (.lt R.index R.path.limit) hp).2 more u hc
  have ⟨hindex, hcount⟩ := reachMarkScan_bounds hs
  cases more with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp h
    have hn : ¬ a R.index < a R.path.limit := fun he => Bool.false_ne_true (hcmp.mpr he)
    exact ⟨rfl, rfl, by omega⟩
  | true =>
    simp only [ite_true] at h
    have hlt : a R.index < a R.path.limit := hcmp.mp rfl
    have hltN : a R.index < N := hlimit ▸ hlt
    obtain ⟨mark, u, hpick, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
    have hu := ((HeadRoundProof.execPick w _ _ _ _).mp hpick).2
    subst u
    cases mark with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨v, ha, hret⟩ := (headExec_seq_iff w _ _ _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp hret
      refine ⟨_, (unaryNfaScanAdvance_returns L R false hp hlt hcount).2 () _ ha,
        unaryNfaScanAdvance_frame R false a, ?_⟩
      obtain ⟨hi, hm⟩ := unaryNfaScanAdvance_registers R false a
      rw [hi, hm, Bool.toNat_false, Nat.add_zero]
      exact .skip hltN hs
    | true =>
      simp only [ite_true] at h
      let x : Fin N := ⟨a R.index, hltN⟩
      obtain ⟨found, v, hpath, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
      cases found with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        exact (headExec_fail_false h).elim
      | true =>
        simp only [ite_true] at h
        obtain ⟨hx, b, hb, hpathFrame, _, _⟩ :=
          unaryNfaPathProgram_soundAt L R.path het (fun h => hstable (scanPath_frame h))
            ha start x hp hlimit hsource rfl hpath
        have hbi : b R.index = a R.index := scanPath_controls hpathFrame (i := 1) (by decide)
        have hbl : b R.path.limit = a R.path.limit := scanPath_controls hpathFrame (i := 3) (by decide)
        have hbm := scanPath_marked hpathFrame
        obtain ⟨ans, z, hquery, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
        have hbAllowed := hstable (scanPath_frame hpathFrame) ha
        obtain ⟨hz, rfl⟩ := (hqt b v x hb hbAllowed (hbl.trans hlimit) hbi).2 ans z hquery
        obtain ⟨v', ha, hret⟩ := (headExec_seq_iff w _ _ _ _ _).mp h
        obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp hret
        have hadv := unaryNfaScanAdvance_returns L R true hz (by omega) (by omega)
        refine ⟨_, hadv.2 () _ ha,
          scanFrame_trans (scanPath_frame hpathFrame) (unaryNfaScanAdvance_frame R true b), ?_⟩
        obtain ⟨hi, hm⟩ := unaryNfaScanAdvance_registers R true b
        rw [hi, hm, hbi, hbm, Bool.toNat_true]
        exact .mark hltN hs hx

private theorem unaryNfaScanBody_next {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (het : UnaryNfaPathEdgeSpecAt L R.path w edge edgeTest Allowed)
    (hqt : UnaryNfaScanQuerySpecAt L R w query queryTest Allowed)
    (hstable : ∀ {a b}, UnaryNfaScanFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (ha : Allowed a)
    (start x : Fin N) (hit mark : Bool) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    (hx : a R.index = x.val) (hcount : a R.marked ≤ a R.index)
    (hcert : mark = true → CountReach edge start (a R.path.length) x) :
    ∃ q b, HeadExec w (unaryNfaScanBody L R edgeTest queryTest hit) p
      (.inl (hit || (mark && query x))) q ∧ RInv L q b ∧ UnaryNfaScanFrame R a b ∧
      b R.index = a R.index + 1 ∧ b R.marked = a R.marked + mark.toNat := by
  have hlt : a R.index < a R.path.limit := by
    rw [hx, hlimit]
    exact x.isLt
  have hc := transfer_cond L w (.lt R.index R.path.limit) hp
  obtain ⟨more, u, hu⟩ := hc.1
  obtain ⟨hu', hmore⟩ := hc.2 more u hu
  subst u
  have he : more = true := hmore.mpr hlt
  subst more
  cases mark with
  | false =>
    have ha := unaryNfaScanAdvance_returns L R false hp hlt hcount
    obtain ⟨returned, q, hq⟩ := ha.1
    cases returned
    have hexe : HeadExec w (unaryNfaScanBody L R edgeTest queryTest hit) p (.inl hit) q :=
      .bind hu (.bind (.pick p (Finset.mem_univ false)) (.bind hq (.ret _ q)))
    refine ⟨q, _, ?_, ha.2 () q hq, unaryNfaScanAdvance_frame R false a,
      unaryNfaScanAdvance_registers R false a⟩
    simpa only [Bool.false_and, Bool.or_false] using hexe
  | true =>
    obtain ⟨v, hv, b, hb, hf, _, _⟩ := unaryNfaPathProgram_completeAt L R.path het
      (fun h => hstable (scanPath_frame h)) ha start x hp hlimit hsource hx (hcert rfl)
    have hbi : b R.index = a R.index := scanPath_controls hf (i := 1) (by decide)
    have hbl : b R.path.limit = a R.path.limit := scanPath_controls hf (i := 3) (by decide)
    have hbm := scanPath_marked hf
    have hbAllowed := hstable (scanPath_frame hf) ha
    have hqrun := hqt b v x hb hbAllowed (hbl.trans hlimit) (hbi.trans hx)
    obtain ⟨ans, u, hqu⟩ := hqrun.1
    obtain ⟨hurep, rfl⟩ := hqrun.2 ans u hqu
    have ha := unaryNfaScanAdvance_returns L R true hurep (by omega) (by omega)
    obtain ⟨returned, q, hq⟩ := ha.1
    cases returned
    have hexe : HeadExec w (unaryNfaScanBody L R edgeTest queryTest hit) p
        (.inl (hit || query x)) q :=
      .bind hu (.bind (.pick p (Finset.mem_univ true)) (.bind hv (.bind hqu (.bind hq (.ret _ q)))))
    refine ⟨q, _, ?_, ha.2 () q hq,
      scanFrame_trans (scanPath_frame hf) (unaryNfaScanAdvance_frame R true b), ?_⟩
    · simpa only [Bool.true_and] using hexe
    · rw [← hbi, ← hbm]
      exact unaryNfaScanAdvance_registers R true b

private theorem unaryNfaScanBody_done {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} (edgeTest queryTest : HeadProg K Bool)
    (hit : Bool) {a : Fin m → ℕ} {p : HeadPos K w.length} (hp : RInv L p a)
    (hstop : a R.path.limit ≤ a R.index) :
    HeadExec w (unaryNfaScanBody L R edgeTest queryTest hit) p (.inr hit) p := by
  have hc := transfer_cond L w (.lt R.index R.path.limit) hp
  obtain ⟨more, u, hu⟩ := hc.1
  obtain ⟨hu', hmore⟩ := hc.2 more u hu
  subst u
  cases more with
  | false => exact .bind hu (.ret _ p)
  | true =>
    have hlt : a R.index < a R.path.limit := hmore.mp rfl
    exact ((Nat.not_lt_of_ge hstop) hlt).elim

/-- A returned bit and count certify a streaming scan under the caller's
stable numerical guard. -/
theorem unaryNfaScanProgram_soundAt {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (het : UnaryNfaPathEdgeSpecAt L R.path w edge edgeTest Allowed)
    (hqt : UnaryNfaScanQuerySpecAt L R w query queryTest Allowed)
    (hstable : ∀ {a b}, UnaryNfaScanFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (hallowed : Allowed a) (start : Fin N) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    {bit : Bool} (h : HeadExec w (unaryNfaScanProgram L R edgeTest queryTest) p bit q) :
    ∃ b, RInv L q b ∧ UnaryNfaScanFrame R a b ∧ b R.index = N ∧
      ReachMarkScan edge start (a R.path.length) query N (b R.marked) bit := by
  unfold unaryNfaScanProgram at h
  obtain ⟨u, hi, hl⟩ := (headExec_seq_iff w _ _ _ _ _).mp h
  let I (hit : Bool) (v : HeadPos K w.length) : Prop :=
    ∃ b, RInv L v b ∧ UnaryNfaScanFrame R a b ∧
      ReachMarkScan edge start (a R.path.length) query (b R.index) (b R.marked) hit
  let J (hit : Bool) (v : HeadPos K w.length) : Prop :=
    ∃ b, RInv L v b ∧ UnaryNfaScanFrame R a b ∧ b R.index = N ∧
      ReachMarkScan edge start (a R.path.length) query N (b R.marked) hit
  refine headLoop_post hl I J ?_ ?_ ?_
  · rintro hit hit' v z ⟨b, hb, hf, hs⟩ he
    have hsrc : b R.path.source = a R.path.source :=
      scanFrame_controls hf (i := 0) (by decide) (by decide)
    have hlim : b R.path.limit = a R.path.limit :=
      scanFrame_controls hf (i := 3) (by decide) (by decide)
    have hlen : b R.path.length = a R.path.length :=
      scanFrame_controls hf (i := 2) (by decide) (by decide)
    have hs' : ReachMarkScan edge start (b R.path.length) query (b R.index) (b R.marked) hit := by
      rwa [hlen]
    obtain ⟨c, hc, hframe, hres⟩ := unaryNfaScanBody_sound L R het hqt hstable (hstable hf hallowed) start hit hb
      (hsrc.trans hsource) (hlim.trans hlimit) hs' he
    exact ⟨c, hc, scanFrame_trans hf hframe, by rwa [hlen] at hres⟩
  · rintro hit ans v z ⟨b, hb, hf, hs⟩ he
    have hsrc : b R.path.source = a R.path.source :=
      scanFrame_controls hf (i := 0) (by decide) (by decide)
    have hlim : b R.path.limit = a R.path.limit :=
      scanFrame_controls hf (i := 3) (by decide) (by decide)
    have hlen : b R.path.length = a R.path.length :=
      scanFrame_controls hf (i := 2) (by decide) (by decide)
    have hs' : ReachMarkScan edge start (b R.path.length) query (b R.index) (b R.marked) hit := by
      rwa [hlen]
    obtain ⟨rfl, rfl, hidx⟩ := unaryNfaScanBody_sound L R het hqt hstable (hstable hf hallowed) start hit hb
      (hsrc.trans hsource) (hlim.trans hlimit) hs' he
    exact ⟨b, hb, hf, hidx, by rwa [hidx] at hs⟩
  · refine ⟨_, (unaryNfaScanInit_returns L R hp).2 () u hi, unaryNfaScanInit_frame R a, ?_⟩
    obtain ⟨hz, hc⟩ := unaryNfaScanInit_registers R a
    rw [hz, hc]
    exact .start

private theorem unaryNfaScanLoop_prefix {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (het : UnaryNfaPathEdgeSpecAt L R.path w edge edgeTest Allowed)
    (hqt : UnaryNfaScanQuerySpecAt L R w query queryTest Allowed)
    (hstable : ∀ {a b}, UnaryNfaScanFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (ha : Allowed a) (start : Fin N)
    (hp : RInv L p (unaryNfaScanInitState R a))
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    {i count : ℕ} {bit : Bool} (hs : ReachMarkScan edge start (a R.path.length) query i count bit) :
    ∃ b q, RInv L q b ∧ UnaryNfaScanFrame R a b ∧ b R.index = i ∧ b R.marked = count ∧
      ∀ ans z, HeadExec w (.loop inferInstance (unaryNfaScanBody L R edgeTest queryTest) bit) q ans z →
        HeadExec w (.loop inferInstance (unaryNfaScanBody L R edgeTest queryTest) false) p ans z := by
  have next {b : Fin m → ℕ} {u : HeadPos K w.length} {i count : ℕ} {hit mark : Bool}
      (hx : i < N) (hb : RInv L u b) (hf : UnaryNfaScanFrame R a b)
      (hidx : b R.index = i) (hmarked : b R.marked = count) (hle : count ≤ i)
      (hpath : mark = true → CountReach edge start (a R.path.length) ⟨i, hx⟩) :
      ∃ q c, HeadExec w (unaryNfaScanBody L R edgeTest queryTest hit) u
        (.inl (hit || (mark && query ⟨i, hx⟩))) q ∧ RInv L q c ∧ UnaryNfaScanFrame R a c ∧
        c R.index = i + 1 ∧ c R.marked = count + mark.toNat := by
    have hsrc : b R.path.source = a R.path.source :=
      scanFrame_controls hf (i := 0) (by decide) (by decide)
    have hlim : b R.path.limit = a R.path.limit :=
      scanFrame_controls hf (i := 3) (by decide) (by decide)
    have hlen : b R.path.length = a R.path.length :=
      scanFrame_controls hf (i := 2) (by decide) (by decide)
    have htest (he : mark = true) : CountReach edge start (b R.path.length) ⟨i, hx⟩ := by
      rw [hlen]
      exact hpath he
    obtain ⟨q, c, hq, hc, hframe, hix, hmk⟩ := unaryNfaScanBody_next L R het hqt hstable (hstable hf ha)
      start ⟨i, hx⟩ hit mark hb (hsrc.trans hsource) (hlim.trans hlimit) hidx (by omega) htest
    exact ⟨q, c, hq, hc, scanFrame_trans hf hframe, by rwa [hidx] at hix, by rwa [hmarked] at hmk⟩
  induction hs with
  | start =>
    obtain ⟨hidx, hmarked⟩ := unaryNfaScanInit_registers R a
    exact ⟨_, p, hp, unaryNfaScanInit_frame R a, hidx, hmarked, fun _ _ he => he⟩
  | @skip i count hit hx hs ih =>
    obtain ⟨b, u, hb, hf, hidx, hmarked, hprefix⟩ := ih
    obtain ⟨q, c, hq, hc, hframe, hix, hmk⟩ :=
      next (hit := hit) (mark := false) hx hb hf hidx hmarked (reachMarkScan_bounds hs).2
        (fun he => (Bool.false_ne_true he).elim)
    refine ⟨c, q, hc, hframe, hix, ?_, fun ans z hz => hprefix ans z (.loopAgain ?_ hz)⟩
    · rw [hmk, Bool.toNat_false, Nat.add_zero]
    · simpa only [Bool.false_and, Bool.or_false] using hq
  | @mark i count hit hx hs hp' ih =>
    obtain ⟨b, u, hb, hf, hidx, hmarked, hprefix⟩ := ih
    obtain ⟨q, c, hq, hc, hframe, hix, hmk⟩ :=
      next (hit := hit) (mark := true) hx hb hf hidx hmarked (reachMarkScan_bounds hs).2 (fun _ => hp')
    refine ⟨c, q, hc, hframe, hix, hmk, fun ans z hz => hprefix ans z (.loopAgain ?_ hz)⟩
    simpa only [Bool.true_and] using hq

/-- Every streaming certificate admits a branch under the caller's
stable numerical guard. -/
theorem unaryNfaScanProgram_completeAt {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (het : UnaryNfaPathEdgeSpecAt L R.path w edge edgeTest Allowed)
    (hqt : UnaryNfaScanQuerySpecAt L R w query queryTest Allowed)
    (hstable : ∀ {a b}, UnaryNfaScanFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (hallowed : Allowed a) (start : Fin N) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    {count : ℕ} {bit : Bool} (hs : ReachMarkScan edge start (a R.path.length) query N count bit) :
    ∃ q b, HeadExec w (unaryNfaScanProgram L R edgeTest queryTest) p bit q ∧
      RInv L q b ∧ UnaryNfaScanFrame R a b ∧ b R.index = N ∧ b R.marked = count := by
  have hinit := unaryNfaScanInit_returns L R hp
  obtain ⟨returned, u, hu⟩ := hinit.1
  cases returned
  obtain ⟨b, q, hb, hf, hidx, hmarked, hprefix⟩ :=
    unaryNfaScanLoop_prefix L R het hqt hstable hallowed start (hinit.2 () u hu) hsource hlimit hs
  have hlim : b R.path.limit = a R.path.limit :=
    scanFrame_controls hf (i := 3) (by decide) (by decide)
  have hstop : b R.path.limit ≤ b R.index := by
    simpa only [hlim, hlimit, hidx] using (Nat.le_refl N)
  have hdone := unaryNfaScanBody_done L R edgeTest queryTest bit hb hstop
  exact ⟨q, b, .bind hu (hprefix bit q (.loopDone hdone)), hb, hf, hidx, hmarked⟩

/-- Every returned query bit and marked count have a matching streaming
certificate, and all registers outside the working set are preserved. -/
theorem unaryNfaScanProgram_sound {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    (het : UnaryNfaPathEdgeSpec L R.path w edge edgeTest)
    (hqt : UnaryNfaScanQuerySpec L R w query queryTest)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (start : Fin N) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    {bit : Bool} (h : HeadExec w (unaryNfaScanProgram L R edgeTest queryTest) p bit q) :
    ∃ b, RInv L q b ∧ UnaryNfaScanFrame R a b ∧ b R.index = N ∧
      ReachMarkScan edge start (a R.path.length) query N (b R.marked) bit :=
  unaryNfaScanProgram_soundAt L R (unaryNfaScanEdgeSpec_trivial (R := R) het)
    (unaryNfaScanQuerySpec_trivial hqt) (fun _ h => h) trivial start hp hsource hlimit h

/-- Every streaming certificate is realized by a branch that reports
its bit and stores its count. -/
theorem unaryNfaScanProgram_complete {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    (het : UnaryNfaPathEdgeSpec L R.path w edge edgeTest)
    (hqt : UnaryNfaScanQuerySpec L R w query queryTest)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (start : Fin N) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    {count : ℕ} {bit : Bool} (hs : ReachMarkScan edge start (a R.path.length) query N count bit) :
    ∃ q b, HeadExec w (unaryNfaScanProgram L R edgeTest queryTest) p bit q ∧
      RInv L q b ∧ UnaryNfaScanFrame R a b ∧ b R.index = N ∧ b R.marked = count :=
  unaryNfaScanProgram_completeAt L R (unaryNfaScanEdgeSpec_trivial (R := R) het)
    (unaryNfaScanQuerySpec_trivial hqt) (fun _ h => h) trivial start hp hsource hlimit hs

/-- The program and the ordered streaming relation have the same
successful count and query outcomes. -/
theorem unaryNfaScanProgram_iff {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool}
    {query : Fin N → Bool} {edgeTest queryTest : HeadProg K Bool}
    (het : UnaryNfaPathEdgeSpec L R.path w edge edgeTest)
    (hqt : UnaryNfaScanQuerySpec L R w query queryTest)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (start : Fin N) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    (count : ℕ) (bit : Bool) :
    (∃ q b, HeadExec w (unaryNfaScanProgram L R edgeTest queryTest) p bit q ∧
      RInv L q b ∧ UnaryNfaScanFrame R a b ∧ b R.index = N ∧ b R.marked = count) ↔
      ReachMarkScan edge start (a R.path.length) query N count bit := by
  constructor
  · rintro ⟨q, b, hq, hb, _, _, hmarked⟩
    obtain ⟨c, hc, _, _, hs⟩ := unaryNfaScanProgram_sound L R het hqt start hp hsource hlimit hq
    have he : c R.marked = count :=
      (hc.1 R.marked).symm.trans ((hb.1 R.marked).trans hmarked)
    rwa [he] at hs
  · exact unaryNfaScanProgram_complete L R het hqt start hp hsource hlimit


end Agafonov.Closing.Holzer2
