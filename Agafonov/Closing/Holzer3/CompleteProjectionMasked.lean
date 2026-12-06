module
public import Agafonov.Closing.Holzer3.CompleteProjectionInitialization
public import Agafonov.Holzer.UniformRefRun
public import Agafonov.Closing.Holzer3.CompleteDataLinkInvariant
public import Agafonov.Holzer.LemmaTwo
@[expose] public section

/-!
# Masked projection fragments and source boundary semantics

Holzer (2002), Definition 1 and Lemma 7. A projected-input simulation
separates arithmetic addressing, stationary acquisition of actual data,
and source-motion updates. The source state and sampled view remain
in finite control. This separation is needed for positional agreement
of every intermediate physical step, not just ordinary logspace closure.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

/-- Phases are initialization, one virtual-symbol read, and the
chosen signed movement vector of the source machine. -/
inductive CompleteProjectionPhase (k : ℕ) where
  | init
  | read (i : Fin k)
  | move (mv : Fin k → Fin 3)
  deriving Fintype, DecidableEq

/-- Finite source state and previously sampled view. -/
abbrev CompleteProjectionData (k q : ℕ) := Fin q × (Fin k → InputSymbol)

/-- Each signed direction has a three-element finite code. -/
def completeMoveCode {k : ℕ} (mv : Fin k → HolzerDir) : Fin k → Fin 3 :=
  fun i => ⟨dirCode (mv i),by cases mv i <;> decide⟩

/-- Recover a movement vector from its finite codes. -/
def completeMoveDecode {k : ℕ} (mv : Fin k → Fin 3) : Fin k → HolzerDir :=
  fun i => dirOfCode (mv i).val

/-- The coded moves decode exactly. -/
@[simp] theorem completeMoveDecode_code {k : ℕ} (mv : Fin k → HolzerDir) :
    completeMoveDecode (completeMoveCode mv)=mv := by
  funext i
  change dirOfCode (dirCode (mv i))=mv i
  cases mv i <;> rfl

/-- The three move codes are uniquely determined by the decoded vector. -/
theorem completeMoveDecode_injective {k : ℕ} : Function.Injective (completeMoveDecode (k:=k)) := by
  intro a b h
  funext i
  have hi := congrFun h i
  change dirOfCode (a i).val=dirOfCode (b i).val at hi
  have e (j : Fin 3) : dirCode (dirOfCode j.val)=j.val := by fin_cases j <;> rfl
  apply Fin.ext
  rw [←e (a i),←e (b i),hi]

/-- The start data stores the initial source control and an empty view. -/
def completeProjectionDataStart {k q : ℕ} (M : HolzerMachine Bool k q) : CompleteProjectionData k q :=
  (M.start,fun _ => .leftEnd)

/-- The source time advances only after a completed motion fragment. -/
def completeProjectionAdvance {k : ℕ} : CompleteProjectionPhase k → ℕ
  | .move _ => 1
  | _ => 0

section Projection

variable {m : ℕ → ℕ} {ell : ℕ → ℕ → ℕ} {k q : ℕ}
variable (PA : RProg 2 (fun z => completeLiteralAddress ell (z 0) (z 1)))
  (PT : RProg 2 (fun z => completeLiteralTag m ell (z 0) (z 1)))
variable (d : ℕ)

local notation "K" => completeHeads k PA.m PT.m d
local notation "L" => completeLayout k PA.m PT.m d
local notation "W" => completeRegisters k PA.m PT.m
local notation "N" => completeN k PA.m PT.m
local notation "P" => completePos k PA.m PT.m
local notation "A" => completeAddr k PA.m PT.m
local notation "V" => completeProjectionWord m ell

/-- The actual physical input cell for a prepared literal is located
at the low digit of the address register. -/
def completeProjectionReadHead : Fin K := (L).reg (rI A) 0

/-- Only arithmetic is performed inside the masked fragments. Their
finite return is the literal tag in a read phase. -/
def completeProjectionFragment : CompleteProjectionPhase k → HeadProg K (Fin 6)
  | .init => headSeq (completeInitialize (k:=k) PA PT d) (.ret 0)
  | .read i => completePrepareRead PA PT k d i
  | .move mv => headSeq ((completeMovePositions k PA.m PT.m (completeMoveDecode mv)).compile L) (.ret 0)

/-- Each arithmetic fragment is syntactically deterministic. -/
theorem completeProjectionFragment_det (i : CompleteProjectionPhase k) :
    HeadDet (completeProjectionFragment PA PT d i) := by
  cases i with
  | init => exact headSeq_det (completeInitialize_det PA PT d) (HeadDet.ret _)
  | read i => exact completePrepareRead_det PA PT k d i
  | move mv => exact headSeq_det (RCmd.compile_det _ _) (HeadDet.ret _)

/-- The common family has separate compiled entry and return states
for each arithmetic fragment. -/
def completeProjectionFragments : UniformMaskedFragments K (CompleteProjectionPhase k) (Fin 6) where
  program := completeProjectionFragment PA PT d
  compiled i := (headCompile_holds K (Fin 6) (completeProjectionFragment PA PT d i)).choose
  correct i := (headCompile_holds K (Fin 6) (completeProjectionFragment PA PT d i)).choose_spec
  deterministic := completeProjectionFragment_det PA PT d

/-- Acquire a virtual symbol at an actual exit row, then choose the
next read or the source movement. A blocked source returns its verdict.
Every such event takes just one stationary physical transition. -/
def completeProjectionNext (hk : 0<k) (M : HolzerMachine Bool k q) :
    CompleteProjectionPhase k → Fin 6 → CompleteProjectionData k q → HolzerView Bool K →
      (CompleteProjectionPhase k × CompleteProjectionData k q) ⊕ Bool
  | .init,_,_,_ => .inl (.read ⟨0,hk⟩,completeProjectionDataStart M)
  | .move _,_,data,_ => .inl (.read ⟨0,hk⟩,(data.1,fun _ => .leftEnd))
  | .read i,r,data,view =>
    let sampled := completeTaggedSymbol r.val (headMarkInput (view (completeProjectionReadHead (k:=k) PA PT d)))
    let buffer := Function.update data.2 i sampled
    if hi : i.val+1<k then .inl (.read ⟨i.val+1,hi⟩,(data.1,buffer))
    else match act0 M data.1 (fun j => completeUnmark (buffer j)) with
      | none => .inr (decide (data.1∈M.final))
      | some a => .inl (.move (completeMoveCode a.2),(a.1,buffer))

/-- At a read entry, the source is at its exact legal prefix and the
stored buffer agrees with the old view before the read index. At a move
entry, a legal source action has been selected and its successor state
is stored; the registers still encode the old positions. -/
def completeProjectionEntry (M : HolzerMachine Bool k q) (w : List Bool) :
    ℕ → CompleteProjectionPhase k → CompleteProjectionData k q → HeadPos K w.length → Prop
  | t,.init,data,p => t=0 ∧ data=completeProjectionDataStart M ∧ p=headOrigin K w.length
  | t,.read i,data,p => ∃ c : HolzerConfig k q (V w).length,
      HolzerRun (HolzerUniformExecution M) (V w) t c ∧ c.state=data.1 ∧
      completeSimulationInv PA PT d w c p ∧ ∀ j, j.val<i.val →
        data.2 j=headMarkInput (HolzerObserve (V w) c j)
  | t,.move mv,data,p => ∃ (c z : HolzerConfig k q (V w).length) (a : HolzerAction k q),
      HolzerRun (HolzerUniformExecution M) (V w) t c ∧
      HolzerLocalStep M.instruction (V w) c a z ∧
      completeMoveDecode mv=a.2 ∧ z.state=data.1 ∧ completeSimulationInv PA PT d w c p

/-- A terminal verdict represents a finite blocked source prefix;
infinite source runs have no such accepting witness. -/
def completeProjectionTerminal (M : HolzerMachine Bool k q) (w : List Bool)
    (b : Bool) (_p : HeadPos K w.length) : Prop :=
  ∃ (t : ℕ) (c : HolzerConfig k q (V w).length),
    HolzerMaximalFinite (HolzerUniformExecution M) (V w) t c ∧ b=decide (c.state∈M.final)

private theorem completeRegValue_rep {n : ℕ} (R : HeadReg K (d+1)) (p : HeadPos K n) :
    headRegValue R (uniformReplicateHeadPos p)=headRegValue R p := by
  simp [headRegValue,uniformReplicateHeadPos]

private theorem completeRInv_rep {n : ℕ} (p : HeadPos K n) (s : Fin W → ℕ) :
    RInv L (uniformReplicateHeadPos p) s ↔ RInv L p s := by
  constructor <;> rintro ⟨h₁,h₂⟩
  · exact ⟨fun i => (completeRegValue_rep PA PT d _ p).symm.trans (h₁ i),
      (completeRegValue_rep PA PT d _ p).symm.trans h₂⟩
  · exact ⟨fun i => (completeRegValue_rep PA PT d _ p).trans (h₁ i),
      (completeRegValue_rep PA PT d _ p).trans h₂⟩

private theorem completeObserve_padded (w : List Bool) (c : HolzerConfig k q (V w).length)
    (i : Fin k) : uniformPaddedRead (V w) (c.pos i).val=headMarkInput (HolzerObserve (V w) c i) := by
  have hmin : min (c.pos i).val ((V w).length+1)=(c.pos i).val := by
    have := (c.pos i).isLt
    omega
  have he : (⟨min (c.pos i).val ((V w).length+1),by omega⟩ : Fin ((V w).length+2))=c.pos i := Fin.ext hmin
  unfold uniformPaddedRead HolzerObserve
  rw [he]

variable (hc : ∀ n p, p≤m n+1 → rCap ![n,p] PA.d ≤ headCap n (d+1) ∧
      rCap ![n,p] PT.d ≤ headCap n (d+1) ∧ m n+2≤headCap n (d+1))
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j)=some l)
    (hb : ∀ n j, ell n j≤2*n+1)

include hc hv hb in
/-- Preparing a read on the masked reference leaves the exact registers
on the actual word. Acquiring the actual letter at that exit gives
precisely the source observation; all other registers are framed. -/
theorem completeProjectionPrepare_ref (w : List Bool) (c : HolzerConfig k q (V w).length)
    (i : Fin k) (p : HeadPos K w.length) (hp : completeSimulationInv PA PT d w c p) :
    TransferReturns (List.replicate w.length false) (completePrepareRead PA PT k d i)
      (uniformReplicateHeadPos p) (fun r u =>
        let z := dataLinkUnrepPos u
        completeSimulationInv PA PT d w c z ∧
        completeTaggedSymbol r.val (headMarkInput (HolzerRead w (z (completeProjectionReadHead (k:=k) PA PT d))))=
          headMarkInput (HolzerObserve (V w) c i)) := by
  obtain ⟨s,hs,hN,hP⟩ := hp
  have hbound : (c.pos i).val≤m w.length+1 := by
    have hi := (c.pos i).isLt
    have hlen := completeProjectionWord_length m ell w
    omega
  have h₁ := (hc w.length _ hbound).1
  have h₂ := (hc w.length _ hbound).2.1
  have h := completePrepareRead_returns PA PT k d i (List.replicate w.length false) s
    (uniformReplicateHeadPos p) ((completeRInv_rep PA PT d p s).mpr hs)
    (by simpa only [List.length_replicate] using hN)
    (by simpa only [List.length_replicate,hP i] using h₁)
    (by simpa only [List.length_replicate,hP i] using h₂)
  refine transfer_returns_weaken h ?_
  rintro r u ⟨htag,t,ht,hcore,haddr⟩
  let z := dataLinkUnrepPos u
  have ht' : RInv L z t := (completeRInv_rep PA PT d z t).mp (by simpa only [z,dataLinkRep_unrep] using ht)
  have hreg : completeSimulationInv PA PT d w c z :=
    ⟨t,ht',(hcore.1.trans hN),fun j => (hcore.2 j).trans (hP j)⟩
  have hAddr : t A=completeLiteralAddress ell w.length (c.pos i).val := by
    simpa only [List.length_replicate,hP i] using haddr
  have hTag : r.val=completeLiteralTag m ell w.length (c.pos i).val := by
    simpa only [List.length_replicate,hP i] using htag
  have hfit : t A<w.length+2 := by
    rw [hAddr]
    have h := completeLiteralAddress_bound ell hb w.length (c.pos i).val
    omega
  have hread := (completeReadAddress_returns L A w t z ht' hfit).2 _ _
    (HeadExec.read (completeProjectionReadHead (k:=k) PA PT d) z)
  refine ⟨hreg,?_⟩
  rw [hTag,hread.2,hAddr,completeLiteralSymbol_correct m ell w _ hbound hv]
  exact completeObserve_padded (m:=m) (ell:=ell) w c i

include hc in
/-- The movement fragment updates the virtual positions on the
reference word and hence also on the original word's physical layout. -/
theorem completeProjectionMove_ref (M : HolzerMachine Bool k q) (w : List Bool)
    (c z : HolzerConfig k q (V w).length) (a : HolzerAction k q)
    (hstep : HolzerLocalStep M.instruction (V w) c a z) (mv : Fin k → Fin 3)
    (hmv : completeMoveDecode mv=a.2) (p : HeadPos K w.length)
    (hp : completeSimulationInv PA PT d w c p) :
    TransferReturns (List.replicate w.length false) (completeProjectionFragment PA PT d (.move mv))
      (uniformReplicateHeadPos p) (fun _ u => completeSimulationInv PA PT d w z (dataLinkUnrepPos u)) := by
  obtain ⟨s,hs,hN,hP⟩ := hp
  have hcap := (hc w.length 0 (by omega)).2.2
  have hbound (i : Fin k) : (z.pos i).val < headCap w.length (d+1) := by
    have h := (z.pos i).isLt
    have hlen := completeProjectionWord_length m ell w
    omega
  obtain ⟨t,ht,htN,htP⟩ := completeMovePositions_run k PA.m PT.m
    (headCap w.length (d+1)) a.2 s (fun i => (c.pos i).val) (fun i => (z.pos i).val)
    hP hstep.2.2 hbound
  have hrun : RRun (headCap (List.replicate w.length false).length (d+1))
      (completeMovePositions k PA.m PT.m (completeMoveDecode mv)) s t := by
    simpa only [List.length_replicate,hmv] using ht
  change TransferReturns _ (headSeq ((completeMovePositions k PA.m PT.m (completeMoveDecode mv)).compile L) (.ret 0)) _ _
  refine transfer_returns_bind (completeCommand_returns L _ s t _ hrun _ ((completeRInv_rep PA PT d p s).mpr hs)) ?_
  intro _ u hu
  have hu' : RInv L (dataLinkUnrepPos u) t :=
    (completeRInv_rep PA PT d (dataLinkUnrepPos u) t).mp (by simpa only [dataLinkRep_unrep] using hu)
  exact transfer_returns_ret ⟨t,hu',htN.trans hN,htP⟩

/-- The initialization fragment produces valid source registers on
both the masked and actual tape of the given length. -/
theorem completeProjectionInit_ref (M : HolzerMachine Bool k q) (w : List Bool) (p : HeadPos K w.length) :
    TransferReturns (List.replicate w.length false) (completeProjectionFragment PA PT d .init)
      (uniformReplicateHeadPos p) (fun _ u => completeSimulationInv PA PT d w
        (HolzerInitial M.start) (dataLinkUnrepPos u)) := by
  change TransferReturns _ (headSeq (completeInitialize (k:=k) PA PT d) (.ret 0)) _ _
  refine transfer_returns_bind (completeInitialize_returns PA PT d M _ (uniformReplicateHeadPos p)) ?_
  rintro _ u ⟨s,hs,hN,hP⟩
  have hs' : RInv L (dataLinkUnrepPos u) s :=
    (completeRInv_rep PA PT d (dataLinkUnrepPos u) s).mp (by simpa only [dataLinkRep_unrep] using hs)
  exact transfer_returns_ret ⟨s,hs',by simpa only [List.length_replicate] using hN,fun i => hP i⟩

end Projection

end

end Agafonov.Closing.Holzer3
