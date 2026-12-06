module
public import Agafonov.Closing.Holzer3.CompleteProjectionInitialization
public import Agafonov.Closing.Holzer2.DefinedTimeCompleteTests
public import Agafonov.Holzer.UniformRefRun
public import Agafonov.Holzer.UniformHeadsDecide
@[expose] public section

/-!
# Ordinary logarithmic-space closure under indexed projections

Holzer (2002), Lemma 7 and Corollary 9. A deterministic finite-control
loop simulates the target multi-head machine, reading each virtual
symbol on demand. Only boundary configurations matter for ordinary
logarithmic space. No synchronized physical trajectory is assumed.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

section Simulation

variable {m : ℕ → ℕ} {ell : ℕ → ℕ → ℕ} {k q : ℕ}
variable (PA : RProg 2 (fun z => completeLiteralAddress ell (z 0) (z 1)))
  (PT : RProg 2 (fun z => completeLiteralTag m ell (z 0) (z 1)))
variable (d : ℕ)

local notation "K" => completeHeads k PA.m PT.m d
local notation "L" => completeLayout k PA.m PT.m d
local notation "W" => completeRegisters k PA.m PT.m
local notation "N" => completeN k PA.m PT.m
local notation "P" => completePos k PA.m PT.m
local notation "V" => completeProjectionWord m ell

/-- Read the entire source observation, then choose the one enabled
source action. A blocked state returns its verdict without movement. -/
def completeRound (M : HolzerMachine Bool k q) (s : Fin q) : HeadProg K (Fin q ⊕ Bool) :=
  headBind (completeReadView PA PT k d) fun v =>
    match act0 M s (fun i => completeUnmark (v i)) with
    | none => .ret (.inr (decide (s ∈ M.final)))
    | some a => headSeq ((completeMovePositions k PA.m PT.m a.2).compile L) (.ret (.inl a.1))

/-- The finite-view read, action selection and numerical movement form a deterministic program. -/
theorem completeRound_det (M : HolzerMachine Bool k q) (s : Fin q) : HeadDet (completeRound PA PT d M s) := by
  unfold completeRound
  apply HeadDet.bind (completeReadView_det PA PT k d)
  intro v
  cases act0 M s (fun i => completeUnmark (v i)) with
  | none => exact HeadDet.ret _
  | some a => exact headSeq_det (RCmd.compile_det _ _) (HeadDet.ret _)

/-- The source is blocked precisely when its view enables no action. -/
def completeBlocked (M : HolzerMachine Bool k q) (w : List Bool) (c : HolzerConfig k q w.length) : Prop :=
  ¬ ∃ a, HolzerEnabled M.instruction c.state (HolzerObserve w c) a

/-- The exact source transition relation is single-valued under the
source machine's deterministic table. -/
theorem completeLocal_unique (M : HolzerMachine Bool k q) (hd : HolzerDeterministic M.instruction)
    (w : List Bool) (c y z : HolzerConfig k q w.length)
    (hy : HeadLocal M.instruction w c y) (hz : HeadLocal M.instruction w c z) : y=z := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  have he := hd _ _ _ _ ha.1 hb.1
  subst b
  have hs := ha.2.1.trans hb.2.1.symm
  have hp : y.pos=z.pos := by
    funext i
    apply Fin.ext
    exact Int.ofNat.inj ((ha.2.2 i).trans (hb.2.2 i).symm)
  cases y with
  | mk ys yp =>
    cases z with
    | mk zs zp =>
      change ys=zs at hs
      change yp=zp at hp
      subst zs
      subst zp
      rfl

variable (hc : ∀ n p, p≤m n+1 → rCap ![n,p] PA.d ≤ headCap n (d+1) ∧
      rCap ![n,p] PT.d ≤ headCap n (d+1) ∧ m n+2 ≤ headCap n (d+1))
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j)=some l)
    (hb : ∀ n j, ell n j≤2*n+1)

include hc hv hb in
/-- The round either returns a blocked verdict or completes precisely
one genuine local source step. All memory registers remain bounded. -/
theorem completeRound_returns (M : HolzerMachine Bool k q) (w : List Bool)
    (c : HolzerConfig k q (V w).length) (p : HeadPos K w.length)
    (hp : completeSimulationInv PA PT d w c p) :
    TransferReturns w (completeRound PA PT d M c.state) p (fun e u =>
      match e with
      | .inr b => completeBlocked M (V w) c ∧ b=decide (c.state∈M.final)
      | .inl s => ∃ z : HolzerConfig k q (V w).length,
          HeadLocal M.instruction (V w) c z ∧ z.state=s ∧ completeSimulationInv PA PT d w z u) := by
  obtain ⟨a,ha,hn,hpos⟩ := hp
  unfold completeRound
  refine transfer_returns_bind (completeReadView_returns PA PT k d w (fun n p h =>
    ⟨(hc n p h).1,(hc n p h).2.1⟩) hv hb q c a p ha hn hpos) ?_
  rintro v u ⟨hview,s,hs,hcore⟩
  have hsN := hcore.1.trans hn
  have hsP (i : Fin k) : s (P i)=(c.pos i).val := (hcore.2 i).trans (hpos i)
  rw [hview]
  cases he : act0 M c.state (HolzerObserve (V w) c) with
  | none =>
    have hno : completeBlocked M (V w) c := by
      intro hn
      unfold act0 at he
      rw [dite_eq_left hn] at he
      cases he
    exact transfer_returns_ret ⟨hno,rfl⟩
  | some action =>
    obtain ⟨z,hstep,hstate,_⟩ := exists_localStep M (V w) c (act0_enabled M he)
    have hcap := (hc w.length 0 (by omega)).2.2
    have hbound (i : Fin k) : (z.pos i).val < headCap w.length (d+1) := by
      have h := (z.pos i).isLt
      have hlen := completeProjectionWord_length m ell w
      omega
    obtain ⟨t,ht,htN,htP⟩ := completeMovePositions_run k PA.m PT.m
      (headCap w.length (d+1)) action.2 s (fun i => (c.pos i).val) (fun i => (z.pos i).val)
      hsP hstep.2.2 hbound
    refine transfer_returns_bind (completeCommand_returns L w s t _ ht u hs) ?_
    intro _ y hy
    exact transfer_returns_ret ⟨z,⟨action,hstep⟩,hstate,t,hy,htN.trans hsN,htP⟩

/-- The structured loop starts in the given source control state. -/
def completeLoop (M : HolzerMachine Bool k q) (s : Fin q) : HeadProg K Bool :=
  .loop inferInstance (completeRound PA PT d M) s

/-- Iterating the deterministic source round remains syntactically deterministic. -/
theorem completeLoop_det (M : HolzerMachine Bool k q) (s : Fin q) : HeadDet (completeLoop PA PT d M s) :=
  HeadDet.loop s (completeRound_det PA PT d M)

include hc hv hb in
private theorem completeLoop_sound (M : HolzerMachine Bool k q) (w : List Bool)
    (c : HolzerConfig k q (V w).length) (p y : HeadPos K w.length) (r : Bool)
    (hp : completeSimulationInv PA PT d w c p)
    (hr : HeadExec w (completeLoop PA PT d M c.state) p r y) :
    ∃ z : HolzerConfig k q (V w).length, Relation.ReflTransGen (HeadLocal M.instruction (V w)) c z ∧
      completeBlocked M (V w) z ∧ r=decide (z.state∈M.final) := by
  have hg := headGraph_complete w hr
  unfold completeLoop at hg
  rw [headGraph_loop,headLoopGraph_eval] at hg
  have aux : ∀ s u b v,
      HeadNetExec (fun j : Fin q => headGraph (completeRound PA PT d M j))
        (fun _ e => e) w s u b v →
      ∀ x : HolzerConfig k q (V w).length, x.state=s → completeSimulationInv PA PT d w x u →
        ∃ z : HolzerConfig k q (V w).length, Relation.ReflTransGen (HeadLocal M.instruction (V w)) x z ∧
          completeBlocked M (V w) z ∧ b=decide (z.state∈M.final) := by
    intro s u b v h
    induction h with
    | @done i e u v b he hr =>
      intro x hx hp
      change e=Sum.inr b at hr
      subst e
      have hbody := headGraph_sound (completeRound PA PT d M i) w u v (.inr b) he
      rw [←hx] at hbody
      have h := (completeRound_returns PA PT d hc hv hb M w x u hp).2 _ _ hbody
      exact ⟨x,.refl,h.1,h.2⟩
    | @again i j e u z v b he hr hnext ih =>
      intro x hx hp
      change e=Sum.inl j at hr
      subst e
      have hbody := headGraph_sound (completeRound PA PT d M i) w u z (.inl j) he
      rw [←hx] at hbody
      obtain ⟨x',hstep,hx',hpre⟩ := (completeRound_returns PA PT d hc hv hb M w x u hp).2 _ _ hbody
      obtain ⟨z',hz',hblk,hver⟩ := ih x' hx' hpre
      exact ⟨z',.head hstep hz',hblk,hver⟩
  exact aux _ _ _ _ hg c rfl hp

include hc hv hb in
private theorem completeLoop_complete (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (w : List Bool)
    (c z : HolzerConfig k q (V w).length)
    (hpath : Relation.ReflTransGen (HeadLocal M.instruction (V w)) c z)
    (hblk : completeBlocked M (V w) z) :
    ∀ p, completeSimulationInv PA PT d w c p →
      ∃ u, HeadExec w (completeLoop PA PT d M c.state) p (decide (z.state∈M.final)) u := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro p hp
    have hr := completeRound_returns PA PT d hc hv hb M w z p hp
    obtain ⟨e,u,he⟩ := hr.1
    have hpost := hr.2 e u he
    cases e with
    | inr b =>
      have heq := hpost.2
      subst b
      exact ⟨u,.loopDone he⟩
    | inl s =>
      obtain ⟨x,⟨action,hstep⟩,_,_⟩ := hpost
      exact False.elim (hblk ⟨action,hstep.1⟩)
  | @head x y hxy hrest ih =>
    intro p hp
    have hr := completeRound_returns PA PT d hc hv hb M w x p hp
    obtain ⟨e,u,he⟩ := hr.1
    have hpost := hr.2 e u he
    cases e with
    | inr b =>
      obtain ⟨action,hstep⟩ := hxy
      exact False.elim (hpost.1 ⟨action,hstep.1⟩)
    | inl s =>
      obtain ⟨y',hy',hs,hpu⟩ := hpost
      have heq := completeLocal_unique M hdet (V w) x y' y hy' hxy
      subst y'
      subst s
      obtain ⟨v,hv⟩ := ih u hpu
      exact ⟨v,.loopAgain he hv⟩

/-- The on-demand simulator accepts by blocked-final source acceptance.
A divergent source has no finite blocked-final prefix and cannot return
true from this program. -/
def completeProgram (M : HolzerMachine Bool k q) : HeadProg K Bool :=
  headSeq (completeInitialize (k:=k) PA PT d) (completeLoop PA PT d M M.start)

/-- The complete projected-word simulator is a deterministic head program. -/
theorem completeProgram_det (M : HolzerMachine Bool k q) : HeadDet (completeProgram PA PT d M) :=
  headSeq_det (completeInitialize_det PA PT d) (completeLoop_det PA PT d M M.start)

include hc hv hb in
/-- Successful accepting exits of the projected-word simulator correspond exactly to blocked-final source runs. -/
theorem completeProgram_accepts (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (w : List Bool) :
    (∃ u, HeadExec w (completeProgram PA PT d M) (headOrigin K w.length) true u) ↔
      HolzerUniformAccepts M (V w) := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨p,hinit,hloop⟩ := (headExec_seq_iff w _ _ _ _ _).mp hu
    have hp := (completeInitialize_returns PA PT d M w _).2 _ _ hinit
    obtain ⟨z,hpath,hblk,hver⟩ := completeLoop_sound PA PT d hc hv hb M w
      (HolzerInitial M.start) p u true hp hloop
    obtain ⟨t,ht⟩ := (headUniformPath_holds k q M (V w) z).mpr hpath
    exact ⟨t,z,⟨ht,(Logspace.heads_uniform_blocked M (V w) t z).mpr hblk⟩,of_decide_eq_true hver.symm⟩
  · rintro ⟨t,z,⟨ht,hblk⟩,hf⟩
    have hpath := (headUniformPath_holds k q M (V w) z).mp ⟨t,ht⟩
    let p0 := headOrigin K w.length
    have hinit := completeInitialize_returns PA PT d M w p0
    obtain ⟨r,p,hr⟩ := hinit.1
    cases r
    have hp := hinit.2 () p hr
    obtain ⟨u,hu⟩ := completeLoop_complete PA PT d hc hv hb M hdet w
      (HolzerInitial M.start) z hpath ((Logspace.heads_uniform_blocked M (V w) t z).mp hblk) p hp
    rw [decide_eq_true hf] at hu
    exact ⟨u,(headExec_seq_iff w _ _ _ _ _).mpr ⟨p,hr,hu⟩⟩

end Simulation

/-- Ordinary deterministic logspace is closed under the logspace-indexed
literal projections of Lemma 7. -/
theorem completeLogspace_projectionClosed :
    HolzerReductionClosed LogspaceL HolzerIndexedProjectionRed := by
  intro A B f hf hreduce hB
  obtain ⟨m,ell,hm,he,⟨D,e,hD,hpoly⟩,hv,hdef,hword⟩ := hf
  obtain ⟨PA⟩ := completeLiteralAddress_reg ell he
  obtain ⟨PT⟩ := completeLiteralTag_reg m ell hm he
  obtain ⟨d,hcap⟩ := completeProjection_capacity m D e hpoly PA.d PT.d
  obtain ⟨k,hk,hhead⟩ := holzerLogspaceToHeads_holds.1 _ hB
  obtain ⟨_,_,_,q,M,hdet,_,hM⟩ := hhead
  have hbound := holzerIndexedProjection_selector_bound m ell hv hdef
  have hK : 0 < completeHeads k PA.m PT.m d := by unfold completeHeads; omega
  apply uniformHeadDecide_mem hK (completeProgram PA PT d M) (completeProgram_det PA PT d M) A
  intro w
  rw [hreduce w,←hM,hword w]
  exact (completeProgram_accepts PA PT d hcap hv hbound M (hdet rfl) w).symm

/-- Under the nondeterministic head inclusion in Corollary 9, ordinary
complexity classes L and NL coincide, without a trajectory generator. -/
theorem completeDefinedTime_ndet_implies_L_eq_NL
    (h : HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion .definedTime) : LogspaceL = LogspaceNL :=
  Agafonov.Closing.Holzer2.holzerDefinedTime_ndet_inclusion_implies_L_eq_NL
    completeLogspace_projectionClosed h

end

end Agafonov.Closing.Holzer3
