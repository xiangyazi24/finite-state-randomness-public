module
public import Agafonov.Closing.Holzer3.CompleteProjectionMasked
@[expose] public section

/-!
# Source invariants of the masked projection scheduler

Holzer (2002), Definition 1 and Lemma 7. The ghost time increments
exactly when a source transition has been implemented. Among runs
that continue after their final read, the signed source movements
agree by the trajectory lemma; thus the next arithmetic fragment
is the same on both inputs.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

variable {m : ℕ → ℕ} {ell : ℕ → ℕ → ℕ} {k q : ℕ}
variable (PA : RProg 2 (fun z => completeLiteralAddress ell (z 0) (z 1)))
  (PT : RProg 2 (fun z => completeLiteralTag m ell (z 0) (z 1)))
variable (d : ℕ) (hk : 0<k)
variable (M : HolzerMachine Bool k q)

local notation "K" => completeHeads k PA.m PT.m d
local notation "V" => completeProjectionWord m ell
local notation "F" => completeProjectionFragments (k:=k) PA PT d
local notation "next" => completeProjectionNext PA PT d hk M
local notation "Entry" => completeProjectionEntry PA PT d M
local notation "Term" => completeProjectionTerminal PA PT d M

variable (hc : ∀ n p, p≤m n+1 → rCap ![n,p] PA.d ≤ headCap n (d+1) ∧
      rCap ![n,p] PT.d ≤ headCap n (d+1) ∧ m n+2≤headCap n (d+1))
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j)=some l)
    (hb : ∀ n j, ell n j≤2*n+1)

/-- The precise source-state postcondition of a completed scheduler
fragment, including its data-dependent exit decision. -/
def completeProjectionEventPost (w : List Bool) (t : ℕ) (i : CompleteProjectionPhase k)
    (s : CompleteProjectionData k q) (r : Fin 6) (p : HeadPos K w.length) : Prop :=
  match next i r s (fun h => HolzerRead w (p h)) with
  | .inl (j,e) => Entry w (t+completeProjectionAdvance i) j e p
  | .inr b => Term w b p

include hc hv hb in
/-- Every valid entry has a normally returning masked fragment. Its
stationary actual-data exit preserves the source invariant or returns
an actual blocked source verdict. -/
theorem completeProjectionEvent_returns (w : List Bool) (t : ℕ)
    (i : CompleteProjectionPhase k) (s : CompleteProjectionData k q) (p : HeadPos K w.length)
    (hp : Entry w t i s p) :
    TransferReturns (List.replicate w.length false) ((F).program i) (uniformReplicateHeadPos p)
      (fun r u => completeProjectionEventPost PA PT d hk M w t i s r (dataLinkUnrepPos u)) := by
  cases i with
  | init =>
    change t=0 ∧ s=completeProjectionDataStart M ∧ p=headOrigin K w.length at hp
    obtain ⟨ht,hs,_⟩ := hp
    subst t
    subst s
    refine transfer_returns_weaken (completeProjectionInit_ref PA PT d M w p) ?_
    intro r u hu
    change Entry w 0 (.read ⟨0,hk⟩) (completeProjectionDataStart M) (dataLinkUnrepPos u)
    exact ⟨HolzerInitial M.start,rfl,rfl,hu,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | move mv =>
    obtain ⟨c,z,a,hr,hstep,hmv,hs,hInv⟩ := hp
    refine transfer_returns_weaken (completeProjectionMove_ref PA PT d hc M w c z a hstep mv hmv p hInv) ?_
    intro r u hu
    change Entry w (t+1) (.read ⟨0,hk⟩) (s.1,fun _ => .leftEnd) (dataLinkUnrepPos u)
    have hRun : HolzerRun (HolzerUniformExecution M) (V w) (t+1) z :=
      ⟨c,hr,a,M.instruction,rfl,hstep⟩
    exact ⟨z,hRun,hs,hu,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | read i =>
    obtain ⟨c,hr,hstate,hInv,hbuf⟩ := hp
    refine transfer_returns_weaken (completeProjectionPrepare_ref PA PT d hc hv hb w c i p hInv) ?_
    rintro r u ⟨hinv,hsample⟩
    let z := dataLinkUnrepPos u
    let sample := completeTaggedSymbol r.val (headMarkInput (HolzerRead w (z (completeProjectionReadHead (k:=k) PA PT d))))
    let buf := Function.update s.2 i sample
    have hprefix (j : Fin k) (hj : j.val<i.val+1) : buf j=headMarkInput (HolzerObserve (V w) c j) := by
      by_cases he : j=i
      · subst j
        simp [buf,sample]
        exact hsample
      · have hne : j.val≠i.val := fun h => he (Fin.ext h)
        have hlt : j.val<i.val := by omega
        simp [buf,he,hbuf j hlt]
    by_cases hi : i.val+1<k
    · change (match (if h : i.val+1<k then Sum.inl (.read ⟨i.val+1,h⟩,(s.1,buf))
        else match act0 M s.1 (fun j => completeUnmark (buf j)) with
          | none => Sum.inr (decide (s.1∈M.final))
          | some a => Sum.inl (.move (completeMoveCode a.2),(a.1,buf))) with
        | .inl (j,e) => Entry w t j e z
        | .inr b => Term w b z)
      rw [dite_eq_left hi]
      exact ⟨c,hr,hstate,hinv,hprefix⟩
    · have hview : (fun j => completeUnmark (buf j))=HolzerObserve (V w) c := by
        funext j
        have hj := j.isLt
        rw [hprefix j (by omega),completeUnmark_mark]
      have hact : act0 M s.1 (fun j => completeUnmark (buf j)) = act0 M c.state (HolzerObserve (V w) c) := by
        rw [←hstate,hview]
      change (match (if h : i.val+1<k then Sum.inl (.read ⟨i.val+1,h⟩,(s.1,buf))
        else match act0 M s.1 (fun j => completeUnmark (buf j)) with
          | none => Sum.inr (decide (s.1∈M.final))
          | some a => Sum.inl (.move (completeMoveCode a.2),(a.1,buf))) with
        | .inl (j,e) => Entry w t j e z
        | .inr b => Term w b z)
      rw [dite_eq_right hi,hact]
      cases ha : act0 M c.state (HolzerObserve (V w) c) with
      | none =>
        have hno : ¬∃ a, HolzerEnabled M.instruction c.state (HolzerObserve (V w) c) a := by
          intro he
          unfold act0 at ha
          rw [dite_eq_left he] at ha
          cases ha
        have hblock := (Logspace.heads_uniform_blocked M (V w) t c).mpr hno
        exact ⟨t,c,⟨hr,hblock⟩,congrArg (fun x => decide (x∈M.final)) hstate.symm⟩
      | some a =>
        obtain ⟨z',hstep,hst,_⟩ := exists_localStep M (V w) c (act0_enabled M ha)
        exact ⟨c,z',a,hr,hstep,completeMoveDecode_code a.2,hst,hinv⟩

include hc hv hb in
/-- A completed phase call that continues leads to the boundary entry invariant of
the next phase. -/
theorem completeProjectionCall_inv (w : List Bool) (t : ℕ)
    (i : CompleteProjectionPhase k) (s : CompleteProjectionData k q) (p z : HeadPos K w.length)
    (r : Fin 6) (j : CompleteProjectionPhase k) (e : CompleteProjectionData k q)
    (hp : Entry w t i s p)
    (hex : HeadExec (List.replicate w.length false) ((F).program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos z))
    (hn : next i r s (fun h => HolzerRead w (z h))=.inl (j,e)) :
    Entry w (t+completeProjectionAdvance i) j e z := by
  have he := (completeProjectionEvent_returns PA PT d hk M hc hv hb w t i s p hp).2 _ _ hex
  change completeProjectionEventPost PA PT d hk M w t i s r (dataLinkUnrepPos (uniformReplicateHeadPos z)) at he
  rw [dataLinkUnrep_rep] at he
  unfold completeProjectionEventPost at he
  rw [hn] at he
  exact he

include hc hv hb in
/-- A completed phase call that stops satisfies the terminal boundary condition. -/
theorem completeProjectionStop_inv (w : List Bool) (t : ℕ)
    (i : CompleteProjectionPhase k) (s : CompleteProjectionData k q) (p z : HeadPos K w.length)
    (r : Fin 6) (b : Bool) (hp : Entry w t i s p)
    (hex : HeadExec (List.replicate w.length false) ((F).program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos z))
    (hn : next i r s (fun h => HolzerRead w (z h))=.inr b) : Term w b z := by
  have he := (completeProjectionEvent_returns PA PT d hk M hc hv hb w t i s p hp).2 _ _ hex
  change completeProjectionEventPost PA PT d hk M w t i s r (dataLinkUnrepPos (uniformReplicateHeadPos z)) at he
  rw [dataLinkUnrep_rep] at he
  unfold completeProjectionEventPost at he
  rw [hn] at he
  exact he

/-- A continuing call after the last read necessarily selects a movement fragment. -/
theorem completeProjectionLastCall (i : Fin k) (hi : ¬i.val+1<k)
    (r : Fin 6) (s : CompleteProjectionData k q) (view : HolzerView Bool K)
    (j : CompleteProjectionPhase k) (e : CompleteProjectionData k q)
    (h : next (.read i) r s view=.inl (j,e)) : ∃ mv, j=.move mv := by
  let buf := Function.update s.2 i
    (completeTaggedSymbol r.val (headMarkInput (view (completeProjectionReadHead (k:=k) PA PT d))))
  change (if hi : i.val+1<k then Sum.inl (.read ⟨i.val+1,hi⟩,(s.1,buf))
    else match act0 M s.1 (fun j => completeUnmark (buf j)) with
      | none => Sum.inr (decide (s.1∈M.final))
      | some a => Sum.inl (.move (completeMoveCode a.2),(a.1,buf)))=.inl (j,e) at h
  rw [dite_eq_right hi] at h
  cases ha : act0 M s.1 (fun j => completeUnmark (buf j)) with
  | none => simp [ha] at h
  | some a =>
    have he : ((.move (completeMoveCode a.2) : CompleteProjectionPhase k),(a.1,buf))=(j,e) := by
      simpa [ha] using h
    exact ⟨completeMoveCode a.2,(congrArg Prod.fst he).symm⟩

include hc hv hb in
/-- At the last read, any two surviving source actions have equal
movement vectors by Holzer's trajectory lemma. At other exits the
next fragment is fixed by the current phase alone. -/
theorem completeProjectionPairedCall (hData : HolzerP (HolzerUniformExecution M))
    (w v : List Bool) (t : ℕ) (i : CompleteProjectionPhase k) (s e : CompleteProjectionData k q)
    (p z : HeadPos K w.length) (p' z' : HeadPos K v.length) (r : Fin 6)
    (j j' : CompleteProjectionPhase k) (u u' : CompleteProjectionData k q)
    (hlen : w.length=v.length) (hp : Entry w t i s p) (hp' : Entry v t i e p')
    (hex : HeadExec (List.replicate w.length false) ((F).program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos z))
    (hex' : HeadExec (List.replicate v.length false) ((F).program i)
      (uniformReplicateHeadPos p') r (uniformReplicateHeadPos z'))
    (hcall : next i r s (fun h => HolzerRead w (z h))=.inl (j,u))
    (hcall' : next i r e (fun h => HolzerRead v (z' h))=.inl (j',u')) : j=j' := by
  cases i with
  | init =>
    have h₁ : ((.read ⟨0,hk⟩ : CompleteProjectionPhase k),completeProjectionDataStart M)=(j,u) := Sum.inl.inj hcall
    have h₂ : ((.read ⟨0,hk⟩ : CompleteProjectionPhase k),completeProjectionDataStart M)=(j',u') := Sum.inl.inj hcall'
    exact (congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂)
  | move mv =>
    have h₁ : ((.read ⟨0,hk⟩ : CompleteProjectionPhase k),(s.1,fun _ => .leftEnd))=(j,u) := Sum.inl.inj hcall
    have h₂ : ((.read ⟨0,hk⟩ : CompleteProjectionPhase k),(e.1,fun _ => .leftEnd))=(j',u') := Sum.inl.inj hcall'
    exact (congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂)
  | read i =>
    by_cases hi : i.val+1<k
    · have h₁ : (.read ⟨i.val+1,hi⟩ : CompleteProjectionPhase k)=j := by
        simp only [completeProjectionNext,dite_eq_left hi] at hcall
        exact congrArg Prod.fst (Sum.inl.inj hcall)
      have h₂ : (.read ⟨i.val+1,hi⟩ : CompleteProjectionPhase k)=j' := by
        simp only [completeProjectionNext,dite_eq_left hi] at hcall'
        exact congrArg Prod.fst (Sum.inl.inj hcall')
      exact h₁.symm.trans h₂
    · obtain ⟨mv,rfl⟩ := completeProjectionLastCall PA PT d hk M i hi r s _ j u hcall
      obtain ⟨mv',rfl⟩ := completeProjectionLastCall PA PT d hk M i hi r e _ j' u' hcall'
      have hw := completeProjectionCall_inv PA PT d hk M hc hv hb w t (.read i) s p z r _ u hp hex hcall
      have hw' := completeProjectionCall_inv PA PT d hk M hc hv hb v t (.read i) e p' z' r _ u' hp' hex' hcall'
      obtain ⟨c,c₁,a,hRun,hs,hmv,_,_⟩ := hw
      obtain ⟨c',c₁',b,hRun',hs',hmv',_,_⟩ := hw'
      have hl : (V w).length=(V v).length := by simp [hlen]
      have hm := HolzerP_commonMoves hData (V w) (V v) hl t c c₁ c' c₁' a b hRun hRun'
        ⟨M.instruction,rfl,hs⟩ ⟨M.instruction,rfl,hs'⟩
      have he := completeMoveDecode_injective (hmv.trans (hm.trans hmv'.symm))
      rw [he]

include hc hv hb in
/-- The concrete masked projection scheduler has the required boundary
contract; no source trajectory generator is needed. -/
def completeProjectionBoundary (hData : HolzerP (HolzerUniformExecution M)) :
    DataLinkBoundaryContract F next .init (completeProjectionDataStart M) where
  advance := completeProjectionAdvance
  entry := Entry
  terminal := Term
  initial _ := ⟨rfl,rfl,rfl⟩
  call := completeProjectionCall_inv PA PT d hk M hc hv hb
  stop := completeProjectionStop_inv PA PT d hk M hc hv hb
  pairedCall := fun w v t i s e p z p' z' r j j' u u' hl hp hp' h h' _ hn hn' =>
    completeProjectionPairedCall PA PT d hk M hc hv hb hData w v t i s e p z p' z' r j j' u u' hl hp hp' h h' hn hn'

include hc hv hb in
/-- The concrete masked projection machine satisfies defined-time
agreement of all physical trajectories, including early terminal
configurations, whenever its source machine does. -/
theorem completeProjectionMasked_definedTime (hData : HolzerP (HolzerUniformExecution M)) :
    HolzerP (HolzerUniformExecution
      (dataLinkMachine F next .init (completeProjectionDataStart M))) :=
  dataLinkMachine_definedTime (completeProjectionBoundary PA PT d hk M hc hv hb hData)

include hc hv hb in
/-- Every accepting computation of the concrete projection machine
lifts to an actual blocked-final source run. -/
theorem completeProjectionMasked_sound (hData : HolzerP (HolzerUniformExecution M)) (w : List Bool)
    (h : HolzerUniformAccepts (dataLinkMachine F next .init (completeProjectionDataStart M)) w) :
    HolzerUniformAccepts M (V w) := by
  obtain ⟨p,t,c,hc,hb⟩ := dataLinkTerminalSound
    (completeProjectionBoundary PA PT d hk M hc hv hb hData) w h
  exact ⟨t,c,hc,of_decide_eq_true hb.symm⟩

end

end Agafonov.Closing.Holzer3
