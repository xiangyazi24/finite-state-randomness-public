module
public import Agafonov.Closing.Holzer3.CompleteProjectionBoundary
public import Agafonov.Closing.Holzer2.DefinedTimeClosureComparisons
@[expose] public section

/-!
# Defined-time closure under indexed literal projections

Holzer (2002), Definition 1 and Corollary 9. The masked data-aware
scheduler simulates a source-defined-time machine on a virtual word.
Its paired invariant gives agreement throughout the physical run. A
finite accepting source run gives a decreasing rank for all scheduler
phases and hence a finite accepting physical path.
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

private theorem completeProjection_bounded_time (hd : HolzerDeterministic M.instruction)
    (w : List Bool) (T : ℕ) (z : HolzerConfig k q (V w).length)
    (hz : HolzerMaximalFinite (HolzerUniformExecution M) (V w) T z)
    (t : ℕ) (c : HolzerConfig k q (V w).length)
    (hr : HolzerRun (HolzerUniformExecution M) (V w) t c) : t≤T := by
  by_contra h
  have hblock := (blocked_iff_ref M hd (V w) hz.1).mp hz.2
  exact (ref_of_run M hd (V w) t c hr).2.2 T (by omega) hblock

private theorem completeProjection_terminal_true (hd : HolzerDeterministic M.instruction)
    (w : List Bool) (T : ℕ) (z : HolzerConfig k q (V w).length)
    (hz : HolzerMaximalFinite (HolzerUniformExecution M) (V w) T z) (hf : z.state∈M.final)
    (b : Bool) (p : HeadPos K w.length) (hterm : Term w b p) : b=true := by
  obtain ⟨t,c,hc,hb⟩ := hterm
  have h₁ := completeProjection_bounded_time M hd w T z hz t c hc.1
  have h₂ := completeProjection_bounded_time M hd w t c hc T z hz.1
  have ht : t=T := le_antisymm h₁ h₂
  subst t
  have hstate := ((ref_of_run M hd (V w) T c hc.1).1).trans ((ref_of_run M hd (V w) T z hz.1).1).symm
  rw [hb,hstate,decide_eq_true hf]

/-- Within a source-time interval, initialization, successive reads,
and the pending movement have a strictly decreasing rank. -/
def completeProjectionPhaseRank {k : ℕ} : CompleteProjectionPhase k → ℕ
  | .init => k+2
  | .read i => k+1-i.val
  | .move _ => 1

/-- Remaining source transitions dominate the shorter within-round rank. -/
def completeProjectionRank {k : ℕ} (T t : ℕ) (i : CompleteProjectionPhase k) : ℕ :=
  (T-t)*(k+2)+completeProjectionPhaseRank i

/-- Every continuing scheduler event decreases the rank relative to a
fixed finite blocked source run. Movement exits advance the source clock. -/
theorem completeProjectionCall_rank (hd : HolzerDeterministic M.instruction)
    (w : List Bool) (T : ℕ) (cT : HolzerConfig k q (V w).length)
    (hT : HolzerMaximalFinite (HolzerUniformExecution M) (V w) T cT)
    (t : ℕ) (i j : CompleteProjectionPhase k) (s e : CompleteProjectionData k q)
    (p z : HeadPos K w.length) (r : Fin 6)
    (hp : Entry w t i s p)
    (hcall : next i r s (fun h => HolzerRead w (z h))=.inl (j,e)) :
    completeProjectionRank T (t+completeProjectionAdvance i) j < completeProjectionRank T t i := by
  cases i with
  | init =>
    have h : ((.read ⟨0,hk⟩ : CompleteProjectionPhase k),completeProjectionDataStart M)=(j,e) := Sum.inl.inj hcall
    have h' := congrArg Prod.fst h
    change (.read ⟨0,hk⟩ : CompleteProjectionPhase k)=j at h'
    subst j
    change (T-t)*(k+2)+(k+1) < (T-t)*(k+2)+(k+2)
    omega
  | read i =>
    by_cases hi : i.val+1<k
    · have hj : (.read ⟨i.val+1,hi⟩ : CompleteProjectionPhase k)=j := by
        simp only [completeProjectionNext,dite_eq_left hi] at hcall
        exact congrArg Prod.fst (Sum.inl.inj hcall)
      subst j
      change (T-t)*(k+2)+(k+1-(i.val+1)) < (T-t)*(k+2)+(k+1-i.val)
      omega
    · obtain ⟨mv,rfl⟩ := completeProjectionLastCall PA PT d hk M i hi r s _ j e hcall
      have hlt := i.isLt
      change (T-t)*(k+2)+1 < (T-t)*(k+2)+(k+1-i.val)
      omega
  | move mv =>
    obtain ⟨c,z',a,hRun,hstep,_,_,_⟩ := hp
    have hstepRun : HolzerRun (HolzerUniformExecution M) (V w) (t+1) z' :=
      ⟨c,hRun,a,M.instruction,rfl,hstep⟩
    have hlt := completeProjection_bounded_time M hd w T cT hT (t+1) z' hstepRun
    have hj : ((.read ⟨0,hk⟩ : CompleteProjectionPhase k),(s.1,fun _ => .leftEnd))=(j,e) := Sum.inl.inj hcall
    have h' := congrArg Prod.fst hj
    change (.read ⟨0,hk⟩ : CompleteProjectionPhase k)=j at h'
    subst j
    change (T-(t+1))*(k+2)+(k+1) < (T-t)*(k+2)+1
    have he : T-t = (T-(t+1))+1 := by omega
    rw [he,Nat.add_mul,one_mul]
    omega

include hc hv hb in
/-- Every finite accepting source run yields a finite true-verdict
path of the actual-input masked scheduler. -/
theorem completeProjectionMasked_complete (hd : HolzerDeterministic M.instruction) (w : List Bool)
    (hA : HolzerUniformAccepts M (V w)) :
    HolzerUniformAccepts (dataLinkMachine F next .init (completeProjectionDataStart M)) w := by
  obtain ⟨T,cT,hT,hAccept⟩ := hA
  have aux : ∀ n t (i : CompleteProjectionPhase k) (s : CompleteProjectionData k q)
      (p : HeadPos K w.length), completeProjectionRank T t i=n → Entry w t i s p →
      ∃ z : HeadPos K w.length, Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
        (dataLinkEntry F i s,p) (.inr true,z) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t i s p hn hp
      have hreturn := completeProjectionEvent_returns PA PT d hk M hc hv hb w t i s p hp
      obtain ⟨r,u,hu⟩ := hreturn.1
      let z := dataLinkUnrepPos u
      have hex : HeadExec (List.replicate w.length false) ((F).program i)
          (uniformReplicateHeadPos p) r (uniformReplicateHeadPos z) := by
        simpa only [z,dataLinkRep_unrep] using hu
      have hpath := dataLinkFragmentEvent F next i s w p z r hex
      have hpost := hreturn.2 r u hu
      change completeProjectionEventPost PA PT d hk M w t i s r z at hpost
      unfold completeProjectionEventPost at hpost
      cases hnext : next i r s (fun h => HolzerRead w (z h)) with
      | inr b =>
        have hterm : Term w b z := by simpa only [hnext] using hpost
        have hb := completeProjection_terminal_true PA PT d M hd w T cT hT hAccept b z hterm
        subst b
        exact ⟨z,by simpa only [hnext,dataLinkNextState] using hpath⟩
      | inl call =>
        obtain ⟨j,e⟩ := call
        have hentry : Entry w (t+completeProjectionAdvance i) j e z := by
          simpa only [hnext] using hpost
        have hrank := completeProjectionCall_rank PA PT d hk M hd w T cT hT t i j s e p z r hp hnext
        have hlt : completeProjectionRank T (t+completeProjectionAdvance i) j<n := by omega
        obtain ⟨v,hv'⟩ := ih _ hlt (t+completeProjectionAdvance i) j e z rfl hentry
        have hp' : Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
            (dataLinkEntry F i s,p) (dataLinkEntry F j e,z) := by
          simpa only [hnext,dataLinkNextState] using hpath
        exact ⟨v,hp'.trans hv'⟩
  apply (dataLinkMachine_accepts_iff F next .init (completeProjectionDataStart M) w).mpr
  exact aux _ 0 .init (completeProjectionDataStart M) (headOrigin K w.length) rfl ⟨rfl,rfl,rfl⟩

include hc hv hb in
/-- The actual-input masked simulation preserves the full accepted
language, with no assumption of source halting on every input. -/
theorem completeProjectionMasked_accepts (hd : HolzerDeterministic M.instruction)
    (hData : HolzerP (HolzerUniformExecution M)) (w : List Bool) :
    HolzerUniformAccepts (dataLinkMachine F next .init (completeProjectionDataStart M)) w ↔
      HolzerUniformAccepts M (V w) :=
  ⟨completeProjectionMasked_sound PA PT d hk M hc hv hb hData w,
    completeProjectionMasked_complete PA PT d hk M hc hv hb hd w⟩

end

/-- The defined-time deterministic union is closed under the
length-regular logspace-indexed literal projections of Lemma 7. -/
theorem completeDefinedTime_projectionClosed :
    HolzerReductionClosed (HolzerDiUnion .definedTime) HolzerIndexedProjectionRed := by
  intro A B f hf hred hB
  obtain ⟨m,ell,hm,he,⟨D,e,_,hpoly⟩,hv,hdef,hword⟩ := hf
  obtain ⟨PA⟩ := completeLiteralAddress_reg ell he
  obtain ⟨PT⟩ := completeLiteralTag_reg m ell hm he
  obtain ⟨d,hcap⟩ := completeProjection_capacity m D e hpoly PA.d PT.d
  obtain ⟨k,hk,_,_,_,q,M,hd,_,hData,hLang⟩ := hB
  have hbound := holzerIndexedProjection_selector_bound m ell hv hdef
  let FF := completeProjectionFragments (k:=k) PA PT d
  let nx := completeProjectionNext PA PT d hk M
  let H := dataLinkMachine FF nx .init (completeProjectionDataStart M)
  have hK : 0<completeHeads k PA.m PT.m d := by unfold completeHeads; omega
  refine ⟨_,hK,inferInstance,inferInstance,hK,_,H,
    fun _ => dataLinkMachine_det FF nx .init (completeProjectionDataStart M),
    fun h => absurd h Bool.false_ne_true,completeProjectionMasked_definedTime PA PT d hk M hcap hv hbound hData,?_⟩
  ext w
  change HolzerUniformAccepts H w ↔ w∈A
  rw [hred w,←hLang,hword w]
  exact completeProjectionMasked_accepts PA PT d hk M hcap hv hbound (hd rfl) hData w

/-- The two-head deterministic premise of Corollary 9 is precisely
collapse of ordinary L to the defined-time deterministic union. -/
theorem completeDefinedTime_det_iff :
    HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion .definedTime ↔
      HolzerDiUnion .definedTime = LogspaceL :=
  Agafonov.Closing.Holzer2.holzerDefinedTime_complete_det_iff completeDefinedTime_projectionClosed

/-- The analogous nondeterministic premise forces the defined-time
union to equal NL. -/
theorem completeDefinedTime_ndet_iff :
    HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion .definedTime ↔
      HolzerDiUnion .definedTime = LogspaceNL :=
  Agafonov.Closing.Holzer2.holzerDefinedTime_complete_ndet_iff completeDefinedTime_projectionClosed

/-- The precise remaining uniform implication in Corollary 9, without
an additional indexed-projection closure supplier. -/
theorem completeDefinedTime_corollaryNine_iff :
    HolzerDefinedTimeCorollaryNineStatement ↔
      (HolzerDiUnion .definedTime = LogspaceL → HolzerUniformNCClass = LogspaceL) :=
  Agafonov.Closing.Holzer2.holzerDefinedTime_corollaryNine_iff_uniform_collapse completeDefinedTime_projectionClosed

/-- Equality at one exact head count as in Theorem 19 implies the
collapse of the entire defined-time deterministic union to L. -/
theorem completeDefinedTime_exactHead_implies_union
    (h : ∃ k, 2≤k ∧ HolzerUniformDiClass Bool k true false .definedTime = HolzerUniformClass Bool k true false) :
    HolzerDiUnion .definedTime = LogspaceL := by
  obtain ⟨k,hk,he⟩ := h
  apply completeDefinedTime_det_iff.mp
  intro A hA
  refine ⟨k,by omega,?_⟩
  rw [he]
  exact holzerUniform_det_mono hk (holzerUniformClass_oneWay_subset 2 true hA)

/-- The remaining implication from the defined-time union collapse
to the uniform NC¹ collapse also suffices for Theorem 19. -/
theorem completeDefinedTime_theoremNineteen_of_uniform_collapse
    (h : HolzerDiUnion .definedTime = LogspaceL → HolzerUniformNCClass = LogspaceL) :
    HolzerDefinedTimeTheoremNineteenStatement :=
  fun he => h (completeDefinedTime_exactHead_implies_union he)

end Agafonov.Closing.Holzer3
