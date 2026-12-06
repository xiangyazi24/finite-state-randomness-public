module
public import Agafonov.Closing.Holzer3.CompleteDataLinkRun
@[expose] public section

/-!
# Boundary invariants for defined-time independence

Holzer (2002), Definition 1. The next fragment of a linked computation
may depend on data. To prove positional agreement, it suffices to
verify a paired invariant only when a completed fragment chooses its
successor. Every intermediate physical step, including the stationary
exit transition, preserves positional agreement.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {K : ℕ} {I ρ D : Type}

/-- Boundary contract for a source simulation. The ghost clock is the
source time; it advances by a fixed amount for a given fragment (zero
for read fragments and one for a completed source movement). The paired
call condition is needed only when both runs continue. It does not
assume positional agreement of internal linked runs. -/
structure DataLinkBoundaryContract (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool) (i0 : I) (d0 : D) where
  advance : I → ℕ
  entry : (w : List Bool) → ℕ → I → D → HeadPos K w.length → Prop
  terminal : (w : List Bool) → Bool → HeadPos K w.length → Prop
  initial : ∀ w, entry w 0 i0 d0 (headOrigin K w.length)
  call : ∀ w t i d (p q : HeadPos K w.length) r j e,
    entry w t i d p →
    HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q) →
    next i r d (fun h => HolzerRead w (q h)) = .inl (j,e) →
    entry w (t+advance i) j e q
  stop : ∀ w t i d (p q : HeadPos K w.length) r b,
    entry w t i d p →
    HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q) →
    next i r d (fun h => HolzerRead w (q h)) = .inr b → terminal w b q
  pairedCall : ∀ (w v : List Bool) t i d e
      (p q : HeadPos K w.length) (p' q' : HeadPos K v.length) r j j' u u',
    w.length=v.length → entry w t i d p → entry v t i e p' →
    HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q) →
    HeadExec (List.replicate v.length false) (F.program i)
      (uniformReplicateHeadPos p') r (uniformReplicateHeadPos q') →
    (∀ h, (q h).val=(q' h).val) →
    next i r d (fun h => HolzerRead w (q h)) = .inl (j,u) →
    next i r e (fun h => HolzerRead v (q' h)) = .inl (j',u') → j=j'

variable {F : UniformMaskedFragments K I ρ}
variable {next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool}
variable {i0 : I} {d0 : D}

/-- The single-run invariant records one partial masked fragment path
from a valid entry, or one justified terminal verdict. -/
def dataLinkPrefixInv (C : DataLinkBoundaryContract F next i0 d0)
    (w : List Bool) (z : BpConfiguration (DataLinkState F D) K w.length) : Prop :=
  (∃ b, z.1=(.inr b : DataLinkState F D) ∧ C.terminal w b z.2) ∨
  ∃ (i : I) (q : Fin (F.compiled i).states) (d : D) (t : ℕ) (p : HeadPos K w.length),
    z.1=dataLinkActive F i q d ∧ C.entry w t i d p ∧
    Relation.ReflTransGen (DataLinkMaskedStep F i w) ⟨(F.compiled i).entry,p⟩ ⟨q,z.2⟩

private theorem dataLinkPrefixInv_step (C : DataLinkBoundaryContract F next i0 d0)
    (w : List Bool) {z z' : BpConfiguration (DataLinkState F D) K w.length}
    (hz : dataLinkPrefixInv C w z)
    (hs : HolzerGenStep w (dataLinkTable F next) z z') : dataLinkPrefixInv C w z' := by
  rcases hz with ⟨b,hb,_⟩ | ⟨i,q,d,t,p,hstate,hentry,hpath⟩
  · have he : z=(.inr b,z.2) := Prod.ext hb rfl
    rw [he] at hs
    exact False.elim (dataLinkTerminal_no_step F next w b z.2 z' hs)
  · have he : z=dataLinkConfig F i d ⟨q,z.2⟩ := Prod.ext hstate rfl
    rw [he] at hs
    cases hq : uniformExitResult? (F.compiled i) q with
    | none =>
      obtain ⟨u,hu,hstep⟩ := dataLinkInternal_to_masked F next i d w ⟨q,z.2⟩ z' hq hs
      subst z'
      exact Or.inr ⟨i,u.state,d,t,p,rfl,hentry,hpath.tail hstep⟩
    | some r =>
      have hret := uniformExitResult?_eq_some (F.compiled i) q r hq
      subst q
      have hex := (dataLinkFragmentExec_iff F i w p z.2 r).mp hpath
      have hz' := (dataLinkExit_iff F next i r d w z.2 z').mp hs
      rw [hz']
      cases hnext : next i r d (fun h => HolzerRead w (z.2 h)) with
      | inr b =>
        exact Or.inl ⟨b,rfl,C.stop _ _ _ _ _ _ _ _ hentry hex hnext⟩
      | inl call =>
        obtain ⟨j,e⟩ := call
        exact Or.inr ⟨j,(F.compiled j).entry,e,t+C.advance i,z.2,rfl,
          C.call _ _ _ _ _ _ _ _ _ hentry hex hnext,.refl⟩

/-- Every reachable linked prefix satisfies the single-run invariant. -/
theorem dataLinkPrefixInv_run (C : DataLinkBoundaryContract F next i0 d0)
    (w : List Bool) (t : ℕ) (z : BpConfiguration (DataLinkState F D) K w.length)
    (hr : dataLinkRun F next i0 d0 w t z) : dataLinkPrefixInv C w z := by
  induction t generalizing z with
  | zero =>
    change z=(dataLinkEntry F i0 d0,headOrigin K w.length) at hr
    subst z
    exact Or.inr ⟨i0,(F.compiled i0).entry,d0,0,headOrigin K w.length,rfl,C.initial w,.refl⟩
  | succ t ih =>
    obtain ⟨u,hu,hs⟩ := hr
    exact dataLinkPrefixInv_step C w (ih u hu) hs

/-- Every accepting linked word has a terminal witness supplied by
the boundary contract; reaching an active fragment never accepts. -/
theorem dataLinkTerminalSound [Fintype I] [Fintype D]
    (C : DataLinkBoundaryContract F next i0 d0) (w : List Bool)
    (h : HolzerUniformAccepts (dataLinkMachine F next i0 d0) w) :
    ∃ p : HeadPos K w.length, C.terminal w true p := by
  obtain ⟨p,hpath⟩ := (dataLinkMachine_accepts_iff F next i0 d0 w).mp h
  obtain ⟨t,ht⟩ := (dataLinkRun_path_iff F next i0 d0 w _).mpr hpath
  rcases dataLinkPrefixInv_run C w t _ ht with ⟨b,hb,hterminal⟩ | ⟨i,q,d,u,v,hstate,_,_⟩
  · change (Sum.inr true : DataLinkState F D)=.inr b at hb
    have he := Sum.inr.inj hb
    subst b
    exact ⟨p,hterminal⟩
  · change (Sum.inr true : DataLinkState F D)=.inl (⟨i,q⟩,d) at hstate
    cases hstate

/-- The paired invariant compares numerical positions at every
physical time. While both states are active they also share a
fragment row and source time, but may carry different data. -/
def dataLinkPairInv (C : DataLinkBoundaryContract F next i0 d0) (w v : List Bool)
    (z : BpConfiguration (DataLinkState F D) K w.length)
    (z' : BpConfiguration (DataLinkState F D) K v.length) : Prop :=
  (∀ h, (z.2 h).val=(z'.2 h).val) ∧
  ((∃ b, z.1=(.inr b : DataLinkState F D)) ∨ (∃ b, z'.1=(.inr b : DataLinkState F D)) ∨
    ∃ (i : I) (q : Fin (F.compiled i).states) (d e : D) (t : ℕ) (p : HeadPos K w.length) (p' : HeadPos K v.length),
      z.1=dataLinkActive F i q d ∧ z'.1=dataLinkActive F i q e ∧
      C.entry w t i d p ∧ C.entry v t i e p' ∧
      Relation.ReflTransGen (DataLinkMaskedStep F i w) ⟨(F.compiled i).entry,p⟩ ⟨q,z.2⟩ ∧
      Relation.ReflTransGen (DataLinkMaskedStep F i v) ⟨(F.compiled i).entry,p'⟩ ⟨q,z'.2⟩)

private theorem dataLinkPairInv_step (C : DataLinkBoundaryContract F next i0 d0)
    (w v : List Bool) (hlen : w.length=v.length)
    {z x : BpConfiguration (DataLinkState F D) K w.length}
    {z' x' : BpConfiguration (DataLinkState F D) K v.length}
    (hp : dataLinkPairInv C w v z z')
    (hs : HolzerGenStep w (dataLinkTable F next) z x)
    (hs' : HolzerGenStep v (dataLinkTable F next) z' x') : dataLinkPairInv C w v x x' := by
  obtain ⟨hpos,hstate⟩ := hp
  rcases hstate with ⟨b,hb⟩ | ⟨b,hb⟩ | ⟨i,q,d,e,t,p,p',hz,hz',he,he',hpath,hpath'⟩
  · have h : z=(.inr b,z.2) := Prod.ext hb rfl
    rw [h] at hs
    exact False.elim (dataLinkTerminal_no_step F next w b z.2 x hs)
  · have h : z'=(.inr b,z'.2) := Prod.ext hb rfl
    rw [h] at hs'
    exact False.elim (dataLinkTerminal_no_step F next v b z'.2 x' hs')
  · have h₁ : z=dataLinkConfig F i d ⟨q,z.2⟩ := Prod.ext hz rfl
    have h₂ : z'=dataLinkConfig F i e ⟨q,z'.2⟩ := Prod.ext hz' rfl
    rw [h₁] at hs
    rw [h₂] at hs'
    cases hq : uniformExitResult? (F.compiled i) q with
    | none =>
      obtain ⟨a,ha,hx,hm⟩ := dataLinkInternal_cases F next i d w ⟨q,z.2⟩ x hq hs
      obtain ⟨b,hb,hx',hm'⟩ := dataLinkInternal_cases F next i e v ⟨q,z'.2⟩ x' hq hs'
      have hview : markerMask (HolzerObserve w (⟨q,z.2⟩ : HolzerConfig K (F.compiled i).states w.length)) =
          markerMask (HolzerObserve v (⟨q,z'.2⟩ : HolzerConfig K (F.compiled i).states v.length)) :=
        dataLinkMarkerView_congr w v z.2 z'.2 hlen hpos
      have hab : a=b := by
        apply Option.some.inj
        rw [←ha,←hb,hview]
      subst b
      have hpos' (j : Fin K) : (x.2 j).val=(x'.2 j).val := by
        apply Int.ofNat.inj
        calc Int.ofNat (x.2 j).val = Int.ofNat (z.2 j).val + HolzerOffset (a.2 j) := hm j
          _ = Int.ofNat (z'.2 j).val + HolzerOffset (a.2 j) := by rw [hpos j]
          _ = Int.ofNat (x'.2 j).val := (hm' j).symm
      have hmask : DataLinkMaskedStep F i w ⟨q,z.2⟩ ⟨a.1,x.2⟩ := by
        refine ⟨a,?_,rfl,hm⟩
        rw [←uniformMarkerView_markerMask]
        exact (uniformMaskedAction?_spec _ (uniformMaskedFragment_deterministic F i) _ _ _).mp ha
      have hmask' : DataLinkMaskedStep F i v ⟨q,z'.2⟩ ⟨a.1,x'.2⟩ := by
        refine ⟨a,?_,rfl,hm'⟩
        rw [←uniformMarkerView_markerMask]
        exact (uniformMaskedAction?_spec _ (uniformMaskedFragment_deterministic F i) _ _ _).mp hb
      exact ⟨hpos',Or.inr (Or.inr ⟨i,a.1,d,e,t,p,p',hx,hx',he,he',hpath.tail hmask,hpath'.tail hmask'⟩)⟩
    | some r =>
      have hr := uniformExitResult?_eq_some (F.compiled i) q r hq
      subst q
      have hex := (dataLinkFragmentExec_iff F i w p z.2 r).mp hpath
      have hex' := (dataLinkFragmentExec_iff F i v p' z'.2 r).mp hpath'
      have hx := (dataLinkExit_iff F next i r d w z.2 x).mp hs
      have hx' := (dataLinkExit_iff F next i r e v z'.2 x').mp hs'
      rw [hx,hx']
      refine ⟨hpos,?_⟩
      cases hn : next i r d (fun h => HolzerRead w (z.2 h)) with
      | inr b => exact Or.inl ⟨b,rfl⟩
      | inl first =>
        obtain ⟨j,u⟩ := first
        cases hn' : next i r e (fun h => HolzerRead v (z'.2 h)) with
        | inr b => exact Or.inr (Or.inl ⟨b,rfl⟩)
        | inl second =>
          obtain ⟨j',u'⟩ := second
          have hj := C.pairedCall w v t i d e p z.2 p' z'.2 r j j' u u'
            hlen he he' hex hex' hpos hn hn'
          subst j'
          exact Or.inr (Or.inr ⟨j,(F.compiled j).entry,u,u',t+C.advance i,z.2,z'.2,rfl,rfl,
            C.call _ _ _ _ _ _ _ _ _ he hex hn,C.call _ _ _ _ _ _ _ _ _ he' hex' hn',.refl,.refl⟩)

/-- A verified boundary contract supplies a paired invariant at every
real prefix time, including the final common step of an early halt. -/
theorem dataLinkPairInv_run (C : DataLinkBoundaryContract F next i0 d0)
    (w v : List Bool) (hlen : w.length=v.length) (t : ℕ)
    (z : BpConfiguration (DataLinkState F D) K w.length)
    (z' : BpConfiguration (DataLinkState F D) K v.length)
    (hz : dataLinkRun F next i0 d0 w t z) (hz' : dataLinkRun F next i0 d0 v t z') :
    dataLinkPairInv C w v z z' := by
  induction t generalizing z z' with
  | zero =>
    change z=(dataLinkEntry F i0 d0,headOrigin K w.length) at hz
    change z'=(dataLinkEntry F i0 d0,headOrigin K v.length) at hz'
    subst z
    subst z'
    exact ⟨fun _ => rfl,Or.inr (Or.inr ⟨i0,(F.compiled i0).entry,d0,d0,0,
      headOrigin K w.length,headOrigin K v.length,rfl,rfl,C.initial w,C.initial v,.refl,.refl⟩)⟩
  | succ t ih =>
    obtain ⟨x,hx,hs⟩ := hz
    obtain ⟨x',hx',hs'⟩ := hz'
    exact dataLinkPairInv_step C w v hlen (ih x x' hx hx') hs hs'

/-- Boundary-to-boundary source invariants and paired exit choices
suffice for defined-time agreement of the numbered physical machine. -/
theorem dataLinkMachine_definedTime [Fintype I] [Fintype D]
    (C : DataLinkBoundaryContract F next i0 d0) :
    HolzerP (HolzerUniformExecution (dataLinkMachine F next i0 d0)) := by
  intro w v hlen t c c' hc hc'
  obtain ⟨z,rfl⟩ := bpConfig_surjective c
  obtain ⟨z',rfl⟩ := bpConfig_surjective c'
  have hz := (dataLinkRun_numbered_iff F next i0 d0 w t z).mpr hc
  have hz' := (dataLinkRun_numbered_iff F next i0 d0 v t z').mpr hc'
  funext j
  exact (dataLinkPairInv_run C w v hlen t z z' hz hz').1 j

end

end Agafonov.Closing.Holzer3
