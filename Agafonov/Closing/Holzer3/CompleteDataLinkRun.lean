module
public import Agafonov.Closing.Holzer3.CompleteDataLinkPaths
public import Agafonov.Holzer.LemmaTwelveSchedule
public import Agafonov.Holzer.HeadsTrackCore
@[expose] public section

/-!
# Same-time paired steps and numbered runs of data-aware fragments

Holzer (2002), Definition 1. Internal fragment rows preserve the
same-time physical agreement independently of the carried data.
Compiled return rows are stationary; only their continuation choice
needs an additional source-machine invariant.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {K : ℕ} {I ρ D : Type}

/-- Equal numerical positions on equal-length words give the same
marker observation, regardless of their actual letters. -/
theorem dataLinkMarkerView_congr (w v : List Bool) (p : HeadPos K w.length)
    (q : HeadPos K v.length) (hlen : w.length=v.length)
    (hp : ∀ j, (p j).val=(q j).val) :
    markerMask (fun j => HolzerRead w (p j))=markerMask (fun j => HolzerRead v (q j)) := by
  funext j
  change markerSymbol (HolzerRead w (p j)) = markerSymbol (HolzerRead v (q j))
  rw [marker_read_status,marker_read_status]
  have hd : markerDistance (p j)=markerDistance (q j) :=
    congrArg₂ Nat.sub (congrArg (fun n : ℕ => n+1) hlen) (hp j)
  exact congrArg₂ markerStatusAt hlen hd

/-- Two internal fragment steps preserve their common fragment
control and their equal numerical head tuple. The data values and
actual words may differ. -/
theorem dataLinkInternal_pair (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d e : D) (w v : List Bool)
    (c : HolzerConfig K (F.compiled i).states w.length)
    (c' : HolzerConfig K (F.compiled i).states v.length)
    (z : BpConfiguration (DataLinkState F D) K w.length)
    (z' : BpConfiguration (DataLinkState F D) K v.length)
    (hlen : w.length=v.length) (hstate : c.state=c'.state)
    (hp : ∀ j, (c.pos j).val=(c'.pos j).val)
    (hexit : uniformExitResult? (F.compiled i) c.state=none)
    (h : HolzerGenStep w (dataLinkTable F next) (dataLinkConfig F i d c) z)
    (h' : HolzerGenStep v (dataLinkTable F next) (dataLinkConfig F i e c') z') :
    ∃ s : Fin (F.compiled i).states,
      z.1=dataLinkActive F i s d ∧ z'.1=dataLinkActive F i s e ∧
      ∀ j, (z.2 j).val=(z'.2 j).val := by
  have he' : uniformExitResult? (F.compiled i) c'.state=none := by rw [←hstate]; exact hexit
  obtain ⟨a,ha,hs,hm⟩ := dataLinkInternal_cases F next i d w c z hexit h
  obtain ⟨b,hb,hs',hm'⟩ := dataLinkInternal_cases F next i e v c' z' he' h'
  have hview : markerMask (HolzerObserve w c)=markerMask (HolzerObserve v c') :=
    dataLinkMarkerView_congr w v c.pos c'.pos hlen hp
  have heq : a=b := by
    apply Option.some.inj
    rw [←ha,←hb,hstate,hview]
  subst b
  refine ⟨a.1,hs,hs',fun j => ?_⟩
  apply Int.ofNat.inj
  calc Int.ofNat (z.2 j).val = Int.ofNat (c.pos j).val + HolzerOffset (a.2 j) := hm j
    _ = Int.ofNat (c'.pos j).val + HolzerOffset (a.2 j) := by rw [hp j]
    _ = Int.ofNat (z'.2 j).val := (hm' j).symm

/-- At two compiled exit rows the next physical positions agree,
even when the continuation decisions differ or one returns a verdict. -/
theorem dataLinkExit_pair (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (r : ρ) (d e : D) (w v : List Bool) (p : HeadPos K w.length)
    (q : HeadPos K v.length)
    (z : BpConfiguration (DataLinkState F D) K w.length)
    (z' : BpConfiguration (DataLinkState F D) K v.length)
    (hp : ∀ j, (p j).val=(q j).val)
    (h : HolzerGenStep w (dataLinkTable F next)
      (dataLinkConfig F i d ⟨(F.compiled i).exit r,p⟩) z)
    (h' : HolzerGenStep v (dataLinkTable F next)
      (dataLinkConfig F i e ⟨(F.compiled i).exit r,q⟩) z') :
    ∀ j, (z.2 j).val=(z'.2 j).val := by
  have hz := (dataLinkExit_iff F next i r d w p z).mp h
  have hz' := (dataLinkExit_iff F next i r e v q z').mp h'
  rw [hz,hz']
  exact hp

/-- A timed typed prefix starts at a fragment entry with all heads
at the first cell. -/
def dataLinkRun (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool) : ℕ → BpConfiguration (DataLinkState F D) K w.length → Prop
  | 0,z => z=(dataLinkEntry F i d,headOrigin K w.length)
  | t+1,z => ∃ u, dataLinkRun F next i d w t u ∧ HolzerGenStep w (dataLinkTable F next) u z

/-- Every typed run is equivalent to the numbered Holzer run at the
same physical time; in particular terminal positions are included. -/
theorem dataLinkRun_numbered_iff [Fintype I] [Fintype D] (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool) (t : ℕ)
    (z : BpConfiguration (DataLinkState F D) K w.length) :
    dataLinkRun F next i d w t z ↔
      HolzerRun (HolzerUniformExecution (dataLinkMachine F next i d)) w t (bpConfig z) := by
  have hstep (u v : BpConfiguration (DataLinkState F D) K w.length) (t : ℕ) :
      HolzerGenStep w (dataLinkTable F next) u v ↔
        HolzerStep (HolzerUniformExecution (dataLinkMachine F next i d)) w t (bpConfig u) (bpConfig v) := by
    rw [Logspace.heads_uniform_step]
    exact holzerGenStep_instruction w _ u v
  induction t generalizing z with
  | zero =>
    change z=(dataLinkEntry F i d,headOrigin K w.length) ↔
      bpConfig z=bpConfig (dataLinkEntry F i d,headOrigin K w.length)
    exact ⟨congrArg bpConfig,fun h => bpConfig_injective h⟩
  | succ t ih =>
    constructor
    · rintro ⟨u,hu,he⟩
      exact ⟨bpConfig u,(ih u).mp hu,(hstep u z t).mp he⟩
    · rintro ⟨u,hu,he⟩
      obtain ⟨v,rfl⟩ := bpConfig_surjective u
      exact ⟨v,(ih v).mpr hu,(hstep v z t).mpr he⟩

/-- The union over timed typed prefixes is exactly finite typed path
reachability from the initial fragment entry. -/
theorem dataLinkRun_path_iff (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool)
    (z : BpConfiguration (DataLinkState F D) K w.length) :
    (∃ t, dataLinkRun F next i d w t z) ↔
      Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
        (dataLinkEntry F i d,headOrigin K w.length) z := by
  constructor
  · rintro ⟨t,ht⟩
    induction t generalizing z with
    | zero =>
      change z=(dataLinkEntry F i d,headOrigin K w.length) at ht
      subst z
      exact .refl
    | succ t ih =>
      obtain ⟨u,hu,hstep⟩ := ht
      exact (ih u hu).tail hstep
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail x y _ hs ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨t+1,x,ht,hs⟩

/-- The numbered machine accepts exactly when its true verdict is
reachable as a typed state; both verdicts are blocked. -/
theorem dataLinkMachine_accepts_iff [Fintype I] [Fintype D] (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool) :
    HolzerUniformAccepts (dataLinkMachine F next i d) w ↔
      ∃ p : HeadPos K w.length,
        Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
          (dataLinkEntry F i d,headOrigin K w.length) (.inr true,p) := by
  constructor
  · rintro ⟨t,c,⟨hr,_⟩,hf⟩
    have hc : c.state=bpCode (DataLinkState F D) (.inr true) := Finset.mem_singleton.mp hf
    have hcfg : c=bpConfig (.inr true,c.pos) := by
      cases c with
      | mk s pos =>
        change s=bpCode (DataLinkState F D) (.inr true) at hc
        subst s
        rfl
    rw [hcfg] at hr
    exact ⟨c.pos,(dataLinkRun_path_iff F next i d w _).mp
      ⟨t,(dataLinkRun_numbered_iff F next i d w t _).mpr hr⟩⟩
  · rintro ⟨p,hpath⟩
    obtain ⟨t,ht⟩ := (dataLinkRun_path_iff F next i d w _).mpr hpath
    refine ⟨t,bpConfig (.inr true,p),⟨(dataLinkRun_numbered_iff F next i d w t _).mp ht,?_⟩,?_⟩
    · intro c hc
      obtain ⟨z,rfl⟩ := bpConfig_surjective c
      have hl := (Logspace.heads_uniform_step (dataLinkMachine F next i d) w t _ _).mp hc
      exact dataLinkTerminal_no_step F next w true p z ((holzerGenStep_instruction w _ _ _).mpr hl)
    · change bpCode (DataLinkState F D) (.inr true) ∈ ({bpCode _ (.inr true)} : Finset _)
      exact Finset.mem_singleton_self _

end

end Agafonov.Closing.Holzer3
