module
public import Agafonov.Holzer.UniformSchedulerTrace
public import Agafonov.Holzer.HolzerGenRouting
@[expose] public section

/-!
# Masked fragments with data-dependent exit routing

Holzer (2002), Definition 1 and Corollary 9. The finite data register
is invisible to the internal fragment table, but a fragment's exit
can select the next fragment using that data and the actual input
view. This distinction allows defined-time agreement without forcing
all computations to halt at the same time.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {K : ℕ} {I ρ D : Type}

/-- An active fragment state and its finite data, or a terminal verdict. -/
abbrev DataLinkState (F : UniformMaskedFragments K I ρ) (D : Type) :=
  ((Σ i : I, Fin (F.compiled i).states) × D) ⊕ Bool

/-- The active phase retains the entire local fragment control and data. -/
def dataLinkActive (F : UniformMaskedFragments K I ρ) (i : I)
    (q : Fin (F.compiled i).states) (d : D) : DataLinkState F D := .inl (⟨i,q⟩,d)

/-- Start of a fragment invocation. -/
def dataLinkEntry (F : UniformMaskedFragments K I ρ) (i : I) (d : D) : DataLinkState F D :=
  dataLinkActive F i (F.compiled i).entry d

/-- Interpret a continuation decision as a finite control state. -/
def dataLinkNextState (F : UniformMaskedFragments K I ρ) : (I × D) ⊕ Bool → DataLinkState F D
  | .inl (i,d) => dataLinkEntry F i d
  | .inr b => .inr b

/-- A compiled exit may inspect data and the actual view to choose its
next fragment or verdict. All internal rows use only the marker view. -/
def dataLinkAction (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool) :
    DataLinkState F D → HolzerView Bool K → Option (DataLinkState F D × BpMotion K)
  | .inr _,_ => none
  | .inl (⟨i,q⟩,d),v =>
    match uniformExitResult? (F.compiled i) q with
    | some r => some (dataLinkNextState F (next i r d v),fun _ => .stay)
    | none => (uniformMaskedAction? (F.compiled i).instr q (markerMask v)).map
        (fun a => (dataLinkActive F i a.1 d,a.2))

/-- The finite typed transition table contains at most one action per row. -/
def dataLinkTable (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool) :
    HolzerGenTable Bool (DataLinkState F D) K := fun s v => (dataLinkAction F next s v).toList

/-- Global determinism of the typed table. -/
theorem dataLinkTable_functional (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool) :
    HolzerGenFunctional (dataLinkTable F next) := by
  intro s v a b ha hb
  unfold dataLinkTable at ha hb
  cases h : dataLinkAction F next s v with
  | none => simp [h] at ha
  | some x =>
    have h₁ : a=x := by simpa [h] using ha
    have h₂ : b=x := by simpa [h] using hb
    exact h₁.trans h₂.symm

/-- The numbered machine accepts only its blocked true verdict. -/
def dataLinkMachine [Fintype I] [Fintype D] (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool) (i : I) (d : D) :
    HolzerMachine Bool K (Fintype.card (DataLinkState F D)) where
  start := bpCode _ (dataLinkEntry F i d)
  final := {bpCode _ (.inr true)}
  instruction := holzerGenInstruction (dataLinkTable F next)

/-- Numbering the finite data-aware table preserves determinism. -/
theorem dataLinkMachine_det [Fintype I] [Fintype D] (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool) (i : I) (d : D) :
    HolzerDeterministic (dataLinkMachine F next i d).instruction :=
  holzerGenInstruction_det _ (dataLinkTable_functional F next)

/-- A local fragment edge with its ordinary input letters masked. -/
def DataLinkMaskedStep (F : UniformMaskedFragments K I ρ) (i : I) (w : List Bool)
    (c z : HolzerConfig K (F.compiled i).states w.length) : Prop :=
  ∃ a, HolzerEnabled (F.compiled i).instr c.state (uniformMaskView (HolzerObserve w c)) a ∧
    z.state=a.1 ∧ ∀ h, Int.ofNat (z.pos h).val =
      Int.ofNat (c.pos h).val + HolzerOffset (a.2 h)

/-- The masked edge is precisely an actual compiled edge on the
constant-zero word of the same length. -/
theorem dataLinkMaskedStep_iff_zero (F : UniformMaskedFragments K I ρ) (i : I) (w : List Bool)
    (c z : HolzerConfig K (F.compiled i).states w.length) :
    DataLinkMaskedStep F i w c z ↔
      HeadLocal (F.compiled i).instr (List.replicate w.length false)
        (uniformReplicateConfig c) (uniformReplicateConfig z) := by
  unfold DataLinkMaskedStep HeadLocal HolzerLocalStep
  simp only [uniformMaskView_observe,uniformReplicateConfig]

/-- A masked local edge never starts from a compiled return label. -/
theorem dataLinkMaskedStep_no_exit (F : UniformMaskedFragments K I ρ) (i : I)
    (w : List Bool) (c z : HolzerConfig K (F.compiled i).states w.length)
    (h : DataLinkMaskedStep F i w c z) : uniformExitResult? (F.compiled i) c.state = none := by
  exact uniformExitResult?_none_of_local F i c.state z.state _ _
    ((dataLinkMaskedStep_iff_zero F i w c z).mp h)

/-- The typed configuration of an active fragment row. -/
def dataLinkConfig (F : UniformMaskedFragments K I ρ) (i : I) {n : ℕ}
    (d : D) (c : HolzerConfig K (F.compiled i).states n) : BpConfiguration (DataLinkState F D) K n :=
  (dataLinkActive F i c.state d,c.pos)

/-- The unique shape of every internal linked step: same fragment,
same data, and the selected legal masked transition. -/
theorem dataLinkInternal_cases (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool)
    (c : HolzerConfig K (F.compiled i).states w.length)
    (z : BpConfiguration (DataLinkState F D) K w.length)
    (hExit : uniformExitResult? (F.compiled i) c.state = none)
    (h : HolzerGenStep w (dataLinkTable F next) (dataLinkConfig F i d c) z) :
    ∃ a : HolzerAction K (F.compiled i).states,
      uniformMaskedAction? (F.compiled i).instr c.state (markerMask (HolzerObserve w c))=some a ∧
      z.1=dataLinkActive F i a.1 d ∧
      ∀ j, Int.ofNat (z.2 j).val = Int.ofNat (c.pos j).val + HolzerOffset (a.2 j) := by
  obtain ⟨mv,hm,hpos⟩ := h
  change (z.1,mv) ∈ (dataLinkAction F next (dataLinkActive F i c.state d) (HolzerObserve w c)).toList at hm
  simp only [dataLinkAction,dataLinkActive,hExit] at hm
  cases ha : uniformMaskedAction? (F.compiled i).instr c.state (markerMask (HolzerObserve w c)) with
  | none => simp [ha] at hm
  | some a =>
    have hp : (z.1,mv)=(dataLinkActive F i a.1 d,a.2) := by simpa [ha,dataLinkActive] using hm
    have hm' := congrArg Prod.snd hp
    change mv=a.2 at hm'
    subst mv
    refine ⟨a,?_,congrArg (fun z : DataLinkState F D × BpMotion K => z.1) hp,hpos⟩
    rfl

/-- Every internal masked local edge lifts to a linked edge with
unchanged data. No actual symbol is consulted for routing here. -/
theorem dataLinkInternal_of_masked (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool)
    (c z : HolzerConfig K (F.compiled i).states w.length)
    (h : DataLinkMaskedStep F i w c z) :
    HolzerGenStep w (dataLinkTable F next) (dataLinkConfig F i d c) (dataLinkConfig F i d z) := by
  have hExit := dataLinkMaskedStep_no_exit F i w c z h
  obtain ⟨a,ha,hs,hpos⟩ := h
  have hsel : uniformMaskedAction? (F.compiled i).instr c.state (markerMask (HolzerObserve w c))=some a := by
    apply (uniformMaskedAction?_spec _ (uniformMaskedFragment_deterministic F i) _ _ _).mpr
    rw [uniformMarkerView_markerMask]
    exact ha
  refine ⟨a.2,?_,hpos⟩
  change (dataLinkActive F i z.state d,a.2) ∈
    (dataLinkAction F next (dataLinkActive F i c.state d) (HolzerObserve w c)).toList
  simp [dataLinkAction,dataLinkActive,hExit,hsel,hs]

/-- Conversely, an internal linked edge is a masked local edge and
its data is unchanged. -/
theorem dataLinkInternal_to_masked (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool)
    (c : HolzerConfig K (F.compiled i).states w.length)
    (z : BpConfiguration (DataLinkState F D) K w.length)
    (hExit : uniformExitResult? (F.compiled i) c.state=none)
    (h : HolzerGenStep w (dataLinkTable F next) (dataLinkConfig F i d c) z) :
    ∃ r : HolzerConfig K (F.compiled i).states w.length,
      z=dataLinkConfig F i d r ∧ DataLinkMaskedStep F i w c r := by
  obtain ⟨a,ha,hstate,hpos⟩ := dataLinkInternal_cases F next i d w c z hExit h
  let r : HolzerConfig K (F.compiled i).states w.length := ⟨a.1,z.2⟩
  have hen : HolzerEnabled (F.compiled i).instr c.state (uniformMaskView (HolzerObserve w c)) a := by
    rw [←uniformMarkerView_markerMask]
    exact (uniformMaskedAction?_spec _ (uniformMaskedFragment_deterministic F i) _ _ _).mp ha
  exact ⟨r,Prod.ext hstate rfl,⟨a,hen,rfl,hpos⟩⟩

/-- A compiled fragment exit has a single stationary transition to
the data-dependent continuation or verdict. -/
theorem dataLinkExit_iff (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (r : ρ) (d : D) (w : List Bool) (p : HeadPos K w.length)
    (z : BpConfiguration (DataLinkState F D) K w.length) :
    HolzerGenStep w (dataLinkTable F next)
      (dataLinkConfig F i d ⟨(F.compiled i).exit r,p⟩) z ↔
      z=(dataLinkNextState F (next i r d (fun j => HolzerRead w (p j))),p) := by
  constructor
  · rintro ⟨mv,hm,hpos⟩
    change (z.1,mv) ∈ (dataLinkAction F next (dataLinkActive F i ((F.compiled i).exit r) d)
      (fun j => HolzerRead w (p j))).toList at hm
    have hpair : (z.1,mv)=(dataLinkNextState F (next i r d (fun j => HolzerRead w (p j))),fun _ => .stay) := by
      simpa [dataLinkAction,dataLinkActive,uniformExitResult?_at_exit] using hm
    have hs : z.1=dataLinkNextState F (next i r d (fun j => HolzerRead w (p j))) :=
      congrArg (fun a : DataLinkState F D × BpMotion K => a.1) hpair
    refine Prod.ext hs ?_
    have hmv := congrArg Prod.snd hpair
    change mv=fun _ => .stay at hmv
    subst mv
    funext j
    apply Fin.ext
    have hj := hpos j
    change Int.ofNat (z.2 j).val = Int.ofNat (p j).val+0 at hj
    exact Int.ofNat.inj (hj.trans (Int.add_zero _))
  · intro h
    subst z
    refine ⟨fun _ => .stay,?_,?_⟩
    · change (dataLinkNextState F (next i r d (fun j => HolzerRead w (p j))),fun _ => .stay) ∈
        (dataLinkAction F next (dataLinkActive F i ((F.compiled i).exit r) d)
          (fun j => HolzerRead w (p j))).toList
      simp [dataLinkAction,dataLinkActive,uniformExitResult?_at_exit]
    · intro j
      change Int.ofNat (p j).val = Int.ofNat (p j).val+0
      exact (Int.add_zero _).symm

/-- No action leaves an absorbed verdict. -/
theorem dataLinkTerminal_no_step (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (w : List Bool) (b : Bool) (p : HeadPos K w.length)
    (z : BpConfiguration (DataLinkState F D) K w.length) :
    ¬ HolzerGenStep w (dataLinkTable F next) (.inr b,p) z := by
  rintro ⟨mv,hm,_⟩
  change (z.1,mv) ∈ (none : Option (DataLinkState F D × BpMotion K)).toList at hm
  simp at hm

end

end Agafonov.Closing.Holzer3
