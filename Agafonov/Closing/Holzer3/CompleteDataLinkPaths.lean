module
public import Agafonov.Closing.Holzer3.CompleteDataLink
@[expose] public section

/-!
# Prefixes and return boundaries of data-aware fragments

Holzer (2002), Definition 1. Every partial fragment path lives in a
single masked transition graph. Its internal path is independent of
the carried data, and a normally returning fragment has no earlier
internal deadlock. These facts apply before any particular exit
scheduler or source-machine invariant is chosen.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {K : ℕ} {I ρ D : Type}

/-- Remove the length transport from the all-false reference tape. -/
def dataLinkUnrepPos {n : ℕ} (p : HeadPos K (List.replicate n false).length) : HeadPos K n :=
  fun i => ⟨(p i).val,by simpa using (p i).isLt⟩

/-- The reference length transport preserves every physical digit. -/
@[simp] theorem dataLinkUnrep_rep {n : ℕ} (p : HeadPos K n) :
    dataLinkUnrepPos (uniformReplicateHeadPos p)=p := by
  funext i
  exact Fin.ext rfl

/-- Transporting back to the replicated tape is inverse to removing
its length index. -/
@[simp] theorem dataLinkRep_unrep {n : ℕ} (p : HeadPos K (List.replicate n false).length) :
    uniformReplicateHeadPos (dataLinkUnrepPos p)=p := by
  funext i
  exact Fin.ext rfl

/-- Remove the replicated-word index from a whole fragment configuration. -/
def dataLinkUnrepConfig {q n : ℕ} (c : HolzerConfig K q (List.replicate n false).length) :
    HolzerConfig K q n := ⟨c.state,dataLinkUnrepPos c.pos⟩

/-- Configuration transport from the real length is injective. -/
@[simp] theorem dataLinkUnrepConfig_rep {q n : ℕ} (c : HolzerConfig K q n) :
    dataLinkUnrepConfig (uniformReplicateConfig c)=c := by
  cases c
  rfl

/-- Every configuration of the zero reference has an inverse transport. -/
@[simp] theorem dataLinkRepConfig_unrep {q n : ℕ} (c : HolzerConfig K q (List.replicate n false).length) :
    uniformReplicateConfig (dataLinkUnrepConfig c)=c := by
  cases c
  rfl

/-- The entire masked prefix relation is the reference fragment's
finite path relation at the transported length. -/
theorem dataLinkMaskedPath_iff_zero (F : UniformMaskedFragments K I ρ) (i : I) (w : List Bool)
    (c z : HolzerConfig K (F.compiled i).states w.length) :
    Relation.ReflTransGen (DataLinkMaskedStep F i w) c z ↔
      Relation.ReflTransGen (HeadLocal (F.compiled i).instr (List.replicate w.length false))
        (uniformReplicateConfig c) (uniformReplicateConfig z) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail a b _ hstep ih => exact ih.tail ((dataLinkMaskedStep_iff_zero F i w a b).mp hstep)
  · intro h
    have aux : ∀ a b : HolzerConfig K (F.compiled i).states (List.replicate w.length false).length,
        Relation.ReflTransGen (HeadLocal (F.compiled i).instr (List.replicate w.length false)) a b →
        Relation.ReflTransGen (DataLinkMaskedStep F i w) (dataLinkUnrepConfig a) (dataLinkUnrepConfig b) := by
      intro a b hp
      induction hp with
      | refl => exact .refl
      | @tail x y _ hs ih =>
        apply ih.tail
        apply (dataLinkMaskedStep_iff_zero F i w (dataLinkUnrepConfig x) (dataLinkUnrepConfig y)).mpr
        simpa only [dataLinkRepConfig_unrep] using hs
    simpa only [dataLinkUnrepConfig_rep] using aux _ _ h

/-- Lift a finite internal masked path without modifying its data register. -/
theorem dataLinkLiftMaskedPath (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool)
    (c z : HolzerConfig K (F.compiled i).states w.length)
    (h : Relation.ReflTransGen (DataLinkMaskedStep F i w) c z) :
    Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
      (dataLinkConfig F i d c) (dataLinkConfig F i d z) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ hs ih => exact ih.tail (dataLinkInternal_of_masked F next i d w x y hs)

/-- A masked path from the fragment entry to an identified exit is
exactly a successful structured-program return on the reference. -/
theorem dataLinkFragmentExec_iff (F : UniformMaskedFragments K I ρ) (i : I)
    (w : List Bool) (p q : HeadPos K w.length) (r : ρ) :
    Relation.ReflTransGen (DataLinkMaskedStep F i w)
      ⟨(F.compiled i).entry,p⟩ ⟨(F.compiled i).exit r,q⟩ ↔
    HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q) := by
  rw [dataLinkMaskedPath_iff_zero]
  exact (F.correct i).2.2.2 _ _ _ _

/-- A normally returning structured fragment lifts to an actual-input
path, using only masked internal steps until its return boundary. -/
theorem dataLinkFragmentPath (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool) (p q : HeadPos K w.length) (r : ρ)
    (h : HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q)) :
    Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
      (dataLinkEntry F i d,p) (dataLinkConfig F i d ⟨(F.compiled i).exit r,q⟩) :=
  dataLinkLiftMaskedPath F next i d w _ _ ((dataLinkFragmentExec_iff F i w p q r).mpr h)

/-- Following a completed fragment by its exit transition implements
exactly one data-aware scheduler event. -/
theorem dataLinkFragmentEvent (F : UniformMaskedFragments K I ρ)
    (next : I → ρ → D → HolzerView Bool K → (I × D) ⊕ Bool)
    (i : I) (d : D) (w : List Bool) (p q : HeadPos K w.length) (r : ρ)
    (h : HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q)) :
    Relation.ReflTransGen (HolzerGenStep w (dataLinkTable F next))
      (dataLinkEntry F i d,p)
      (dataLinkNextState F (next i r d (fun j => HolzerRead w (q j))),q) :=
  (dataLinkFragmentPath F next i d w p q r h).tail ((dataLinkExit_iff F next i r d w q _).mpr rfl)

/-- The masked local transition relation is single-valued. -/
theorem dataLinkMaskedStep_functional (F : UniformMaskedFragments K I ρ) (i : I)
    (w : List Bool) : ∀ c u v, DataLinkMaskedStep F i w c u → DataLinkMaskedStep F i w c v → u=v := by
  intro c u v hu hv
  obtain ⟨a,ha,hsu,hpu⟩ := hu
  obtain ⟨b,hb,hsv,hpv⟩ := hv
  have h := (uniformMaskedFragment_deterministic F i) _ _ _ _ ha hb
  subst b
  have hs := hsu.trans hsv.symm
  have hp : u.pos=v.pos := by
    funext j
    apply Fin.ext
    exact Int.ofNat.inj ((hpu j).trans (hpv j).symm)
  cases u with
  | mk us up =>
    cases v with
    | mk vs vp =>
      change us=vs at hs
      change up=vp at hp
      subst vs
      subst vp
      rfl

/-- A recognized return state has no internal masked successor. -/
theorem dataLinkMaskedExit_terminal (F : UniformMaskedFragments K I ρ) (i : I)
    (w : List Bool) (r : ρ) (p : HeadPos K w.length) :
    ∀ z, ¬ DataLinkMaskedStep F i w ⟨(F.compiled i).exit r,p⟩ z := by
  intro z h
  have he := dataLinkMaskedStep_no_exit F i w _ z h
  rw [show (⟨(F.compiled i).exit r,p⟩ : HolzerConfig K (F.compiled i).states w.length).state =
    (F.compiled i).exit r from rfl,uniformExitResult?_at_exit] at he
  cases he

private theorem dataLinkDetPath_step {S : Type} {R : S → S → Prop}
    (hd : ∀ x y z, R x y → R x z → y=z) {x y z : S}
    (hp : Relation.ReflTransGen R x z) (hz : ∀ v, ¬ R z v) (hxy : R x y) :
    Relation.ReflTransGen R y z := by
  revert hxy
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => intro h; exact False.elim (hz _ h)
  | @head a b hab hrest ih =>
    intro h
    have he := hd _ _ _ hab h
    subst b
    exact hrest

private theorem dataLinkDetPath_extend {S : Type} {R : S → S → Prop}
    (hd : ∀ x y z, R x y → R x z → y=z) {x y z : S}
    (hxy : Relation.ReflTransGen R x y) (hxz : Relation.ReflTransGen R x z)
    (hz : ∀ v, ¬ R z v) : Relation.ReflTransGen R y z := by
  revert hxz
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact id
  | @head a b hab hrest ih =>
    intro h
    exact ih (dataLinkDetPath_step hd h hz hab)

/-- Every internal prefix of a normally returning fragment extends
to its actual return boundary. Partial computations cannot get stuck
at a different internal row. -/
theorem dataLinkFragmentPrefixExtend (F : UniformMaskedFragments K I ρ) (i : I)
    (w : List Bool) (p q : HeadPos K w.length) (r : ρ)
    (z : HolzerConfig K (F.compiled i).states w.length)
    (hp : Relation.ReflTransGen (DataLinkMaskedStep F i w) ⟨(F.compiled i).entry,p⟩ z)
    (hr : HeadExec (List.replicate w.length false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos q)) :
    Relation.ReflTransGen (DataLinkMaskedStep F i w) z ⟨(F.compiled i).exit r,q⟩ :=
  dataLinkDetPath_extend (dataLinkMaskedStep_functional F i w) hp
    ((dataLinkFragmentExec_iff F i w p q r).mpr hr) (dataLinkMaskedExit_terminal F i w r q)

end

end Agafonov.Closing.Holzer3
