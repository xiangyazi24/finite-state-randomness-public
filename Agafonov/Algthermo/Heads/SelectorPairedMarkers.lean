module
public import Agafonov.Algthermo.Heads.SelectorMarkedParity
@[expose] public section

/-!
# Common physical rejoining markers for opposite-parity clocks

The paired free clock in *Selection-based multi-head Kamae–Weiss*
(§3.14.10) can choose uniform-duration alternatives from either
of its designated tag graphs. A fixed shared word works at all
paired entrances, with a nonzero relative-duration difference.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The designated macro vertices of the reached selector class. -/
abbrev SelectorMarkedVertex {A Q : Type} (S : Selector A Q) (D : Finset (Q × Bool)) (p : Bool) :=
  MarkedClassVertex D (selectorMarkedParity S p).keep

/-- The physical macro transitions consuming one designated
retained leader letter. -/
def selectorMarkedEdge {A Q : Type} {B : Type*} (S : Selector A Q) (f : A → B)
    (D : Finset (Q × Bool)) (p : Bool) : SelectorMarkedVertex S D p → B → SelectorMarkedVertex S D p → ℤ → Prop :=
  markedClassEdge (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D

/-- Opposite-parity clocks admit a common shared block word and a
fixed nonzero displacement increment in their paired rejoining paths. -/
theorem selectorPairedMarkers_exist {A Q : Type} {B : Type*} (S : Selector A Q) (f : A → B)
    (hf : Function.Surjective f) (C : Finset Q) (hC : ClosedLetterClass S.step C)
    (D : Finset (Q × Bool)) (hD : ClosedLetterClass (selectorParityLift S).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, S.keep t.1 = true ∧ t.2 = p)
    (z : Q) (hz : z ∈ C) (hk : S.keep z = true) (u v : List A)
    (hu : S.run z u = z) (hv : S.run z v = z)
    (hneq : (S.select z u).length*v.length ≠ (S.select z v).length*u.length) :
    ∃ tags : List B, tags ≠ [] ∧ ∃ d : ℤ, d ≠ 0 ∧
      ∀ s : SelectorMarkedVertex S D false, ∀ t : SelectorMarkedVertex S D true,
        ∃ q b e, MacroCostPath (macroPairedEdge (selectorMarkedEdge S f D false)
          (selectorMarkedEdge S f D true)) (s,t) tags q b ∧
          MacroCostPath (macroPairedEdge (selectorMarkedEdge S f D false)
          (selectorMarkedEdge S f D true)) (s,t) tags q e ∧ e-b = d := by
  let E := selectorMarkedEdge S f D false
  let F := selectorMarkedEdge S f D true
  have htotal (p : Bool) : ∀ s b, ∃ t d, selectorMarkedEdge S f D p s b t d :=
    markedClassEdge_total (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D hD hf
  have hconn (p : Bool) : ∀ s t, ∃ w b, MacroCostPath (selectorMarkedEdge S f D p) s w t b :=
    markedClassPath_connected (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D hD
  obtain ⟨p,t,w,b,d,hp,hq,hd⟩ := selectorMarkedParity_variable S f hf C hC D hD hproj hret z hz hk u v hu hv hneq
  cases p
  · obtain ⟨tags,ht,H⟩ := macroPaired_rejoining_of_source E F (htotal false) (htotal true)
      (hconn false) t w b d hp hq hd
    exact ⟨tags,ht,b-d,sub_ne_zero.mpr hd,H⟩
  · obtain ⟨tags,ht,H⟩ := macroPaired_rejoining_of_front E F (htotal false) (htotal true)
      (hconn true) t w b d hp hq hd
    exact ⟨tags,ht,d-b,sub_ne_zero.mpr hd.symm,H⟩

end Agafonov.Algthermo.Heads
