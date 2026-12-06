module
public import Agafonov.Algthermo.Heads.MacroPathMerge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
@[expose] public section

/-!
# Uniform duration variation in a rigid macro graph

The fixed-parity comparison in *Selection-based multi-head
Kamae–Weiss* (§§3.12.1, 3.14.10) needs a deterministic
duration bound for same-word paths. An arbitrary fixed
common continuation for each co-reachable pair suffices.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

/-- A labeled macro path with its total integral duration. -/
def MacroCostPath {A Q : Type*} (edge : Q → A → Q → ℤ → Prop) :
    Q → List A → Q → ℤ → Prop
  | s, [], t, c => s = t ∧ c = 0
  | s, a::w, t, c => ∃ u b d, edge s a u b ∧ MacroCostPath edge u w t d ∧ c = b+d

private theorem macroCostPath_forget {A Q : Type*} (edge : Q → A → Q → ℤ → Prop)
    {s t : Q} {w : List A} {c : ℤ} (h : MacroCostPath edge s w t c) :
    MacroPath (fun p a q => ∃ b, edge p a q b) s w t := by
  induction w generalizing s c with
  | nil => exact h.1
  | cons a w ih =>
      obtain ⟨u,b,d,he,hp,_⟩ := h
      exact ⟨u,⟨b,he⟩,ih hp⟩

private theorem macroCostPath_exists {A Q : Type*} (edge : Q → A → Q → ℤ → Prop)
    {s t : Q} {w : List A} (h : MacroPath (fun p a q => ∃ b, edge p a q b) s w t) :
    ∃ c, MacroCostPath edge s w t c := by
  induction w generalizing s with
  | nil => exact ⟨0,h,rfl⟩
  | cons a w ih =>
      obtain ⟨u,⟨b,he⟩,hp⟩ := h
      obtain ⟨d,hd⟩ := ih hp
      exact ⟨b+d,u,b,d,he,hd,rfl⟩

private theorem macroCostPath_append {A Q : Type*} (edge : Q → A → Q → ℤ → Prop)
    {s t u : Q} {v w : List A} {b d : ℤ}
    (hv : MacroCostPath edge s v t b) (hw : MacroCostPath edge t w u d) :
    MacroCostPath edge s (v++w) u (b+d) := by
  induction v generalizing s b with
  | nil =>
      obtain ⟨rfl,rfl⟩ := hv
      simpa only [List.nil_append,zero_add] using hw
  | cons a v ih =>
      obtain ⟨p,e,f,hp,hf,rfl⟩ := hv
      exact ⟨p,e,f+d,hp,ih hf,add_assoc _ _ _⟩

/-- Every word has a path in a label-complete macro graph. -/
theorem macroCostPath_total {A Q : Type*} (edge : Q → A → Q → ℤ → Prop)
    (h : ∀ s a, ∃ t b, edge s a t b) (s : Q) (w : List A) : ∃ t b, MacroCostPath edge s w t b := by
  induction w generalizing s with
  | nil => exact ⟨s,0,rfl,rfl⟩
  | cons a w ih =>
      obtain ⟨t,b,h₁⟩ := h s a
      obtain ⟨u,d,h₂⟩ := ih t
      exact ⟨u,b+d,t,b,d,h₁,h₂,rfl⟩

/-- One common label word carries a pair of rejoining paths
from every entrance, with the same nonzero duration difference
as a prescribed return pair. The common word may be used to
find activations in the independent shared stream. -/
theorem macroCostPath_common_rejoining {A Q : Type*} [Fintype Q]
    (edge : Q → A → Q → ℤ → Prop) (hcomplete : ∀ s a, ∃ t b, edge s a t b)
    (hconnected : ∀ s t, ∃ w b, MacroCostPath edge s w t b)
    (t : Q) (tag : List A) (b d : ℤ) (h₁ : MacroCostPath edge t tag t b)
    (h₂ : MacroCostPath edge t tag t d) (hne : b ≠ d) :
    ∃ w : List A, w ≠ [] ∧ ∀ s : Q, ∃ u e f,
      MacroCostPath edge s w u e ∧ MacroCostPath edge s w u f ∧ f-e = d-b := by
  classical
  let good (w : List A) (s : Q) := ∃ u e f,
    MacroCostPath edge s w u e ∧ MacroCostPath edge s w u f ∧ f-e = d-b
  have hext (w v : List A) (s : Q) (h : good w s) : good (w++v) s := by
    obtain ⟨u,e,f,h₁,h₂,hd⟩ := h
    obtain ⟨z,c,hv⟩ := macroCostPath_total edge hcomplete u v
    exact ⟨z,e+c,f+c,macroCostPath_append edge h₁ hv,macroCostPath_append edge h₂ hv,by omega⟩
  have hbuild (S : Finset Q) : ∃ w : List A, ∀ s ∈ S, good w s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert s S hs ih =>
        obtain ⟨w,hw⟩ := ih
        obtain ⟨r,g,hg⟩ := macroCostPath_total edge hcomplete s w
        obtain ⟨v,c,hv⟩ := hconnected r t
        refine ⟨w++(v++tag),?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl|hp
        · exact ⟨t,g+(c+b),g+(c+d),
            macroCostPath_append edge hg (macroCostPath_append edge hv h₁),
            macroCostPath_append edge hg (macroCostPath_append edge hv h₂),by omega⟩
        · exact hext w (v++tag) p (hw p hp)
  obtain ⟨w,hw⟩ := hbuild Finset.univ
  refine ⟨w,?_,fun s => hw s (Finset.mem_univ s)⟩
  rintro rfl
  obtain ⟨u,e,f,hp,hq,he⟩ := hw t (Finset.mem_univ t)
  have he₀ : e = 0 := hp.2
  have hf₀ : f = 0 := hq.2
  exact hne (by omega)

/-- The two paths in a paired macro graph read the same tag.
Their combined cost is front duration minus source duration. -/
def macroPairedEdge {A S F : Type*} (source : S → A → S → ℤ → Prop)
    (front : F → A → F → ℤ → Prop) (p : S × F) (a : A) (q : S × F) (d : ℤ) : Prop :=
  ∃ u v, source p.1 a q.1 u ∧ front p.2 a q.2 v ∧ d = v-u

/-- Pairing paths on a common label word subtracts the source duration from the front duration. -/
theorem macroCostPath_pair {A S F : Type*} (source : S → A → S → ℤ → Prop)
    (front : F → A → F → ℤ → Prop) {s s' : S} {f f' : F} {w : List A} {u v : ℤ}
    (hs : MacroCostPath source s w s' u) (hf : MacroCostPath front f w f' v) :
    MacroCostPath (macroPairedEdge source front) (s,f) w (s',f') (v-u) := by
  induction w generalizing s f u v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hs
    obtain ⟨rfl,rfl⟩ := hf
    exact ⟨rfl,by simp⟩
  | cons a w ih =>
    obtain ⟨p,b,c,hp,hs',rfl⟩ := hs
    obtain ⟨q,d,e,hq,hf',rfl⟩ := hf
    exact ⟨(p,q),d-b,e-c,⟨b,d,hp,hq,rfl⟩,ih hs' hf',by omega⟩

/-- A variable source macro graph gives a fixed shared tag
word with rejoining duration alternatives in the paired graph.
Only the front graph's ability to read every tag is required. -/
theorem macroPaired_rejoining_of_source {A S F : Type*} [Fintype S]
    (source : S → A → S → ℤ → Prop) (front : F → A → F → ℤ → Prop)
    (hS : ∀ s a, ∃ t b, source s a t b) (hF : ∀ s a, ∃ t b, front s a t b)
    (hconn : ∀ s t, ∃ w b, MacroCostPath source s w t b)
    (t : S) (tag : List A) (b d : ℤ) (h₁ : MacroCostPath source t tag t b)
    (h₂ : MacroCostPath source t tag t d) (hne : b ≠ d) :
    ∃ w : List A, w ≠ [] ∧ ∀ s : S, ∀ f : F, ∃ q c e,
      MacroCostPath (macroPairedEdge source front) (s,f) w q c ∧
      MacroCostPath (macroPairedEdge source front) (s,f) w q e ∧ e-c = b-d := by
  obtain ⟨w,hw,H⟩ := macroCostPath_common_rejoining source hS hconn t tag b d h₁ h₂ hne
  refine ⟨w,hw,?_⟩
  intro s f
  obtain ⟨u,g,h,hg,hh,he⟩ := H s
  obtain ⟨v,i,hi⟩ := macroCostPath_total front hF f w
  exact ⟨(u,v),i-g,i-h,macroCostPath_pair source front hg hi,macroCostPath_pair source front hh hi,by omega⟩

/-- A variable front macro graph gives rejoining relative-duration
alternatives from every source/front entrance. -/
theorem macroPaired_rejoining_of_front {A S F : Type*} [Fintype F]
    (source : S → A → S → ℤ → Prop) (front : F → A → F → ℤ → Prop)
    (hS : ∀ s a, ∃ t b, source s a t b) (hF : ∀ s a, ∃ t b, front s a t b)
    (hconn : ∀ s t, ∃ w b, MacroCostPath front s w t b)
    (t : F) (tag : List A) (b d : ℤ) (h₁ : MacroCostPath front t tag t b)
    (h₂ : MacroCostPath front t tag t d) (hne : b ≠ d) :
    ∃ w : List A, w ≠ [] ∧ ∀ s : S, ∀ f : F, ∃ q c e,
      MacroCostPath (macroPairedEdge source front) (s,f) w q c ∧
      MacroCostPath (macroPairedEdge source front) (s,f) w q e ∧ e-c = d-b := by
  obtain ⟨w,hw,H⟩ := macroCostPath_common_rejoining front hF hconn t tag b d h₁ h₂ hne
  refine ⟨w,hw,?_⟩
  intro s f
  obtain ⟨u,g,h,hg,hh,he⟩ := H f
  obtain ⟨v,i,hi⟩ := macroCostPath_total source hS s w
  exact ⟨(v,u),g-i,h-i,macroCostPath_pair source front hi hg,macroCostPath_pair source front hi hh,by omega⟩

/-- Every paired macro history projects to two paths carrying its shared
word, with the paired relative duration equal to their duration difference. -/
theorem macroPairedPath_project {A S F : Type*} (source : S → A → S → ℤ → Prop)
    (front : F → A → F → ℤ → Prop) (p q : S × F) (w : List A) (d : ℤ)
    (h : MacroCostPath (macroPairedEdge source front) p w q d) :
    ∃ a b : ℤ, MacroCostPath source p.1 w q.1 a ∧ MacroCostPath front p.2 w q.2 b ∧ d = b-a := by
  induction w generalizing p d with
  | nil =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨0,0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by simp⟩
  | cons c w ih =>
      obtain ⟨r,e,f,hedge,hpath,rfl⟩ := h
      obtain ⟨a,b,ha,hb,rfl⟩ := hedge
      obtain ⟨g,k,hg,hk,rfl⟩ := ih r f hpath
      exact ⟨a+g,b+k,⟨r.1,a,g,ha,hg,rfl⟩,⟨r.2,b,k,hb,hk,rfl⟩,by omega⟩

/-- Equality of durations for same-word closed paths forces a
uniform bound for all same-start paths spelling the same word
in a complete strongly connected finite macro graph. -/
theorem macroCostPath_duration_bound {A Q : Type*} [Fintype Q] (edge : Q → A → Q → ℤ → Prop)
    (hcomplete : ∀ s a, ∃ t b, edge s a t b)
    (hconnected : ∀ s t, ∃ w b, MacroCostPath edge s w t b)
    (hrigid : ∀ s w b d, MacroCostPath edge s w s b → MacroCostPath edge s w s d → b = d) :
    ∃ B : ℕ, ∀ s p q w b d, MacroCostPath edge s w p b → MacroCostPath edge s w q d →
      Int.natAbs (b-d) ≤ B := by
  let step (s : Q) (a : A) (t : Q) := ∃ b, edge s a t b
  have hm (p q : Q) : ∃ C : ℕ,
      (∃ w z, MacroPath step p w z ∧ MacroPath step q w z) →
      ∃ w z b d, MacroCostPath edge p w z b ∧ MacroCostPath edge q w z d ∧ Int.natAbs (d-b) ≤ C := by
    by_cases hx : ∃ w z, MacroPath step p w z ∧ MacroPath step q w z
    · obtain ⟨v,z,hp,hq⟩ := hx
      obtain ⟨b,hb⟩ := macroCostPath_exists edge hp
      obtain ⟨d,hd⟩ := macroCostPath_exists edge hq
      exact ⟨Int.natAbs (d-b),fun _ => ⟨v,z,b,d,hb,hd,le_rfl⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose C hC using hm
  let B := ∑ p : Q × Q, C p.1 p.2
  refine ⟨B,?_⟩
  intro s p q w b d hp hq
  have he := macroPath_merge_of_common_start step hcomplete
    (fun x y => by
      obtain ⟨u,_,hu⟩ := hconnected x y
      exact ⟨u,macroCostPath_forget edge hu⟩) s p q w
    (macroCostPath_forget edge hp) (macroCostPath_forget edge hq)
  obtain ⟨v,z,e,f,he',hf',hcost⟩ := hC p q he
  obtain ⟨u,g,hu⟩ := hconnected z s
  have H := hrigid s ((w++v)++u) ((b+e)+g) ((d+f)+g)
    (macroCostPath_append edge (macroCostPath_append edge hp he') hu)
    (macroCostPath_append edge (macroCostPath_append edge hq hf') hu)
  rw [show b-d = f-e by omega]
  exact hcost.trans (Finset.single_le_sum (s := (Finset.univ : Finset (Q × Q)))
    (f := fun v => C v.1 v.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p,q)))

end
end Agafonov.Algthermo.Heads
