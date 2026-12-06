module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Pairwise.Basic
@[expose] public section

/-!
# Co-reachable paths in a complete macro automaton

In *Selection-based multi-head Kamae–Weiss* (§3.12.1), a pair
of paths reached from one state along the same class string can
return to the diagonal. The maximal nonmergeable set argument
uses the common starting state when adding an extra endpoint.
-/

namespace Agafonov.Algthermo.Heads

/-- Existence of a path between prescribed endpoints with a
specified word of edge labels. -/
def MacroPath {A Q : Type*} (edge : Q → A → Q → Prop) : Q → List A → Q → Prop
  | s, [], t => s = t
  | s, a::w, t => ∃ r, edge s a r ∧ MacroPath edge r w t

private theorem macroPath_append {A Q : Type*} (edge : Q → A → Q → Prop)
    {s t u : Q} {v w : List A} (hv : MacroPath edge s v t) (hw : MacroPath edge t w u) :
    MacroPath edge s (v++w) u := by
  induction v generalizing s with
  | nil => exact (show s = t from hv).symm ▸ hw
  | cons a v ih =>
      obtain ⟨r,hr,h⟩ := hv
      exact ⟨r,hr,ih h⟩

private theorem macroPath_total {A Q : Type*} (edge : Q → A → Q → Prop)
    (h : ∀ s a, ∃ t, edge s a t) (s : Q) (w : List A) : ∃ t, MacroPath edge s w t := by
  induction w generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons a w ih =>
      obtain ⟨r,hr⟩ := h s a
      obtain ⟨t,ht⟩ := ih r
      exact ⟨t,r,hr,ht⟩

private def macroMergeable {A Q : Type*} (edge : Q → A → Q → Prop) (p q : Q) : Prop :=
  ∃ w t, MacroPath edge p w t ∧ MacroPath edge q w t

private theorem macro_nonmergeable_advance {A Q : Type*} (edge : Q → A → Q → Prop)
    {p q p' q' : Q} {w : List A} (h : ¬ macroMergeable edge p q)
    (hp : MacroPath edge p w p') (hq : MacroPath edge q w q') : ¬ macroMergeable edge p' q' := by
  rintro ⟨v,t,hp',hq'⟩
  exact h ⟨w++v,t,macroPath_append edge hp hp',macroPath_append edge hq hq'⟩

private def macroSeparated {A Q : Type*} (edge : Q → A → Q → Prop) (S : Finset Q) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ macroMergeable edge p q

private theorem macroSeparated_image {A Q : Type*} [DecidableEq Q]
    (edge : Q → A → Q → Prop) (S : Finset Q) (hS : macroSeparated edge S)
    (w : List A) (f : S → Q) (hf : ∀ a : S, MacroPath edge a.val w (f a)) :
    macroSeparated edge (Finset.univ.image f) ∧ (Finset.univ.image f).card = S.card := by
  have hinj : Function.Injective f := by
    intro a b h
    by_contra! hne
    exact macro_nonmergeable_advance edge
      (hS a.val a.property b.val b.property (fun he => hne (Subtype.ext he))) (hf a) (hf b)
      ⟨[],f a,rfl,h.symm⟩
  refine ⟨?_,by rw [Finset.card_image_of_injective _ hinj]; simp⟩
  intro p hp q hq hne
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq
  have hab : a.val ≠ b.val := fun h => hne (congrArg f (Subtype.ext h))
  exact macro_nonmergeable_advance edge (hS _ a.property _ b.property hab) (hf a) (hf b)

private theorem macroPath_advance_with {A Q : Type*} [DecidableEq Q]
    (edge : Q → A → Q → Prop) (h : ∀ s a, ∃ t, edge s a t) (S : Finset Q)
    (p : S) (q : Q) (w : List A) (hw : MacroPath edge p.val w q) :
    ∃ f : S → Q, f p = q ∧ ∀ a : S, MacroPath edge a.val w (f a) := by
  choose f hf using fun a : S => macroPath_total edge h a.val w
  refine ⟨fun a => if a = p then q else f a,by simp,?_⟩
  intro a
  by_cases ha : a = p
  · subst a
    simpa using hw
  · simpa only [ite_eq_right ha] using hf a

/-- Two same-word paths from a common start in a complete
strongly connected finite labeled graph have mergeable endpoints. -/
theorem macroPath_merge_of_common_start {A Q : Type*} [Fintype Q]
    (edge : Q → A → Q → Prop) (hcomplete : ∀ s a, ∃ t, edge s a t)
    (hconnected : ∀ s t, ∃ w, MacroPath edge s w t)
    (s p q : Q) (w : List A) (hp : MacroPath edge s w p) (hq : MacroPath edge s w q) :
    ∃ v t, MacroPath edge p v t ∧ MacroPath edge q v t := by
  classical
  change macroMergeable edge p q
  by_contra hbad
  let sets : Finset (Finset Q) := Finset.univ.filter (macroSeparated edge)
  have hs : {s} ∈ sets := by simp [sets,macroSeparated]
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image sets Finset.card ⟨{s},hs⟩
  have hSsep := (Finset.mem_filter.mp hS).2
  have hSpos : 0 < S.card := by simpa using (hmax {s} hs)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hSpos
  obtain ⟨u,hu⟩ := hconnected a s
  obtain ⟨f,hfs,hf⟩ := macroPath_advance_with edge hcomplete S ⟨a,ha⟩ s u hu
  let T := Finset.univ.image f
  have ⟨hT,hcard⟩ : macroSeparated edge T ∧ T.card = S.card := macroSeparated_image edge S hSsep u f hf
  have hsT : s ∈ T := Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,hfs⟩
  let b : T := ⟨s,hsT⟩
  obtain ⟨g,hgp,hg⟩ := macroPath_advance_with edge hcomplete T b p w hp
  let U := Finset.univ.image g
  have ⟨hU,hcard'⟩ : macroSeparated edge U ∧ U.card = T.card := macroSeparated_image edge T hT w g hg
  have hneq (c : T) : ¬ macroMergeable edge (g c) q := by
    by_cases he : c = b
    · simpa only [he,hgp] using hbad
    · exact macro_nonmergeable_advance edge (hT c.val c.property s hsT
        (fun h => he (Subtype.ext h))) (hg c) hq
  have hqU : q ∉ U := by
    intro h
    obtain ⟨c,_,he⟩ := Finset.mem_image.mp h
    exact hneq c ⟨[],q,he,rfl⟩
  have hUq : insert q U ∈ sets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i hi j hj hij
    by_cases he : i = q
    · subst i
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hj).resolve_left hij.symm)
      rintro ⟨v,t,hl,hr⟩
      exact hneq c ⟨v,t,hr,hl⟩
    · have hi' := (Finset.mem_insert.mp hi).resolve_left he
      by_cases hj' : j = q
      · subst j
        obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hi'
        exact hneq c
      · exact hU i hi' j ((Finset.mem_insert.mp hj).resolve_left hj') hij
  have hle := hmax (insert q U) hUq
  rw [Finset.card_insert_of_notMem hqU,hcard',hcard] at hle
  omega

end Agafonov.Algthermo.Heads
