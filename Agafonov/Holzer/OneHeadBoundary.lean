module
public import Agafonov.Holzer.OneHeadGraph
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
@[expose] public section

/-!
# Finite boundary relations for one-head languages

Holzer (2002), Theorem 5(1). Compress the part of the marked tape
before a cut to its reachability relation on the two boundary
cells, the root, and the accepting sink. All suffix edges stay
in the remaining graph. Thus the finite relation determines the
left quotient of the recognized language, even when computations
cross the cut arbitrarily often.
-/

namespace Agafonov.Holzer

open Relation

private theorem headPath_mono {V : Type} {R S : V → V → Prop}
    (h : ∀ x y, R x y → S x y) {x y : V}
    (hr : ReflTransGen R x y) : ReflTransGen S x y := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (h _ _ hs)

/-- Replace arbitrary stretches of edges in the part being eliminated
by their reachability between interface vertices. The other edges
have both endpoints in the retained graph. -/
private theorem headPath_compress {V I : Type} (ι : I → V)
    (R T : V → V → Prop) (C : I → I → Prop)
    (hT : ∀ x y, T x y → ∃ a b, ι a = x ∧ ι b = y ∧ C a b)
    (hR : ∀ a b, ReflTransGen R (ι a) (ι b) → ReflTransGen C a b)
    (hC : ∀ a b, C a b → ReflTransGen (fun x y => R x y ∨ T x y) (ι a) (ι b))
    (a b : I) :
    ReflTransGen (fun x y => R x y ∨ T x y) (ι a) (ι b) ↔ ReflTransGen C a b := by
  constructor
  · intro h
    have haux (z : V) (hz : ReflTransGen (fun x y => R x y ∨ T x y) (ι a) z) :
        ∃ j, ReflTransGen C a j ∧ ReflTransGen R (ι j) z := by
      induction hz with
      | refl => exact ⟨a,ReflTransGen.refl,ReflTransGen.refl⟩
      | @tail x y _ he ih =>
          obtain ⟨j,hj,hjx⟩ := ih
          rcases he with hr | ht
          · exact ⟨j,hj,hjx.tail hr⟩
          · obtain ⟨i,l,hi,hl,hc⟩ := hT x y ht
            have hji : ReflTransGen R (ι j) (ι i) := by
              rw [hi]
              exact hjx
            refine ⟨l,(hj.trans (hR j i hji)).tail hc,?_⟩
            exact Eq.mp (congrArg (fun z => ReflTransGen R (ι l) z) hl) ReflTransGen.refl
    obtain ⟨j,hj,hjb⟩ := haux (ι b) h
    exact hj.trans (hR j b hjb)
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ he ih => exact ih.trans (hC _ _ he)

private def oneHeadPrefix {α : Type} (x : List α) : List (HolzerTapeSym α) :=
  .left :: x.map HolzerTapeSym.letter

private def oneHeadSuffix {α : Type} (y : List α) : List (HolzerTapeSym α) :=
  y.map HolzerTapeSym.letter ++ [.right]

private theorem oneHeadPrefix_len {α : Type} (x : List α) :
    (oneHeadPrefix x).length = x.length+1 := by
  simp [oneHeadPrefix]

private theorem oneHeadMarked_append {α : Type} (x y : List α) :
    oneHeadMarked (x++y) = oneHeadPrefix x ++ oneHeadSuffix y := by
  simp only [oneHeadMarked,oneHeadPrefix,oneHeadSuffix,List.map_append,
    List.cons_append,List.append_assoc]

private def oneHeadShift {q : ℕ} (n : ℕ) : OneHeadVertex q → OneHeadVertex q
  | .inl b => .inl b
  | .inr (p,s) => oneHeadCell (n+p) s

private theorem oneHeadShift_injective (q n : ℕ) :
    Function.Injective (oneHeadShift (q := q) n) := by
  intro u v h
  cases u with
  | inl a =>
      cases v with
      | inl b =>
          exact h
      | inr b =>
          rcases b with ⟨p,s⟩
          cases h
  | inr a =>
      rcases a with ⟨p,s⟩
      cases v with
      | inl b => cases h
      | inr b =>
          rcases b with ⟨r,t⟩
          have he : (n+p,s) = (n+r,t) := Sum.inr.inj h
          have hp : p = r := Nat.add_left_cancel (congrArg Prod.fst he)
          have hs : s = t := congrArg Prod.snd he
          subst r
          subst t
          rfl

private theorem oneHeadLocal_shift {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (n p : ℕ) (a : HolzerTapeSym α)
    (u v : OneHeadVertex q) (h : OneHeadLocal M p a u v) :
    OneHeadLocal M (n+p) a (oneHeadShift n u) (oneHeadShift n v) := by
  obtain ⟨s,rfl,he⟩ := h
  refine ⟨s,rfl,?_⟩
  rcases he with ⟨r,s',m,rfl,ha,hm⟩ | ⟨rfl,hf,hb⟩
  · refine Or.inl ⟨n+r,s',m,rfl,ha,?_⟩
    simp only [Int.ofNat_eq_natCast] at hm ⊢
    omega
  · exact Or.inr ⟨rfl,hf,hb⟩

private theorem oneHeadLocal_unshift {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (n p : ℕ) (hp : n+1 ≤ p)
    (a : HolzerTapeSym α) (u v : OneHeadVertex q) (h : OneHeadLocal M p a u v) :
    ∃ u' v', oneHeadShift n u' = u ∧ oneHeadShift n v' = v ∧
      OneHeadLocal M (p-n) a u' v' := by
  obtain ⟨s,rfl,he⟩ := h
  have hpos : n+(p-n) = p := by omega
  have hu : oneHeadShift n (oneHeadCell (p-n) s) = oneHeadCell p s := by
    change oneHeadCell (n+(p-n)) s = oneHeadCell p s
    rw [hpos]
  rcases he with ⟨r,s',m,rfl,ha,hm⟩ | ⟨rfl,hf,hb⟩
  · have hr : n ≤ r := by
      cases m <;> simp only [HolzerOffset, Int.ofNat_eq_natCast] at hm <;> omega
    have hval : n+(r-n) = r := by omega
    have hv : oneHeadShift n (oneHeadCell (r-n) s') = oneHeadCell r s' := by
      change oneHeadCell (n+(r-n)) s' = oneHeadCell r s'
      rw [hval]
    refine ⟨oneHeadCell (p-n) s,oneHeadCell (r-n) s',hu,hv,s,rfl,
      Or.inl ⟨r-n,s',m,rfl,ha,?_⟩⟩
    simp only [Int.ofNat_eq_natCast] at hm ⊢
    omega
  · exact ⟨oneHeadCell (p-n) s,oneHeadSink,hu,rfl,s,rfl,Or.inr ⟨rfl,hf,hb⟩⟩

private def OneHeadBound {q : ℕ} (L : ℕ) : OneHeadVertex q → Prop
  | .inl _ => True
  | .inr (p,_) => p ≤ L

private theorem oneHeadEdge_bound {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (xs : List (HolzerTapeSym α)) (hxs : 1 ≤ xs.length)
    (u v : OneHeadVertex q) (h : OneHeadEdges M xs u v) :
    OneHeadBound xs.length u ∧ OneHeadBound xs.length v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨p,a,ha,s,rfl,he⟩
  · exact ⟨trivial,hxs⟩
  · obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp ha
    refine ⟨hp.le,?_⟩
    rcases he with ⟨r,s',m,rfl,_,hm⟩ | ⟨rfl,_,_⟩
    · change r ≤ xs.length
      cases m <;> simp only [HolzerOffset, Int.ofNat_eq_natCast] at hm <;> omega
    · trivial

private theorem oneHeadBound_shift {q : ℕ} (n : ℕ) (u : OneHeadVertex q)
    (h : OneHeadBound (n+1) (oneHeadShift n u)) :
    OneHeadBound 1 u := by
  cases u with
  | inl b => trivial
  | inr z =>
      obtain ⟨p,s⟩ := z
      change n+p ≤ n+1 at h
      change p ≤ 1
      omega

/-- The suffix is read at coordinates one and above relative to the
last cell of the prefix. Its edges may return to coordinate zero. -/
private def OneHeadSuffixEdges {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (y : List α) (u v : OneHeadVertex q) : Prop :=
  ∃ p a, (oneHeadSuffix y)[p]? = some a ∧ OneHeadLocal M (p+1) a u v

private theorem oneHeadEdges_split {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (x y : List α) (u v : OneHeadVertex q) :
    OneHeadEdges M (oneHeadMarked (x++y)) u v ↔
      OneHeadEdges M (oneHeadPrefix x) u v ∨
        ∃ a b, oneHeadShift x.length a = u ∧ oneHeadShift x.length b = v ∧
          OneHeadSuffixEdges M y a b := by
  rw [oneHeadMarked_append]
  constructor
  · rintro (hroot | ⟨p,a,ha,hl⟩)
    · exact Or.inl (Or.inl hroot)
    · by_cases hp : p < (oneHeadPrefix x).length
      · have hpre : (oneHeadPrefix x)[p]? = some a := by
          rw [List.getElem?_append_left hp] at ha
          exact ha
        exact Or.inl (Or.inr ⟨p,a,hpre,hl⟩)
      · have hle : (oneHeadPrefix x).length ≤ p := by omega
        have hpos : x.length+1 ≤ p := by
          rw [oneHeadPrefix_len] at hle
          exact hle
        have hsym := ha
        rw [List.getElem?_append_right hle] at hsym
        obtain ⟨a',b',hu,hv,he⟩ := oneHeadLocal_unshift M x.length p hpos a u v hl
        refine Or.inr ⟨a',b',hu,hv,p-(oneHeadPrefix x).length,a,hsym,?_⟩
        have ht : p-(oneHeadPrefix x).length+1 = p-x.length := by
          rw [oneHeadPrefix_len]
          omega
        rw [ht]
        exact he
  · rintro (hpre | ⟨a,b,rfl,rfl,p,c,hs,hl⟩)
    · rcases hpre with hroot | ⟨p,a,ha,hl⟩
      · exact Or.inl hroot
      · obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp ha
        refine Or.inr ⟨p,a,?_,hl⟩
        rw [List.getElem?_append_left hp]
        exact ha
    · let L := (oneHeadPrefix x).length
      have ht : L+p = x.length+(p+1) := by
        dsimp [L]
        rw [oneHeadPrefix_len]
        omega
      refine Or.inr ⟨L+p,c,?_,?_⟩
      · have hle : L ≤ L+p := by omega
        change (oneHeadPrefix x ++ oneHeadSuffix y)[L+p]? = some c
        rw [List.getElem?_append_right (show (oneHeadPrefix x).length ≤ L+p from hle)]
        have he : L+p-(oneHeadPrefix x).length = p := by
          change L+p-L = p
          omega
        rw [he]
        exact hs
      · rw [ht]
        exact oneHeadLocal_shift M x.length (p+1) c a b hl

/-- The two cells adjacent to the cut and the two special vertices
constitute a finite interface. -/
private abbrev HeadInterface (q : ℕ) := Bool ⊕ (Fin 2 × Fin q)

private def headInterfaceVertex {q : ℕ} : HeadInterface q → OneHeadVertex q
  | .inl b => .inl b
  | .inr (p,s) => oneHeadCell p.val s

private theorem headInterface_exists {q : ℕ} (u : OneHeadVertex q)
    (hu : OneHeadBound 1 u) :
    ∃ a : HeadInterface q, headInterfaceVertex a = u := by
  cases u with
  | inl b => exact ⟨.inl b,rfl⟩
  | inr z =>
      obtain ⟨p,s⟩ := z
      change p ≤ 1 at hu
      exact ⟨.inr (⟨p,by omega⟩,s),rfl⟩

private abbrev HeadSummary (q : ℕ) := HeadInterface q → HeadInterface q → Bool

private noncomputable def headSummary {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (x : List α) : HeadSummary q := by
  classical
  exact fun a b => decide
    (ReflTransGen (OneHeadEdges M (oneHeadPrefix x))
      (oneHeadShift x.length (headInterfaceVertex a))
      (oneHeadShift x.length (headInterfaceVertex b)))

private theorem headSummary_true {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (x : List α) (a b : HeadInterface q) :
    headSummary M x a b = true ↔
      ReflTransGen (OneHeadEdges M (oneHeadPrefix x))
        (oneHeadShift x.length (headInterfaceVertex a))
        (oneHeadShift x.length (headInterfaceVertex b)) := by
  classical
  simp [headSummary]

private def HeadQuotientEdges {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (S : HeadSummary q) (y : List α)
    (u v : OneHeadVertex q) : Prop :=
  OneHeadSuffixEdges M y u v ∨
    ∃ a b, headInterfaceVertex a = u ∧ headInterfaceVertex b = v ∧ S a b = true

private theorem headSummary_compress_path {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (x y : List α) (u v : OneHeadVertex q)
    (h : ReflTransGen (OneHeadEdges M (oneHeadPrefix x))
      (oneHeadShift x.length u) (oneHeadShift x.length v)) :
    ReflTransGen (HeadQuotientEdges M (headSummary M x) y) u v := by
  classical
  by_cases he : u = v
  · subst v
    exact ReflTransGen.refl
  · have hne : oneHeadShift x.length u ≠ oneHeadShift x.length v :=
      fun hh => he (oneHeadShift_injective q x.length hh)
    obtain ⟨b,hb,_⟩ := h.cases_head.resolve_left hne
    obtain ⟨a,_,ha⟩ := h.cases_tail.resolve_left (fun hh => hne hh.symm)
    have hlen : 1 ≤ (oneHeadPrefix x).length := by
      rw [oneHeadPrefix_len]
      omega
    have hu := (oneHeadEdge_bound M (oneHeadPrefix x) hlen _ b hb).1
    have hv := (oneHeadEdge_bound M (oneHeadPrefix x) hlen a _ ha).2
    rw [oneHeadPrefix_len] at hu hv
    obtain ⟨i,hi⟩ := headInterface_exists u (oneHeadBound_shift x.length u hu)
    obtain ⟨j,hj⟩ := headInterface_exists v (oneHeadBound_shift x.length v hv)
    apply ReflTransGen.single
    right
    refine ⟨i,j,hi,hj,(headSummary_true M x i j).mpr ?_⟩
    rw [hi,hj]
    exact h

private theorem headQuotient_correct {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (x y : List α) :
    ReflTransGen (OneHeadEdges M (oneHeadMarked (x++y))) oneHeadRoot oneHeadSink ↔
      ReflTransGen (HeadQuotientEdges M (headSummary M x) y) oneHeadRoot oneHeadSink := by
  let R := OneHeadEdges M (oneHeadPrefix x)
  let T (u v : OneHeadVertex q) := ∃ a b,
    oneHeadShift x.length a = u ∧ oneHeadShift x.length b = v ∧
      OneHeadSuffixEdges M y a b
  let C := HeadQuotientEdges M (headSummary M x) y
  have hsplit (u v : OneHeadVertex q) :
      OneHeadEdges M (oneHeadMarked (x++y)) u v ↔ R u v ∨ T u v :=
    oneHeadEdges_split M x y u v
  have hcomp : ReflTransGen (fun u v => R u v ∨ T u v)
        (oneHeadShift x.length oneHeadRoot) (oneHeadShift x.length oneHeadSink) ↔
      ReflTransGen C oneHeadRoot oneHeadSink := by
    apply headPath_compress (oneHeadShift x.length) R T C
    · intro u v h
      obtain ⟨a,b,ha,hb,hs⟩ := h
      exact ⟨a,b,ha,hb,Or.inl hs⟩
    · intro u v h
      exact headSummary_compress_path M x y u v h
    · intro u v h
      rcases h with hs | ⟨a,b,ha,hb,he⟩
      · exact ReflTransGen.single (Or.inr ⟨u,v,rfl,rfl,hs⟩)
      · have hp := (headSummary_true M x a b).mp he
        rw [ha,hb] at hp
        exact headPath_mono (fun i j hij => Or.inl hij) hp
  constructor
  · intro h
    exact hcomp.mp (headPath_mono (fun i j hij => (hsplit i j).mp hij) h)
  · intro h
    exact headPath_mono (fun i j hij => (hsplit i j).mpr hij) (hcomp.mpr h)

/-- Every uniform nondeterministic two-way one-head language is regular.
The finite set of boundary relations bounds its set of left quotients. -/
theorem holzer_oneHead_regular {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) :
    Language.IsRegular (show Language α from HolzerUniformLanguage M) := by
  classical
  let L : Language α := HolzerUniformLanguage M
  let g : HeadSummary q → Language α :=
    fun S => {y | ReflTransGen (HeadQuotientEdges M S y) oneHeadRoot oneHeadSink}
  have hq (x : List α) : L.leftQuotient x = g (headSummary M x) := by
    apply Set.ext
    intro y
    change HolzerUniformAccepts M (x++y) ↔
      ReflTransGen (HeadQuotientEdges M (headSummary M x) y) oneHeadRoot oneHeadSink
    exact (oneHead_graph_accepts M (x++y)).trans (headQuotient_correct M x y)
  apply Language.IsRegular.of_finite_range_leftQuotient
  have hs : Set.range L.leftQuotient ⊆ Set.range g := by
    rintro A ⟨x,hx⟩
    exact ⟨headSummary M x,(hq x).symm.trans hx⟩
  exact (Set.finite_range g).subset hs

end Agafonov.Holzer
