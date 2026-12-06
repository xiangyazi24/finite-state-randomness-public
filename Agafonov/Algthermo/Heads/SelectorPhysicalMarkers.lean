module
public import Agafonov.Algthermo.Heads.SelectorClockMacroBlock
public import Agafonov.Algthermo.Heads.PairedMacroAtoms
@[expose] public section

/-!
# Bounded root support for the paired selector's physical markers

The local atom estimate of *Selection-based multi-head Kamae–Weiss*
(§3.14.10) uses a fixed finite alphabet of primitive root bits.
Only the finitely many chosen rejoining histories need to be
covered by that alphabet. Other roots may be arbitrary overflow
inputs, and the marker alternatives still have the same exits.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The two marked entrances of the opposite-parity physical clock. -/
abbrev SelectorClockPair {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) := SelectorClockVertex R D false × SelectorClockVertex R D true

/-- One pair of compatible complete physical histories from a
fixed marked entrance to a fixed marked exit. -/
structure SelectorClockHistory {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (B : ℕ) (s t : SelectorClockPair R D) where
  /-- Physical source history. -/
  source : List (Fin 2 × Fin 2)
  /-- Physical front history. -/
  front : List (Fin 2 × Fin 2)
  /-- Both histories use this joint root assignment. -/
  roots : SelectorPairedRoots → Fin 2
  /-- The source word is realized on the joint roots. -/
  sourceRealizes : selectorPairedWord R s.1.val.val.1 false roots source.length = source
  /-- The front word is realized on the joint roots. -/
  frontRealizes : selectorPairedWord R s.2.val.val.1 true roots front.length = front
  /-- The source returns to its prescribed marked vertex. -/
  sourceExit : source.foldl (selectorMarkedParity (selectorFreeControl R) false).step
    (s.1.val.val.1,false) = t.1.val.val
  /-- The front returns to its prescribed marked vertex. -/
  frontExit : front.foldl (selectorMarkedParity (selectorFreeControl R) true).step
    (s.2.val.val.1,true) = t.2.val.val
  /-- The source uses the specified number of shared reads. -/
  sourceTags : (selectorSharedWord R s.1.val.val.1 false source).length = B
  /-- The front uses the specified number of shared reads. -/
  frontTags : (selectorSharedWord R s.2.val.val.1 true front).length = B

/-- The relative physical duration carried by a complete pair. -/
def selectorClockHistoryDuration {q : ℕ} {R : SelectionRule 2 1 (Fin q)}
    {D : Finset ((Fin q × Fin 2) × Bool)} {B : ℕ} {s t : SelectorClockPair R D}
    (m : SelectorClockHistory R D B s t) : ℤ := (m.front.length : ℤ)-m.source.length

/-- All roots queried by the prescribed paired history form a finite set. -/
def selectorClockHistorySupport {q : ℕ} {R : SelectionRule 2 1 (Fin q)}
    {D : Finset ((Fin q × Fin 2) × Bool)} {B : ℕ} {s t : SelectorClockPair R D}
    (m : SelectorClockHistory R D B s t) : Finset SelectorPairedRoots :=
  (Finset.univ.image (selectorPairedHistoryQueries R s.1.val.val.1 false m.source)) ∪
    (Finset.univ.image (selectorPairedHistoryQueries R s.2.val.val.1 true m.front))

/-- Every paired macro path is realized by compatible physical histories
whose common root assignment and relative duration are explicit. -/
theorem selectorClockHistory_of_macro {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (s t : SelectorClockPair R D)
    (tags : List (Fin 2)) (d : ℤ)
    (h : MacroCostPath (macroPairedEdge (selectorMarkedEdge (selectorFreeControl R) Prod.fst D false)
      (selectorMarkedEdge (selectorFreeControl R) Prod.fst D true)) s tags t d) :
    ∃ m : SelectorClockHistory R D tags.length s t, selectorClockHistoryDuration m = d := by
  let E := selectorMarkedEdge (selectorFreeControl R) Prod.fst D false
  let F := selectorMarkedEdge (selectorFreeControl R) Prod.fst D true
  obtain ⟨a,b,ha,hb,hd⟩ := macroPairedPath_project E F s t tags d h
  obtain ⟨u,hu,hutag,hulen⟩ := markedClassPath_realize _ _ Prod.fst D s.1 t.1 tags a ha
  obtain ⟨v,hv,hvtag, hvlen⟩ := markedClassPath_realize _ _ Prod.fst D s.2 t.2 tags b hb
  have hs : (s.1.val.val.1,false) = s.1.val.val := Prod.ext rfl (selectorClockVertex_parity R D false s.1).symm
  have ht : (s.2.val.val.1,true) = s.2.val.val := Prod.ext rfl (selectorClockVertex_parity R D true s.2).symm
  have hU : selectorSharedWord R s.1.val.val.1 false u = tags := by
    unfold selectorSharedWord
    rwa [hs]
  have hV : selectorSharedWord R s.2.val.val.1 true v = tags := by
    unfold selectorSharedWord
    rwa [ht]
  obtain ⟨x,hx,hy⟩ := selectorPairedHistory_realize R s.1.val.val.1 s.2.val.val.1 u v (hU.trans hV.symm)
  refine ⟨⟨u,v,x,hx,hy,by rwa [hs],by rwa [ht],congrArg List.length hU,congrArg List.length hV⟩,?_⟩
  change (v.length : ℤ)-u.length = d
  rw [hulen,hvlen,hd]

/-- A fixed finite alphabet assignment with arbitrary values outside
it realizes the whole physical marker whenever its query support is covered. -/
def selectorMarkerPatch (Q : Finset SelectorPairedRoots) (a : Q → Fin 2)
    (outside : SelectorPairedRoots → Fin 2) (i : SelectorPairedRoots) : Fin 2 :=
  if h : i ∈ Q then a ⟨i,h⟩ else outside i

/-- The capped transition of both physical clocks and their duration difference. -/
def selectorPairedBlock {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H : ℕ) (x : SelectorPairedRoots → Fin 2) : SelectorClockPair R D × ℤ :=
  let a := selectorClockBlock R D hD false s.1 B H x
  let b := selectorClockBlock R D hD true s.2 B H x
  ((a.1,b.1),(b.2 : ℤ)-a.2)

/-- Once a physical marker's queries are included in the finite alphabet,
its capped block has the specified state and relative duration for every
possible outside input. -/
theorem selectorPairedBlock_of_marker {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s t : SelectorClockPair R D) (B H : ℕ) (m : SelectorClockHistory R D B s t)
    (Q : Finset SelectorPairedRoots) (hQ : selectorClockHistorySupport m ⊆ Q)
    (hsource : m.source.length ≤ H) (hfront : m.front.length ≤ H)
    (outside : SelectorPairedRoots → Fin 2) :
    selectorPairedBlock R D hD s B H (selectorMarkerPatch Q (fun i => m.roots i.val) outside) =
      (t,selectorClockHistoryDuration m) := by
  let x := selectorMarkerPatch Q (fun i => m.roots i.val) outside
  have hu : selectorPairedWord R s.1.val.val.1 false x m.source.length = m.source := by
    apply (selectorPairedHistory_iff R s.1.val.val.1 false m.source x).mpr
    have h := (selectorPairedHistory_iff R s.1.val.val.1 false m.source m.roots).mp m.sourceRealizes
    intro i
    have hi : selectorPairedHistoryQueries R s.1.val.val.1 false m.source i ∈ Q := hQ
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simpa only [x,selectorMarkerPatch,dite_eq_left hi] using h i
  have hv : selectorPairedWord R s.2.val.val.1 true x m.front.length = m.front := by
    apply (selectorPairedHistory_iff R s.2.val.val.1 true m.front x).mpr
    have h := (selectorPairedHistory_iff R s.2.val.val.1 true m.front m.roots).mp m.frontRealizes
    intro i
    have hi : selectorPairedHistoryQueries R s.2.val.val.1 true m.front i ∈ Q := hQ
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simpa only [x,selectorMarkerPatch,dite_eq_left hi] using h i
  unfold selectorPairedBlock
  rw [selectorClockBlock_of_word R D hD false s.1 t.1 B H x m.source hsource hu m.sourceExit m.sourceTags,
    selectorClockBlock_of_word R D hD true s.2 t.2 B H x m.front hfront hv m.frontExit m.frontTags]
  rfl

/-- All paired entrances have rejoining markers of one common tag
count, with one fixed finite primitive alphabet and nonzero duration
increment. Both alternatives ignore every outside root. -/
theorem selectorPairedBlock_finite_markers {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (u v : List (Fin 2 × Fin 2))
    (hu : u.foldl (freeSelectorStep R) z = z) (hv : v.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z u*v.length ≠ selectorFreeCount R z v*u.length) :
    ∃ B : ℕ, 0 < B ∧ ∃ H₀ : ℕ, ∃ Q : Finset SelectorPairedRoots, ∃ d : ℤ, d ≠ 0 ∧
      ∃ lo hi : SelectorClockPair R D → (Q → Fin 2), ∀ s, lo s ≠ hi s ∧
        ∀ H ≥ H₀, ∀ outside : SelectorPairedRoots → Fin 2,
          let a := selectorPairedBlock R D hD s B H (selectorMarkerPatch Q (lo s) outside)
          let b := selectorPairedBlock R D hD s B H (selectorMarkerPatch Q (hi s) outside)
          a.1 = b.1 ∧ b.2-a.2 = d := by
  let S := selectorFreeControl R
  have hrun (p : Fin q × Fin 2) (w : List (Fin 2 × Fin 2)) : S.run p w = w.foldl (freeSelectorStep R) p := by
    induction w generalizing p with
    | nil => rfl
    | cons a w ih => exact ih (freeSelectorStep R p a)
  have hproj' : @Finset.image ((Fin q × Fin 2) × Bool) (Fin q × Fin 2)
      (fun a b => Classical.propDecidable (a = b)) Prod.fst D = C := by
    rw [← hproj]
    ext u
    simp only [Finset.mem_image]
  obtain ⟨tags,htags,d,hd,H⟩ := selectorPairedMarkers_exist S Prod.fst (fun b => ⟨(b,0),rfl⟩)
    C hC D hD hproj' hret z hz hk u v ((hrun z u).trans hu) ((hrun z v).trans hv) hneq
  let B := tags.length
  have hex (s : SelectorClockPair R D) : ∃ t : SelectorClockPair R D,
      ∃ a b : SelectorClockHistory R D B s t,
      selectorClockHistoryDuration b-selectorClockHistoryDuration a = d := by
    obtain ⟨t,c,e,hc,he,hcost⟩ := H s.1 s.2
    obtain ⟨a,ha⟩ := selectorClockHistory_of_macro R D s t tags c hc
    obtain ⟨b,hb⟩ := selectorClockHistory_of_macro R D s t tags e he
    exact ⟨t,a,b,by rw [ha,hb,hcost]⟩
  choose exit left right hdiff using hex
  let size (s : SelectorClockPair R D) := (left s).source.length+(left s).front.length+
    (right s).source.length+(right s).front.length
  let H₀ := ∑ s : SelectorClockPair R D, size s
  let Q := (Finset.univ : Finset (SelectorClockPair R D)).biUnion (fun s =>
    selectorClockHistorySupport (left s) ∪ selectorClockHistorySupport (right s))
  let lo (s : SelectorClockPair R D) (i : Q) := (left s).roots i.val
  let hi (s : SelectorClockPair R D) (i : Q) := (right s).roots i.val
  have hsize (s : SelectorClockPair R D) : size s ≤ H₀ := Finset.single_le_sum
    (f := size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  have hQ₀ (s : SelectorClockPair R D) : selectorClockHistorySupport (left s) ⊆ Q := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_union_left _ hi⟩
  have hQ₁ (s : SelectorClockPair R D) : selectorClockHistorySupport (right s) ⊆ Q := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_union_right _ hi⟩
  have ha (s : SelectorClockPair R D) (H : ℕ) (hH : H₀ ≤ H) (outside : SelectorPairedRoots → Fin 2) :
      selectorPairedBlock R D hD s B H (selectorMarkerPatch Q (lo s) outside) =
        (exit s,selectorClockHistoryDuration (left s)) := by
    have hs := (hsize s).trans hH
    dsimp only [size] at hs
    exact selectorPairedBlock_of_marker R D hD s (exit s) B H (left s) Q (hQ₀ s) (by omega) (by omega) outside
  have hb (s : SelectorClockPair R D) (H : ℕ) (hH : H₀ ≤ H) (outside : SelectorPairedRoots → Fin 2) :
      selectorPairedBlock R D hD s B H (selectorMarkerPatch Q (hi s) outside) =
        (exit s,selectorClockHistoryDuration (right s)) := by
    have hs := (hsize s).trans hH
    dsimp only [size] at hs
    exact selectorPairedBlock_of_marker R D hD s (exit s) B H (right s) Q (hQ₁ s) (by omega) (by omega) outside
  refine ⟨B,List.length_pos_iff.mpr htags,H₀,Q,d,hd,lo,hi,fun s => ⟨?_,?_⟩⟩
  · intro he
    have ha₀ := ha s H₀ le_rfl (fun _ => 0)
    have hb₀ := hb s H₀ le_rfl (fun _ => 0)
    rw [he] at ha₀
    have hc := congrArg Prod.snd (ha₀.symm.trans hb₀)
    exact hd (by have hv := hdiff s; omega)
  · intro H hH outside a b
    dsimp only [a,b]
    rw [ha s H hH outside,hb s H hH outside]
    exact ⟨rfl,hdiff s⟩

/-- The complete capped paired-clock blocks have a uniform fixed
atom bound when arbitrary outside tables are frozen independently.
The constant does not depend on the cap, entering states, number
of blocks or terminal correction. -/
theorem selectorPairedBlock_atom {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (u v : List (Fin 2 × Fin 2))
    (hu : u.foldl (freeSelectorStep R) z = z) (hv : v.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z u*v.length ≠ selectorFreeCount R z v*u.length) :
    ∃ B : ℕ, 0 < B ∧ ∃ H₀ : ℕ, ∃ Q : Finset SelectorPairedRoots, ∃ A : ℝ, 0 < A ∧
      ∀ H ≥ H₀, ∀ outside : ℕ → SelectorPairedRoots → Fin 2,
      ∀ terminal : ℕ → SelectorClockPair R D → ℤ, ∀ s : SelectorClockPair R D, ∀ N : ℕ, ∀ y : ℤ,
      let move (p : ℕ × SelectorClockPair R D) (w : Q → Fin 2) :=
        (p.1+1,(selectorPairedBlock R D hD p.2 B H (selectorMarkerPatch Q w (outside p.1))).1)
      let wt (p : ℕ × SelectorClockPair R D) (w : Q → Fin 2) :=
        (selectorPairedBlock R D hD p.2 B H (selectorMarkerPatch Q w (outside p.1))).2
      finiteUniformLaw (Fin N → Q → Fin 2) {w | rejoiningPathWeight move wt
        (fun p => terminal p.1 p.2) (0,s) (List.ofFn w) = y} ≤
        ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)) := by
  obtain ⟨B,hB,H₀,Q,d,hd,lo,hi,H⟩ := selectorPairedBlock_finite_markers R C hC D hD hproj hret
    z hz hk u v hu hv hneq
  let c : ℝ := Fintype.card (Q → Fin 2)
  refine ⟨B,hB,H₀,Q,2*c+Real.sqrt (4*c),by positivity,?_⟩
  intro Hcap hH outside terminal s N y move wt
  let step (i : ℕ) (s : SelectorClockPair R D) (w : Q → Fin 2) :=
    (selectorPairedBlock R D hD s B Hcap (selectorMarkerPatch Q w (outside i))).1
  let cost (i : ℕ) (s : SelectorClockPair R D) (w : Q → Fin 2) :=
    (selectorPairedBlock R D hD s B Hcap (selectorMarkerPatch Q w (outside i))).2
  exact pairedMacro_atom step cost terminal (fun _ => lo) (fun _ => hi)
    (fun _ s => (H s).1) (fun i s => ((H s).2 Hcap hH (outside i)).1) d hd
    (fun i s => ((H s).2 Hcap hH (outside i)).2) s N y

end
end Agafonov.Algthermo.Heads
