import Agafonov.Holzer.GenPackVirtual
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Tauto

/-!
# Virtual tuple-query compilation

Holzer (2002), Lemma 20, backward direction. The width is the
source width times the cardinality of a length-independent buffer.
Each macro reads all k components, then performs the source query,
split, or relay. The typed-layer numbering proof generalizes the
private argument of LemmaTwelve and CollapseForward to letter queries.
-/

namespace Agafonov.Holzer

noncomputable section

private inductive PackNode (α : Type) (n : ℕ) (S : Type) where
  | query (i : Fin n) (f : α → S)
  | split (l r : S)
  | relay (r : S)

private def packStep {α : Type} {n : ℕ} {S : Type} (x : Fin n → α)
    (v : PackNode α n S) (r : S) : Prop :=
  match v with
  | .query i f => r = f (x i)
  | .split l u => r = l ∨ r = u
  | .relay u => r = u

private def packDet {α : Type} {n : ℕ} {S : Type} (v : PackNode α n S) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

private abbrev PackLayer (α : Type) (n : ℕ) (S : Type) := S → PackNode α n S

private def packPath {α : Type} {n : ℕ} {S : Type} (x : Fin n → α) :
    List (PackLayer α n S) → S → S → Prop
  | [], s, r => r = s
  | f :: fs, s, r => ∃ u, packStep x (f s) u ∧ packPath x fs u r

private theorem pack_path_one {α : Type} {n : ℕ} {S : Type} (x : Fin n → α)
    (f : PackLayer α n S) (s r : S) :
    packPath x [f] s r ↔ packStep x (f s) r := by
  constructor
  · rintro ⟨u,hu,he⟩
    change r = u at he
    subst u
    exact hu
  · intro h
    exact ⟨r,h,rfl⟩

private theorem pack_path_append {α : Type} {n : ℕ} {S : Type} (x : Fin n → α)
    (fs gs : List (PackLayer α n S)) (s r : S) :
    packPath x (fs ++ gs) s r ↔
      ∃ u, packPath x fs s u ∧ packPath x gs u r := by
  induction fs generalizing s with
  | nil =>
      constructor
      · intro h
        exact ⟨s,rfl,h⟩
      · rintro ⟨u,hu,h⟩
        change u = s at hu
        subst u
        exact h
  | cons f fs ih =>
      constructor
      · rintro ⟨v,hv,h⟩
        obtain ⟨u,hu,hg⟩ := (ih v).mp h
        exact ⟨u,⟨v,hv,hu⟩,hg⟩
      · rintro ⟨u,⟨v,hv,hu⟩,hg⟩
        exact ⟨v,hv,(ih v).mpr ⟨u,hu,hg⟩⟩

private def packNumberNode {α : Type} {n : ℕ} {S : Type} [Fintype S]
    (v : PackNode α n S) : HolzerGenNode α n (Fintype.card S) :=
  match v with
  | .query i f => .query i (fun a => Fintype.equivFin S (f a))
  | .split l r => .split (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .relay r => .relay (Fintype.equivFin S r)

private theorem pack_number_step {α : Type} {n : ℕ} {S : Type} [Fintype S]
    (x : Fin n → α) (v : PackNode α n S) (r : S) :
    HolzerGenBranchStep x (packNumberNode v) (Fintype.equivFin S r) ↔
      packStep x v r := by
  cases v with
  | query i f => simp [packNumberNode,HolzerGenBranchStep,packStep]
  | split l u => simp [packNumberNode,HolzerGenBranchStep,packStep]
  | relay u => simp [packNumberNode,HolzerGenBranchStep,packStep]

private def packNumberProgram {α : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (PackLayer α n S)) (s : S) (F : S → Prop) : HolzerGenProgram α n := by
  classical
  exact ⟨Fintype.card S,fs.length,Fintype.equivFin S s,
    Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)),
    fun i j => packNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j))⟩

private theorem pack_number_reach {α : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (PackLayer α n S)) (s : S) (F : S → Prop) (x : Fin n → α)
    (t : ℕ) (ht : t ≤ fs.length) (r : S) :
    HolzerGenBPReach (packNumberProgram fs s F) x t (Fintype.equivFin S r) ↔
      packPath x (fs.take t) s r := by
  induction t generalizing r with
  | zero =>
      change Fintype.equivFin S r = Fintype.equivFin S s ↔ r = s
      exact (Fintype.equivFin S).injective.eq_iff
  | succ t ih =>
      have hlt : t < fs.length := by omega
      rw [List.take_succ_eq_append_getElem hlt,pack_path_append]
      constructor
      · rintro ⟨_h,u,hu,he⟩
        let v := (Fintype.equivFin S).symm u
        have hv : Fintype.equivFin S v = u := Equiv.apply_symm_apply _ _
        refine ⟨v,(ih (by omega) v).mp ?_,(pack_path_one x _ _ _).mpr ?_⟩
        · rw [hv]
          exact hu
        · apply (pack_number_step x _ r).mp
          exact he
      · rintro ⟨v,hv,he⟩
        refine ⟨hlt,Fintype.equivFin S v,(ih (by omega) v).mpr hv,?_⟩
        have hh := (pack_number_step x ((fs[t]'hlt) v) r).mpr
          ((pack_path_one x _ _ _).mp he)
        change HolzerGenBranchStep x
          (packNumberNode ((fs[t]'hlt) ((Fintype.equivFin S).symm (Fintype.equivFin S v))))
          (Fintype.equivFin S r)
        rw [Equiv.symm_apply_apply]
        exact hh

private theorem pack_number_accepts {α : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (PackLayer α n S)) (s : S) (F : S → Prop) (x : Fin n → α) :
    HolzerGenBPAccepts (packNumberProgram fs s F) x ↔
      ∃ r, packPath x fs s r ∧ F r := by
  classical
  constructor
  · rintro ⟨u,hu,hF⟩
    let r := (Fintype.equivFin S).symm u
    have he : Fintype.equivFin S r = u := Equiv.apply_symm_apply _ _
    have hr : HolzerGenBPReach (packNumberProgram fs s F) x fs.length
        (Fintype.equivFin S r) := by
      rw [he]
      exact hu
    have hp := (pack_number_reach fs s F x fs.length le_rfl r).mp hr
    rw [List.take_length] at hp
    refine ⟨r,hp,?_⟩
    change u ∈ Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)) at hF
    exact (Finset.mem_filter.mp hF).2
  · rintro ⟨r,hr,hF⟩
    refine ⟨Fintype.equivFin S r,?_ ,?_⟩
    · apply (pack_number_reach fs s F x fs.length le_rfl r).mpr
      rw [List.take_length]
      exact hr
    · change Fintype.equivFin S r ∈
        Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.symm_apply_apply]
      exact hF

private theorem pack_number_det {α : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (PackLayer α n S)) (s : S) (F : S → Prop)
    (h : ∀ f ∈ fs, ∀ r, packDet (f r)) :
    HolzerGenBPDeterministic (packNumberProgram fs s F) := by
  intro i j
  have hv : packDet ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) :=
    h _ (List.getElem_mem i.isLt) _
  have hn : (packNumberProgram fs s F).nodes i j =
      packNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) := rfl
  rw [hn]
  generalize (fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j) = v at hv ⊢
  cases v with
  | query i f => trivial
  | split l r => exact hv
  | relay r => trivial

private abbrev PackBuffer (α : Type) (k : ℕ) :=
  Fin k → HolzerVirtualSymbol α

private abbrev PackWork (α : Type) (k b : ℕ) :=
  Fin b × PackBuffer α k

private def packClear (α : Type) (k : ℕ) : PackBuffer α k :=
  fun _ => none

private def packReady {α : Type} {k b : ℕ} (s : Fin b) : PackWork α k b :=
  (s,packClear α k)

private def packPut {α : Type} {k : ℕ} (v : PackBuffer α k)
    (i : Fin k) (a : HolzerVirtualSymbol α) : PackBuffer α k :=
  fun j => if j = i then a else v j

private def packNodeAddress {α : Type} {k n b : ℕ}
    (v : HolzerGenNode (HolzerTupleAlphabet α k) ((n+2)^k) b)
    (i : Fin k) : Fin (n+2) :=
  match v with
  | .query j _ => holzerVirtualAddress k n j i
  | .split _ _ => ⟨0,by omega⟩
  | .relay _ => ⟨0,by omega⟩

private def packObserved {α : Type} {k n b : ℕ} (x : Fin n → α)
    (v : HolzerGenNode (HolzerTupleAlphabet α k) ((n+2)^k) b) : PackBuffer α k :=
  fun i => holzerVirtualRead x (packNodeAddress v i)

private def packReadAt {α : Type} {k n b : ℕ} (p : Fin (n+2))
    (i : Fin k) (z : PackWork α k b) : PackNode α n (PackWork α k b) :=
  if h : 0 < p.val ∧ p.val < n+1 then
    .query ⟨p.val-1,by omega⟩ (fun a => (z.1,packPut z.2 i (some (some a))))
  else .relay (z.1,packPut z.2 i (if p.val = 0 then none else some none))

private theorem pack_read_at {α : Type} {k n b : ℕ} (x : Fin n → α)
    (p : Fin (n+2)) (i : Fin k) (s : Fin b) (v : PackBuffer α k)
    (z : PackWork α k b) :
    packStep x (packReadAt p i (s,v)) z ↔
      z = (s,packPut v i (holzerVirtualRead x p)) := by
  by_cases h : 0 < p.val ∧ p.val < n+1
  · simp only [packReadAt,holzerVirtualRead,dif_pos h,packStep]
  · simp only [packReadAt,holzerVirtualRead,dif_neg h,packStep]

private abbrev PackSourceLayer (α : Type) (k n b : ℕ) :=
  Fin b → HolzerGenNode (HolzerTupleAlphabet α k) ((n+2)^k) b

private def packReadLayer {α : Type} {k n b : ℕ}
    (f : PackSourceLayer α k n b) (i : Fin k) :
    PackLayer α n (PackWork α k b) :=
  fun z => packReadAt (packNodeAddress (f z.1) i) i z

private def packReadMany {α : Type} {k : ℕ} (a : PackBuffer α k) :
    List (Fin k) → PackBuffer α k → PackBuffer α k
  | [],v => v
  | i::is,v => packReadMany a is (packPut v i (a i))

private theorem pack_read_many {α : Type} {k n b : ℕ} (x : Fin n → α)
    (f : PackSourceLayer α k n b) (is : List (Fin k))
    (s : Fin b) (v : PackBuffer α k) (z : PackWork α k b) :
    packPath x (is.map (packReadLayer f)) (s,v) z ↔
      z = (s,packReadMany (packObserved x (f s)) is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      have hread (u : PackWork α k b) :
          packStep x (packReadLayer f i (s,v)) u ↔
          u = (s,packPut v i (packObserved x (f s) i)) :=
        pack_read_at x (packNodeAddress (f s) i) i s v u
      constructor
      · rintro ⟨u,hu,hp⟩
        have he := (hread u).mp hu
        subst u
        exact (ih _).mp hp
      · intro h
        exact ⟨_,(hread _).mpr rfl,(ih _).mpr h⟩

private theorem pack_read_value {α : Type} {k : ℕ}
    (a : PackBuffer α k) (is : List (Fin k)) (v : PackBuffer α k) (j : Fin k) :
    packReadMany a is v j = if j ∈ is then a j else v j := by
  induction is generalizing v with
  | nil => simp [packReadMany]
  | cons i is ih =>
      rw [packReadMany,ih]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases he : j = i <;> simp [packPut,hj,he]

private def packHeadList (k : ℕ) : List (Fin k) := List.ofFn id

private def packReads {α : Type} {k n b : ℕ}
    (f : PackSourceLayer α k n b) : List (PackLayer α n (PackWork α k b)) :=
  (packHeadList k).map (packReadLayer f)

private theorem pack_reads_path {α : Type} {k n b : ℕ} (x : Fin n → α)
    (f : PackSourceLayer α k n b) (s : Fin b) (v : PackBuffer α k)
    (z : PackWork α k b) :
    packPath x (packReads f) (s,v) z ↔ z = (s,packObserved x (f s)) := by
  have he : packReadMany (packObserved x (f s)) (packHeadList k) v =
      packObserved x (f s) := by
    funext j
    rw [pack_read_value]
    have hj : j ∈ packHeadList k := List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [if_pos hj]
  unfold packReads
  rw [pack_read_many,he]

private def packCommit {α : Type} {k n b : ℕ}
    (f : PackSourceLayer α k n b) : PackLayer α n (PackWork α k b) :=
  fun z => match f z.1 with
    | .query _ g => .relay (packReady (g (fun i => holzerVirtualDecode (z.2 i))))
    | .split l r => .split (packReady l) (packReady r)
    | .relay r => .relay (packReady r)

private theorem pack_commit_path {α : Type} {k n b : ℕ} (x : Fin n → α)
    (f : PackSourceLayer α k n b) (s : Fin b) (z : PackWork α k b) :
    packStep x (packCommit f (s,packObserved x (f s))) z ↔
      z.2 = packClear α k ∧ HolzerGenBranchStep (holzerVirtualInput k x) (f s) z.1 := by
  rcases z with ⟨r,v⟩
  change packStep x (match f s with
    | .query _ g => .relay (packReady (g (fun i =>
        holzerVirtualDecode (packObserved x (f s) i))))
    | .split l u => .split (packReady l) (packReady u)
    | .relay u => .relay (packReady u)) (r,v) ↔
      v = packClear α k ∧ HolzerGenBranchStep (holzerVirtualInput k x) (f s) r
  generalize f s = node
  cases node with
  | query j g =>
      change (r,v) = (g (holzerVirtualInput k x j),packClear α k) ↔
        v = packClear α k ∧ r = g (holzerVirtualInput k x j)
      constructor
      · intro he
        exact ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
      · rintro ⟨hv,hr⟩
        exact Prod.ext hr hv
  | split l u =>
      change ((r,v) = (l,packClear α k) ∨ (r,v) = (u,packClear α k)) ↔
        v = packClear α k ∧ (r = l ∨ r = u)
      simp only [Prod.mk.injEq]
      tauto
  | relay u =>
      change (r,v) = (u,packClear α k) ↔ v = packClear α k ∧ r = u
      constructor
      · intro he
        exact ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
      · rintro ⟨hv,hr⟩
        exact Prod.ext hr hv

private def packMacro {α : Type} {k n b : ℕ}
    (f : PackSourceLayer α k n b) : List (PackLayer α n (PackWork α k b)) :=
  packReads f ++ [packCommit f]

private theorem pack_macro_path {α : Type} {k n b : ℕ} (x : Fin n → α)
    (f : PackSourceLayer α k n b) (s : Fin b) (v : PackBuffer α k)
    (z : PackWork α k b) :
    packPath x (packMacro f) (s,v) z ↔
      z.2 = packClear α k ∧ HolzerGenBranchStep (holzerVirtualInput k x) (f s) z.1 := by
  rw [packMacro,pack_path_append]
  constructor
  · rintro ⟨u,hu,hp⟩
    have he := (pack_reads_path x f s v u).mp hu
    subst u
    exact (pack_commit_path x f s z).mp ((pack_path_one x _ _ _).mp hp)
  · intro h
    exact ⟨_,(pack_reads_path x f s v _).mpr rfl,
      (pack_path_one x _ _ _).mpr ((pack_commit_path x f s z).mpr h)⟩

private theorem pack_macro_length {α : Type} {k n b : ℕ}
    (f : PackSourceLayer α k n b) :
    (packMacro f).length = k+1 := by
  simp [packMacro,packReads,packHeadList]

private theorem pack_read_det {α : Type} {k n b : ℕ}
    (p : Fin (n+2)) (i : Fin k) (z : PackWork α k b) :
    packDet (packReadAt p i z) := by
  unfold packReadAt
  split <;> trivial

private theorem pack_macro_det {α : Type} {k n b : ℕ}
    (f : PackSourceLayer α k n b)
    (h : ∀ s, match f s with | .split _ _ => False | _ => True) :
    ∀ g ∈ packMacro f, ∀ z, packDet (g z) := by
  intro g hg z
  rw [packMacro,List.mem_append] at hg
  rcases hg with hr | hc
  · change g ∈ (packHeadList k).map (packReadLayer f) at hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact pack_read_det (packNodeAddress (f z.1) i) i z
  · have he := List.mem_singleton.mp hc
    subst g
    have hs := h z.1
    unfold packCommit
    generalize f z.1 = v at hs ⊢
    cases v with
    | query i g => trivial
    | split l r => exact hs
    | relay r => trivial

private def packLayers {α : Type} {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k)) :
    ℕ → List (PackLayer α n (PackWork α k B.width))
  | 0 => []
  | t+1 => packLayers B t ++
      if h : t < B.depth then packMacro (B.nodes ⟨t,h⟩) else []

private theorem pack_prefix {α : Type} {k n : ℕ} (x : Fin n → α)
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k))
    (t : ℕ) (ht : t ≤ B.depth) (z : PackWork α k B.width) :
    packPath x (packLayers B t) (packReady B.start) z ↔
      z.2 = packClear α k ∧ HolzerGenBPReach B (holzerVirtualInput k x) t z.1 := by
  induction t generalizing z with
  | zero =>
      change z = (B.start,packClear α k) ↔
        z.2 = packClear α k ∧ z.1 = B.start
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨hv,hs⟩
        exact Prod.ext hs hv
  | succ t ih =>
      have hlt : t < B.depth := ht
      rw [packLayers,dif_pos hlt,pack_path_append]
      constructor
      · rintro ⟨u,hu,hm⟩
        obtain ⟨_,hr⟩ := (ih (by omega) u).mp hu
        obtain ⟨hv,he⟩ := (pack_macro_path x (B.nodes ⟨t,hlt⟩) u.1 u.2 z).mp hm
        exact ⟨hv,hlt,u.1,hr,he⟩
      · rintro ⟨hv,_h,s,hs,he⟩
        refine ⟨packReady s,(ih (by omega) (packReady s)).mpr ⟨rfl,hs⟩,?_⟩
        exact (pack_macro_path x (B.nodes ⟨t,hlt⟩) s (packClear α k) z).mpr ⟨hv,he⟩

private theorem pack_layers_length {α : Type} {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k))
    (t : ℕ) (ht : t ≤ B.depth) :
    (packLayers B t).length = t*(k+1) := by
  induction t with
  | zero => simp [packLayers]
  | succ t ih =>
      have hlt : t < B.depth := ht
      rw [packLayers,dif_pos hlt,List.length_append,ih (by omega),
        pack_macro_length,Nat.succ_mul]

private theorem pack_layers_det {α : Type} {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k))
    (hB : HolzerGenBPDeterministic B) (t : ℕ) (ht : t ≤ B.depth) :
    ∀ f ∈ packLayers B t, ∀ z, packDet (f z) := by
  induction t with
  | zero =>
      intro f hf
      change f ∈ ([] : List (PackLayer α n (PackWork α k B.width))) at hf
      simp at hf
  | succ t ih =>
      have hlt : t < B.depth := ht
      intro f hf
      rw [packLayers,dif_pos hlt,List.mem_append] at hf
      exact hf.elim (ih (by omega) f) (pack_macro_det (B.nodes ⟨t,hlt⟩)
        (fun s => by
          have hs := hB ⟨t,hlt⟩ s
          revert hs
          cases B.nodes ⟨t,hlt⟩ s <;> intro hs <;> exact hs) f)

/-- Holzer, Lemma 20: compile a program on the packed length into a
program over the ordinary alphabet at its original length. -/
def holzerGenVirtualProgram {α : Type} [Fintype α] {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k)) :
    HolzerGenProgram α n :=
  packNumberProgram (packLayers (k := k) (n := n) B B.depth) (packReady B.start)
    (fun z => z.1 ∈ B.final)

/-- Holzer, Lemma 20: the only width overhead is the finite buffer. -/
theorem holzerGenVirtualProgram_width {α : Type} [Fintype α] {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k)) :
    (holzerGenVirtualProgram B).width =
      B.width * Fintype.card (Fin k → HolzerVirtualSymbol α) := by
  change Fintype.card (Fin B.width × (Fin k → HolzerVirtualSymbol α)) = _
  rw [Fintype.card_prod,Fintype.card_fin]

/-- Holzer, Lemma 20: every source layer contributes exactly k+1 layers. -/
theorem holzerGenVirtualProgram_depth {α : Type} [Fintype α] {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k)) :
    (holzerGenVirtualProgram B).depth = B.depth*(k+1) :=
  pack_layers_length B B.depth le_rfl

/-- Holzer, Lemma 20: no split is introduced when the source has none,
including at unreachable padded buffer slots. -/
theorem holzerGenVirtualProgram_det {α : Type} [Fintype α] {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k))
    (hB : HolzerGenBPDeterministic B) :
    HolzerGenBPDeterministic (holzerGenVirtualProgram B) :=
  pack_number_det _ _ _ (pack_layers_det B hB B.depth le_rfl)

/-- Holzer, Lemma 20: acceptance at depth exhaustion is preserved on
every ordinary assignment, with no format promise or dummy variable. -/
theorem holzerGenVirtualProgram_accepts {α : Type} [Fintype α] {k n : ℕ}
    (B : HolzerGenProgram (HolzerTupleAlphabet α k) ((n+2)^k)) (x : Fin n → α) :
    HolzerGenBPAccepts (holzerGenVirtualProgram B) x ↔
      HolzerGenBPAccepts B (holzerVirtualInput k x) := by
  rw [holzerGenVirtualProgram,pack_number_accepts]
  constructor
  · rintro ⟨z,hz,hf⟩
    obtain ⟨_,hr⟩ := (pack_prefix x B B.depth le_rfl z).mp hz
    exact ⟨z.1,hr,hf⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨packReady s,(pack_prefix x B B.depth le_rfl (packReady s)).mpr ⟨rfl,hs⟩,hf⟩

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenVirtualProgram_width
#print axioms Agafonov.Holzer.holzerGenVirtualProgram_depth
#print axioms Agafonov.Holzer.holzerGenVirtualProgram_det
#print axioms Agafonov.Holzer.holzerGenVirtualProgram_accepts
