module
public import Agafonov.Holzer.CollapseStatement
public import Agafonov.Holzer.NonuniformSubset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
@[expose] public section

/-!
# Constant-width programs from data-independent machines

Holzer (2002), Theorem 10 and Corollary 11, forward inclusion.
Unlike the configuration-slot construction of Lemma 12, no head
position is part of the finite program control. A nonuniform schedule
supplies all read addresses, including markers; the rejecting sink
records a blocked source computation. The generic finite-layer
numbering argument is the one used in LemmaTwelve.lean (private there).
-/

namespace Agafonov.Holzer

noncomputable section

private inductive CollapseNode (n : ℕ) (S : Type) where
  | query (i : Fin n) (l r : S)
  | split (l r : S)
  | relay (r : S)

private def collapseStep {n : ℕ} {S : Type} (x : Fin n → Bool)
    (v : CollapseNode n S) (r : S) : Prop :=
  match v with
  | .query i l u => r = (if x i then u else l)
  | .split l u => r = l ∨ r = u
  | .relay u => r = u

private def collapseDet {n : ℕ} {S : Type} (v : CollapseNode n S) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

private abbrev CollapseLayer (n : ℕ) (S : Type) := S → CollapseNode n S

private def collapsePath {n : ℕ} {S : Type} (x : Fin n → Bool) :
    List (CollapseLayer n S) → S → S → Prop
  | [], s, r => r = s
  | f :: fs, s, r => ∃ u, collapseStep x (f s) u ∧ collapsePath x fs u r

private theorem collapse_path_one {n : ℕ} {S : Type} (x : Fin n → Bool)
    (f : CollapseLayer n S) (s r : S) :
    collapsePath x [f] s r ↔ collapseStep x (f s) r := by
  constructor
  · rintro ⟨u,hu,he⟩
    change r = u at he
    subst u
    exact hu
  · intro h
    exact ⟨r,h,rfl⟩

private theorem collapse_path_append {n : ℕ} {S : Type} (x : Fin n → Bool)
    (fs gs : List (CollapseLayer n S)) (s r : S) :
    collapsePath x (fs ++ gs) s r ↔
      ∃ u, collapsePath x fs s u ∧ collapsePath x gs u r := by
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

private theorem collapse_path_relay {n : ℕ} {S : Type} (x : Fin n → Bool)
    (fs : List (CollapseLayer n S)) (s r : S)
    (h : ∀ f ∈ fs, f s = .relay s) :
    collapsePath x fs s r ↔ r = s := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hf := h f (List.mem_cons_self ..)
      have ht : ∀ g ∈ fs, g s = .relay s :=
        fun g hg => h g (List.mem_cons_of_mem _ hg)
      constructor
      · rintro ⟨u,hu,hr⟩
        rw [hf] at hu
        change u = s at hu
        subst u
        exact (ih ht).mp hr
      · intro hr
        refine ⟨s,?_,(ih ht).mpr hr⟩
        rw [hf]
        rfl

private def collapseNumberNode {n : ℕ} {S : Type} [Fintype S]
    (v : CollapseNode n S) : HolzerBranchNode n (Fintype.card S) :=
  match v with
  | .query i l r => .query i (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .split l r => .split (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .relay r => .relay (Fintype.equivFin S r)

private theorem collapse_number_step {n : ℕ} {S : Type} [Fintype S]
    (x : Fin n → Bool) (v : CollapseNode n S) (r : S) :
    HolzerBranchStep x (collapseNumberNode v) (Fintype.equivFin S r) ↔
      collapseStep x v r := by
  cases v with
  | query i l u =>
      cases h : x i <;> simp [collapseNumberNode,HolzerBranchStep,collapseStep,h]
  | split l u => simp [collapseNumberNode,HolzerBranchStep,collapseStep]
  | relay u => simp [collapseNumberNode,HolzerBranchStep,collapseStep]

private def collapseNumberProgram {n : ℕ} {S : Type} [Fintype S]
    (fs : List (CollapseLayer n S)) (s : S) (F : S → Prop) : HolzerLayeredProgram n := by
  classical
  exact ⟨Fintype.card S,fs.length,Fintype.equivFin S s,
    Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)),
    fun i j => collapseNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j))⟩

private theorem collapse_number_reach {n : ℕ} {S : Type} [Fintype S]
    (fs : List (CollapseLayer n S)) (s : S) (F : S → Prop) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ fs.length) (r : S) :
    HolzerBPReach (collapseNumberProgram fs s F) x t (Fintype.equivFin S r) ↔
      collapsePath x (fs.take t) s r := by
  induction t generalizing r with
  | zero =>
      change Fintype.equivFin S r = Fintype.equivFin S s ↔ r = s
      exact (Fintype.equivFin S).injective.eq_iff
  | succ t ih =>
      have hlt : t < fs.length := by omega
      rw [List.take_succ_eq_append_getElem hlt,collapse_path_append]
      constructor
      · rintro ⟨h,u,hu,he⟩
        let v := (Fintype.equivFin S).symm u
        have hv : Fintype.equivFin S v = u := Equiv.apply_symm_apply _ _
        refine ⟨v,(ih (by omega) v).mp ?_,(collapse_path_one x _ _ _).mpr ?_⟩
        · rw [hv]
          exact hu
        · apply (collapse_number_step x _ r).mp
          exact he
      · rintro ⟨v,hv,he⟩
        refine ⟨hlt,Fintype.equivFin S v,(ih (by omega) v).mpr hv,?_⟩
        have hh := (collapse_number_step x ((fs[t]'hlt) v) r).mpr
          ((collapse_path_one x _ _ _).mp he)
        change HolzerBranchStep x
          (collapseNumberNode ((fs[t]'hlt) ((Fintype.equivFin S).symm (Fintype.equivFin S v))))
          (Fintype.equivFin S r)
        rw [Equiv.symm_apply_apply]
        exact hh

private theorem collapse_number_accepts {n : ℕ} {S : Type} [Fintype S]
    (fs : List (CollapseLayer n S)) (s : S) (F : S → Prop) (x : Fin n → Bool) :
    HolzerBPAccepts (collapseNumberProgram fs s F) x ↔
      ∃ r, collapsePath x fs s r ∧ F r := by
  classical
  constructor
  · rintro ⟨u,hu,hF⟩
    let r := (Fintype.equivFin S).symm u
    have he : Fintype.equivFin S r = u := Equiv.apply_symm_apply _ _
    have hr : HolzerBPReach (collapseNumberProgram fs s F) x fs.length
        (Fintype.equivFin S r) := by
      rw [he]
      exact hu
    have hp := (collapse_number_reach fs s F x fs.length le_rfl r).mp hr
    rw [List.take_length] at hp
    refine ⟨r,hp,?_⟩
    change u ∈ Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)) at hF
    exact (Finset.mem_filter.mp hF).2
  · rintro ⟨r,hr,hF⟩
    refine ⟨Fintype.equivFin S r,?_ ,?_⟩
    · apply (collapse_number_reach fs s F x fs.length le_rfl r).mpr
      rw [List.take_length]
      exact hr
    · change Fintype.equivFin S r ∈
        Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.symm_apply_apply]
      exact hF

private theorem collapse_number_det {n : ℕ} {S : Type} [Fintype S]
    (fs : List (CollapseLayer n S)) (s : S) (F : S → Prop)
    (h : ∀ f ∈ fs, ∀ r, collapseDet (f r)) :
    HolzerBPDeterministic (collapseNumberProgram fs s F) := by
  intro i j
  have hv : collapseDet ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) :=
    h _ (List.getElem_mem i.isLt) _
  have hn : (collapseNumberProgram fs s F).nodes i j =
      collapseNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) := rfl
  rw [hn]
  generalize (fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j) = v at hv ⊢
  cases v with
  | query i l r => trivial
  | split l r => exact hv
  | relay r => trivial

private def collapseChoose {S : Type} (P : S → Prop) : Option S := by
  classical
  exact if h : ∃ r, P r then some (Classical.choose h) else none

private theorem collapse_choose_iff {S : Type} (P : S → Prop)
    (hu : ∀ r v, P r → P v → r = v) (r : S) :
    collapseChoose P = some r ↔ P r := by
  classical
  unfold collapseChoose
  by_cases h : ∃ r, P r
  · rw [dite_eq_left h]
    constructor
    · intro he
      have hs : Classical.choose h = r := Option.some.inj he
      rw [← hs]
      exact Classical.choose_spec h
    · intro hr
      exact congrArg some (hu _ _ (Classical.choose_spec h) hr)
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · intro hr
      exact (h ⟨r,hr⟩).elim


private theorem collapse_schedule_exists {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (n t : ℕ) :
    ∃ p : Fin k → Fin (n+2),
      ∀ (w : List Bool) (c : HolzerConfig k q w.length),
        w.length = n → HolzerRun (HolzerNonuniformExecution M) w t c →
        ∀ i, (p i).val = (c.pos i).val := by
  classical
  by_cases h : ∃ (u : List Bool) (d : HolzerConfig k q u.length),
      u.length = n ∧ HolzerRun (HolzerNonuniformExecution M) u t d
  · obtain ⟨u,d,hu,hd⟩ := h
    refine ⟨fun i => ⟨(d.pos i).val,by have hb := (d.pos i).isLt; omega⟩,?_⟩
    intro w c hw hc i
    exact congrFun (hP u w (hu.trans hw.symm) t d c hd hc) i
  · refine ⟨fun _ => ⟨0,by omega⟩,?_⟩
    intro w c hw hc
    exact (h ⟨w,c,hw,hc⟩).elim

private def collapseSchedule {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (n t : ℕ) :
    Fin k → Fin (n+2) :=
  Classical.choose (collapse_schedule_exists M hP n t)

private theorem collapse_schedule_actual {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M))
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerNonuniformExecution M) w t c) :
    collapseSchedule M hP w.length t = c.pos := by
  funext i
  apply Fin.ext
  exact Classical.choose_spec (collapse_schedule_exists M hP w.length t)
    w c rfl hc i

private abbrev CollapseBits (k : ℕ) := Fin k → Bool
private abbrev CollapseWork (k q : ℕ) := Option (Fin q × CollapseBits k)
private abbrev CollapseAddress (k n : ℕ) := Fin k → Fin (n+2)

private def collapseClear (k : ℕ) : CollapseBits k := fun _ => false

private def collapseReady {k q : ℕ} (s : Fin q) : CollapseWork k q :=
  some (s,collapseClear k)

private def collapsePut {k : ℕ} (v : CollapseBits k) (i : Fin k) (b : Bool) :
    CollapseBits k := fun j => if j = i then b else v j

private def collapseBit {k n : ℕ} (x : Fin n → Bool)
    (p : CollapseAddress k n) (i : Fin k) : Bool :=
  if h : 0 < (p i).val ∧ (p i).val < n+1 then
    x ⟨(p i).val-1,by omega⟩
  else false

private def collapseReadLayer {k q n : ℕ} (p : CollapseAddress k n)
    (i : Fin k) : CollapseLayer n (CollapseWork k q)
  | some (s,v) =>
      if h : 0 < (p i).val ∧ (p i).val < n+1 then
        .query ⟨(p i).val-1,by omega⟩
          (some (s,collapsePut v i false)) (some (s,collapsePut v i true))
      else .relay (some (s,collapsePut v i false))
  | none => .relay none

private theorem collapse_read_step {k q n : ℕ} (x : Fin n → Bool)
    (p : CollapseAddress k n) (i : Fin k) (s : Fin q)
    (v : CollapseBits k) (z : CollapseWork k q) :
    collapseStep x (collapseReadLayer p i (some (s,v))) z ↔
      z = some (s,collapsePut v i (collapseBit x p i)) := by
  by_cases h : 0 < (p i).val ∧ (p i).val < n+1
  · let j : Fin n := ⟨(p i).val-1,by omega⟩
    have hb : collapseBit x p i = x j := by
      unfold collapseBit
      rw [dite_eq_left h]
    rw [hb]
    have he : collapseReadLayer p i (some (s,v)) =
        CollapseNode.query j (some (s,collapsePut v i false))
          (some (s,collapsePut v i true)) := by
      exact dite_eq_left h
    rw [he]
    cases hx : x j <;> simp [collapseStep,hx]
  · simp only [collapseReadLayer,collapseBit,dite_eq_right h,collapseStep]

private def collapseReadMany {k n : ℕ} (x : Fin n → Bool)
    (p : CollapseAddress k n) : List (Fin k) → CollapseBits k → CollapseBits k
  | [],v => v
  | i::is,v => collapseReadMany x p is (collapsePut v i (collapseBit x p i))

private theorem collapse_read_many {k q n : ℕ} (x : Fin n → Bool)
    (p : CollapseAddress k n) (is : List (Fin k)) (s : Fin q)
    (v : CollapseBits k) (z : CollapseWork k q) :
    collapsePath x (is.map (collapseReadLayer p)) (some (s,v)) z ↔
      z = some (s,collapseReadMany x p is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      constructor
      · rintro ⟨u,hu,hp⟩
        have he := (collapse_read_step x p i s v u).mp hu
        subst u
        exact (ih _).mp hp
      · intro h
        exact ⟨_,(collapse_read_step x p i s v _).mpr rfl,(ih _).mpr h⟩

private theorem collapse_read_value {k n : ℕ} (x : Fin n → Bool)
    (p : CollapseAddress k n) (is : List (Fin k)) (v : CollapseBits k) (j : Fin k) :
    collapseReadMany x p is v j = if j ∈ is then collapseBit x p j else v j := by
  induction is generalizing v with
  | nil => simp [collapseReadMany]
  | cons i is ih =>
      rw [collapseReadMany,ih]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases he : j = i <;> simp [collapsePut,hj,he]

private def collapseHeadList (k : ℕ) : List (Fin k) := List.ofFn id

private def collapseReads {k q n : ℕ} (p : CollapseAddress k n) :
    List (CollapseLayer n (CollapseWork k q)) :=
  (collapseHeadList k).map (collapseReadLayer p)

private theorem collapse_reads_path {k q n : ℕ} (x : Fin n → Bool)
    (p : CollapseAddress k n) (s : Fin q) (v : CollapseBits k)
    (z : CollapseWork k q) :
    collapsePath x (collapseReads p) (some (s,v)) z ↔
      z = some (s,collapseBit x p) := by
  have he : collapseReadMany x p (collapseHeadList k) v = collapseBit x p := by
    funext j
    rw [collapse_read_value]
    have hj : j ∈ collapseHeadList k := List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [ite_eq_left hj]
  unfold collapseReads
  rw [collapse_read_many,he]

private def collapseView {k n : ℕ} (p : CollapseAddress k n)
    (v : CollapseBits k) : HolzerView Bool k :=
  fun i => if (p i).val = 0 then .left
    else if (p i).val = n+1 then .right else .letter (v i)

private theorem collapse_view_actual {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    collapseView c.pos (collapseBit (HolzerBPInput w) c.pos) =
      HolzerObserve w c := by
  funext i
  by_cases hl : (c.pos i).val = 0
  · simp [collapseView,HolzerObserve,HolzerRead,hl]
  · by_cases hr : (c.pos i).val = w.length+1
    · simp [collapseView,HolzerObserve,HolzerRead,hr]
    · have hp : 0 < (c.pos i).val ∧ (c.pos i).val < w.length+1 := by
        have hb := (c.pos i).isLt
        omega
      simp [collapseView,collapseBit,HolzerBPInput,HolzerObserve,HolzerRead,hl,hr,hp]

private def CollapseCandidate {k q n : ℕ}
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n)
    (s : Fin q) (v : CollapseBits k) (r : Fin q) : Prop :=
  ∃ η, δ = some η ∧ ∃ a : HolzerAction k q,
    HolzerEnabled η s (collapseView p v) a ∧ a.1 = r

private def collapseTarget {k q n : ℕ}
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n)
    (s : Fin q) (v : CollapseBits k) : Option (Fin q) :=
  collapseChoose (CollapseCandidate δ p s v)

private theorem collapse_target_actual {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q) (hd : HolzerNuDeterministic M)
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length) (r : Fin q) :
    collapseTarget (M.program w.length)[t]? c.pos c.state
      (collapseBit (HolzerBPInput w) c.pos) = some r ↔
      ∃ d, HolzerStep (HolzerNonuniformExecution M) w t c d ∧ d.state = r := by
  unfold collapseTarget
  have hu : ∀ u v : Fin q,
      CollapseCandidate (M.program w.length)[t]? c.pos c.state
        (collapseBit (HolzerBPInput w) c.pos) u →
      CollapseCandidate (M.program w.length)[t]? c.pos c.state
        (collapseBit (HolzerBPInput w) c.pos) v → u = v := by
    rintro u v ⟨η,hη,a,ha,hae⟩ ⟨θ,hθ,b,hb,hbe⟩
    have he : η = θ := Option.some.inj (hη.symm.trans hθ)
    subst θ
    have hab := hd w.length η (List.mem_of_getElem? hη) _ _ a b ha hb
    subst b
    exact hae.symm.trans hbe
  rw [collapse_choose_iff _ hu]
  constructor
  · rintro ⟨η,hη,a,ha,hr⟩
    rw [collapse_view_actual] at ha
    obtain ⟨d,hs⟩ := HolzerLocalStep_exists η w c a ha
    exact ⟨d,⟨a,η,hη,hs⟩,hs.2.1.trans hr⟩
  · rintro ⟨d,⟨a,η,hη,ha,hs,_⟩,hr⟩
    rw [← collapse_view_actual w c] at ha
    exact ⟨η,hη,a,ha,hs.symm.trans hr⟩

private def collapseCommit {k q n : ℕ}
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n) :
    CollapseLayer n (CollapseWork k q)
  | some (s,v) => .relay ((collapseTarget δ p s v).map (fun r => (r,collapseClear k)))
  | none => .relay none

private def collapseMacro {k q n : ℕ}
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n) :
    List (CollapseLayer n (CollapseWork k q)) :=
  collapseReads p ++ [collapseCommit δ p]

private theorem collapse_macro_some {k q n : ℕ} (x : Fin n → Bool)
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n)
    (s r : Fin q) (v b : CollapseBits k) :
    collapsePath x (collapseMacro δ p) (some (s,v)) (some (r,b)) ↔
      b = collapseClear k ∧ collapseTarget δ p s (collapseBit x p) = some r := by
  unfold collapseMacro
  rw [collapse_path_append]
  have haux : (∃ z, collapsePath x (collapseReads p) (some (s,v)) z ∧
        collapsePath x [collapseCommit δ p] z (some (r,b))) ↔
      some (r,b) = (collapseTarget δ p s (collapseBit x p)).map (fun u => (u,collapseClear k)) := by
    constructor
    · rintro ⟨z,hz,ht⟩
      have he := (collapse_reads_path x p s v z).mp hz
      subst z
      exact (collapse_path_one x _ _ _).mp ht
    · intro h
      exact ⟨_,(collapse_reads_path x p s v _).mpr rfl,
        (collapse_path_one x _ _ _).mpr h⟩
  rw [haux]
  cases collapseTarget δ p s (collapseBit x p) with
  | none => simp
  | some u =>
      change some (r,b) = some (u,collapseClear k) ↔
        b = collapseClear k ∧ some u = some r
      constructor
      · intro h
        have he := Option.some.inj h
        exact ⟨congrArg Prod.snd he,congrArg some (congrArg Prod.fst he).symm⟩
      · rintro ⟨hb,hu⟩
        have he := Option.some.inj hu
        subst u
        subst b
        rfl

private theorem collapse_macro_none {k q n : ℕ} (x : Fin n → Bool)
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n)
    (z : CollapseWork k q) :
    collapsePath x (collapseMacro δ p) none z ↔ z = none := by
  apply collapse_path_relay
  intro f hf
  rw [collapseMacro,List.mem_append] at hf
  rcases hf with hr | hc
  · change f ∈ (collapseHeadList k).map (collapseReadLayer p) at hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · have he := List.mem_singleton.mp hc
    subst f
    rfl

private def collapseLayers {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (n : ℕ) :
    ℕ → List (CollapseLayer n (CollapseWork k q))
  | 0 => []
  | t+1 => collapseLayers M hP n t ++
      collapseMacro (M.program n)[t]? (collapseSchedule M hP n t)

private theorem collapse_prefix {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q) (hd : HolzerNuDeterministic M)
    (hP : HolzerP (HolzerNonuniformExecution M))
    (w : List Bool) (t : ℕ) (r : Fin q) (b : CollapseBits k) :
    collapsePath (HolzerBPInput w) (collapseLayers M hP w.length t)
      (collapseReady M.start) (some (r,b)) ↔
      b = collapseClear k ∧ ∃ c,
        HolzerRun (HolzerNonuniformExecution M) w t c ∧ c.state = r := by
  induction t generalizing r b with
  | zero =>
      change some (r,b) = some (M.start,collapseClear k) ↔
        b = collapseClear k ∧ ∃ c : HolzerConfig k q w.length,
          c = HolzerInitial M.start ∧ c.state = r
      constructor
      · intro h
        have he := Option.some.inj h
        exact ⟨congrArg Prod.snd he,HolzerInitial M.start,rfl,
          (congrArg Prod.fst he).symm⟩
      · rintro ⟨hb,c,rfl,hr⟩
        change M.start = r at hr
        subst r
        subst b
        rfl
  | succ t ih =>
      rw [collapseLayers,collapse_path_append]
      constructor
      · rintro ⟨z,hz,hm⟩
        cases z with
        | none =>
            have he := (collapse_macro_none _ _ _ _).mp hm
            cases he
        | some u =>
            obtain ⟨s,v⟩ := u
            obtain ⟨_,c,hc,hs⟩ := (ih s v).mp hz
            obtain ⟨hb,ht⟩ := (collapse_macro_some _ _ _ s r v b).mp hm
            rw [collapse_schedule_actual M hP w t c hc,← hs] at ht
            obtain ⟨d,hstep,hr⟩ := (collapse_target_actual M hd w t c r).mp ht
            exact ⟨hb,d,⟨c,hc,hstep⟩,hr⟩
      · rintro ⟨hb,d,⟨c,hc,hstep⟩,hr⟩
        have ht := (collapse_target_actual M hd w t c r).mpr ⟨d,hstep,hr⟩
        rw [← collapse_schedule_actual M hP w t c hc] at ht
        refine ⟨collapseReady c.state,(ih c.state (collapseClear k)).mpr
          ⟨rfl,c,hc,rfl⟩,?_⟩
        exact (collapse_macro_some _ _ _ c.state r (collapseClear k) b).mpr ⟨hb,ht⟩

private theorem collapse_macro_length {k q n : ℕ}
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n) :
    (collapseMacro δ p).length = k+1 := by
  simp [collapseMacro,collapseReads,collapseHeadList]

private theorem collapse_layers_length {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (n t : ℕ) :
    (collapseLayers M hP n t).length = t*(k+1) := by
  induction t with
  | zero => simp [collapseLayers]
  | succ t ih =>
      rw [collapseLayers,List.length_append,ih,collapse_macro_length,Nat.succ_mul]

private theorem collapse_macro_det {k q n : ℕ}
    (δ : Option (HolzerInstruction Bool k q)) (p : CollapseAddress k n) :
    ∀ f ∈ collapseMacro δ p, ∀ z, collapseDet (f z) := by
  intro f hf z
  rw [collapseMacro,List.mem_append] at hf
  rcases hf with h | h
  · change f ∈ (collapseHeadList k).map (collapseReadLayer p) at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    cases z with
    | none => trivial
    | some u =>
        obtain ⟨s,v⟩ := u
        by_cases hd : 0 < (p i).val ∧ (p i).val < n+1
        · simp only [collapseReadLayer, dite_eq_left hd]
          trivial
        · simp only [collapseReadLayer, dite_eq_right hd]
          trivial
  · have he := List.mem_singleton.mp h
    subst f
    cases z <;> trivial

private theorem collapse_layers_det {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (n t : ℕ) :
    ∀ f ∈ collapseLayers M hP n t, ∀ z, collapseDet (f z) := by
  induction t with
  | zero =>
      intro f hf
      have hn : f ∈ ([] : List (CollapseLayer n (CollapseWork k q))) := hf
      simp at hn
  | succ t ih =>
      intro f hf z
      rw [collapseLayers,List.mem_append] at hf
      exact hf.elim (fun h => ih f h z) (fun h => collapse_macro_det _ _ f h z)

private def collapseProgram {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (hP : HolzerP (HolzerNonuniformExecution M)) (n : ℕ) :
    HolzerLayeredProgram n :=
  collapseNumberProgram (collapseLayers M hP n (M.program n).length)
    (collapseReady M.start) (fun z => ∃ s : Fin q, z = collapseReady s ∧ s ∈ M.final)

private theorem collapse_program_accepts {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q) (hd : HolzerNuDeterministic M)
    (hP : HolzerP (HolzerNonuniformExecution M)) (w : List Bool) :
    HolzerBPAccepts (collapseProgram M hP w.length) (HolzerBPInput w) ↔
      HolzerNonuniformAccepts M w := by
  rw [collapseProgram,collapse_number_accepts]
  constructor
  · rintro ⟨z,hz,s,rfl,hf⟩
    obtain ⟨_,c,hc,hs⟩ := (collapse_prefix M hd hP w _ s (collapseClear k)).mp hz
    exact ⟨c,hc,by rw [hs]; exact hf⟩
  · rintro ⟨c,hc,hf⟩
    exact ⟨collapseReady c.state,
      (collapse_prefix M hd hP w _ c.state (collapseClear k)).mpr ⟨rfl,c,hc,rfl⟩,
      c.state,rfl,hf⟩

private theorem collapse_mode_P {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (mode : HolzerTrajectory) (h : HolzerNonuniformDI mode M) :
    HolzerP (HolzerNonuniformExecution M) := by
  cases mode with
  | definedTime => exact h
  | full => exact HolzerF_implies_P h
  | synchronized => exact h.1.1

/-- Corollary 11, forward direction: a binary two-way nonuniform
data-independent language admits constant-width polynomial-depth
branching programs, for each of the three trajectory conventions.
Nondeterminism is removed by the proved nonuniform subset theorem. -/
theorem holzerNuDi_subset_constantWidth (k : ℕ) (det : Bool)
    (mode : HolzerTrajectory) :
    HolzerNuDiClass Bool k det false mode ⊆ HolzerConstantWidthBPClass det := by
  intro L hL
  have hD : L ∈ HolzerNuDiClass Bool k true false mode := by
    cases det with
    | false =>
        rw [holzerNuDiClass_eq Bool k mode false]
        exact hL
    | true => exact hL
  obtain ⟨_,_,_,q,M,hd,_,hi,hl⟩ := hD
  let hP := collapse_mode_P M mode hi
  obtain ⟨C,e,hC,hpoly⟩ := M.polynomial
  refine ⟨collapseProgram M hP,Fintype.card (CollapseWork k q),C*(k+1),e,
    ?_,Nat.mul_pos hC (Nat.succ_pos k),?_,?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨none⟩
  · intro n
    refine ⟨le_rfl,?_,?_⟩
    · change (collapseLayers M hP n (M.program n).length).length ≤ _
      rw [collapse_layers_length]
      calc
        _ ≤ (C*(n+1)^e)*(k+1) := Nat.mul_le_mul_right _ (hpoly n)
        _ = _ := by ring
    · intro _
      exact collapse_number_det _ _ _ (collapse_layers_det M hP n _)
  · intro w
    rw [← hl]
    exact (collapse_program_accepts M (hd rfl) hP w).symm

end

end Agafonov.Holzer
