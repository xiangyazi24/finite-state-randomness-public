module
public import Agafonov.Holzer.HolzerGenSlots
public import Agafonov.Holzer.LemmaTwelve
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# General-alphabet branching programs from timed machines

Holzer (2002), Lemma 12. A query stores the observed ordinary letter;
markers use relays, and the unfilled letter register is an option.
The finite position encoding is imported from BranchingProgramProof.
The rejecting sink is absorbing, and only completed macros accept.
-/

namespace Agafonov.Holzer

noncomputable section

variable {α : Type}

private inductive HolzerGenLayerNode (α : Type) (n : ℕ) (S : Type) where
  | query (i : Fin n) (next : α → S)
  | split (l r : S)
  | relay (r : S)

private def holzerGenLayerStep {n : ℕ} {S : Type} (x : Fin n → α)
    (v : HolzerGenLayerNode α n S) (r : S) : Prop :=
  match v with
  | .query i f => r = f (x i)
  | .split l u => r = l ∨ r = u
  | .relay u => r = u

private def holzerGenLayerDet {n : ℕ} {S : Type} (v : HolzerGenLayerNode α n S) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

private abbrev HolzerGenLayer (α : Type) (n : ℕ) (S : Type) := S → HolzerGenLayerNode α n S

private def holzerGenLayerPath {n : ℕ} {S : Type} (x : Fin n → α) :
    List (HolzerGenLayer α n S) → S → S → Prop
  | [], s, r => r = s
  | f :: fs, s, r => ∃ u, holzerGenLayerStep x (f s) u ∧ holzerGenLayerPath x fs u r

private theorem holzerGenLayer_path_one {n : ℕ} {S : Type} (x : Fin n → α)
    (f : HolzerGenLayer α n S) (s r : S) :
    holzerGenLayerPath x [f] s r ↔ holzerGenLayerStep x (f s) r := by
  constructor
  · rintro ⟨u,hu,he⟩
    change r = u at he
    subst u
    exact hu
  · intro h
    exact ⟨r,h,rfl⟩

private theorem holzerGenLayer_path_append {n : ℕ} {S : Type} (x : Fin n → α)
    (fs gs : List (HolzerGenLayer α n S)) (s r : S) :
    holzerGenLayerPath x (fs ++ gs) s r ↔
      ∃ u, holzerGenLayerPath x fs s u ∧ holzerGenLayerPath x gs u r := by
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

private theorem holzerGenLayer_path_relay {n : ℕ} {S : Type} (x : Fin n → α)
    (fs : List (HolzerGenLayer α n S)) (s r : S)
    (h : ∀ f ∈ fs, f s = .relay s) :
    holzerGenLayerPath x fs s r ↔ r = s := by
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

private def holzerGenNumberNode {n : ℕ} {S : Type} [Fintype S]
    (v : HolzerGenLayerNode α n S) : HolzerGenNode α n (Fintype.card S) :=
  match v with
  | .query i f => .query i (fun b => Fintype.equivFin S (f b))
  | .split l r => .split (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .relay r => .relay (Fintype.equivFin S r)

private theorem holzerGenNumber_node_step {n : ℕ} {S : Type} [Fintype S]
    (x : Fin n → α) (v : HolzerGenLayerNode α n S) (r : S) :
    HolzerGenBranchStep x (holzerGenNumberNode v) (Fintype.equivFin S r) ↔
      holzerGenLayerStep x v r := by
  cases v with
  | query i f => simp [holzerGenNumberNode,HolzerGenBranchStep,holzerGenLayerStep]
  | split l u => simp [holzerGenNumberNode,HolzerGenBranchStep,holzerGenLayerStep]
  | relay u => simp [holzerGenNumberNode,HolzerGenBranchStep,holzerGenLayerStep]

private def holzerGenNumberProgram {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerGenLayer α n S)) (s : S) (F : S → Prop) : HolzerGenProgram α n := by
  classical
  exact ⟨Fintype.card S,fs.length,Fintype.equivFin S s,
    Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)),
    fun i j => holzerGenNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j))⟩

private theorem holzerGenNumber_program_reach {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerGenLayer α n S)) (s : S) (F : S → Prop) (x : Fin n → α)
    (t : ℕ) (ht : t ≤ fs.length) (r : S) :
    HolzerGenBPReach (holzerGenNumberProgram fs s F) x t (Fintype.equivFin S r) ↔
      holzerGenLayerPath x (fs.take t) s r := by
  induction t generalizing r with
  | zero =>
      change Fintype.equivFin S r = Fintype.equivFin S s ↔ r = s
      exact (Fintype.equivFin S).injective.eq_iff
  | succ t ih =>
      have hlt : t < fs.length := by omega
      rw [List.take_succ_eq_append_getElem hlt,holzerGenLayer_path_append]
      constructor
      · rintro ⟨h,u,hu,he⟩
        let v := (Fintype.equivFin S).symm u
        have hv : Fintype.equivFin S v = u := Equiv.apply_symm_apply _ _
        refine ⟨v,(ih (by omega) v).mp ?_,(holzerGenLayer_path_one x _ _ _).mpr ?_⟩
        · rw [hv]
          exact hu
        · apply (holzerGenNumber_node_step x _ r).mp
          exact he
      · rintro ⟨v,hv,he⟩
        refine ⟨hlt,Fintype.equivFin S v,(ih (by omega) v).mpr hv,?_⟩
        have hh := (holzerGenNumber_node_step x ((fs[t]'hlt) v) r).mpr
          ((holzerGenLayer_path_one x _ _ _).mp he)
        change HolzerGenBranchStep x
          (holzerGenNumberNode ((fs[t]'hlt) ((Fintype.equivFin S).symm (Fintype.equivFin S v))))
          (Fintype.equivFin S r)
        rw [Equiv.symm_apply_apply]
        exact hh

private theorem holzerGenNumber_program_accepts {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerGenLayer α n S)) (s : S) (F : S → Prop) (x : Fin n → α) :
    HolzerGenBPAccepts (holzerGenNumberProgram fs s F) x ↔
      ∃ r, holzerGenLayerPath x fs s r ∧ F r := by
  classical
  constructor
  · rintro ⟨u,hu,hF⟩
    let r := (Fintype.equivFin S).symm u
    have he : Fintype.equivFin S r = u := Equiv.apply_symm_apply _ _
    have hr : HolzerGenBPReach (holzerGenNumberProgram fs s F) x fs.length
        (Fintype.equivFin S r) := by
      rw [he]
      exact hu
    have hp := (holzerGenNumber_program_reach fs s F x fs.length le_rfl r).mp hr
    rw [List.take_length] at hp
    refine ⟨r,hp,?_⟩
    change u ∈ Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)) at hF
    exact (Finset.mem_filter.mp hF).2
  · rintro ⟨r,hr,hF⟩
    refine ⟨Fintype.equivFin S r,?_ ,?_⟩
    · apply (holzerGenNumber_program_reach fs s F x fs.length le_rfl r).mpr
      rw [List.take_length]
      exact hr
    · change Fintype.equivFin S r ∈
        Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.symm_apply_apply]
      exact hF

private theorem holzerGenNumber_program_det {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerGenLayer α n S)) (s : S) (F : S → Prop)
    (h : ∀ f ∈ fs, ∀ r, holzerGenLayerDet (f r)) :
    HolzerGenBPDeterministic (holzerGenNumberProgram fs s F) := by
  intro i j
  have hv : holzerGenLayerDet ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) :=
    h _ (List.getElem_mem i.isLt) _
  have hn : (holzerGenNumberProgram fs s F).nodes i j =
      holzerGenNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) := rfl
  rw [hn]
  generalize (fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j) = v at hv ⊢
  cases v with
  | query i f => trivial
  | split l r => exact hv
  | relay r => trivial

private abbrev HolzerGenLetters (α : Type) (k : ℕ) := Fin k → Option α
private abbrev HolzerGenWorkSlot (α : Type) (k q n : ℕ) :=
  Option ((ProgramSlot k q n × HolzerGenLetters α k) ⊕ ProgramSlot k q n)

private def holzerGenReading {k q n : ℕ} (s : ProgramSlot k q n)
    (v : HolzerGenLetters α k) : HolzerGenWorkSlot α k q n := some (.inl (s,v))

private def holzerGenSelected {k q n : ℕ} (s : ProgramSlot k q n) :
    HolzerGenWorkSlot α k q n := some (.inr s)

private def holzerGenReady {k q n : ℕ} (s : ProgramSlot k q n) :
    HolzerGenWorkSlot α k q n := holzerGenReading s (fun _ => none)

private theorem holzerGenReady_injective {k q n : ℕ} :
    Function.Injective (holzerGenReady (α := α) (k := k) (q := q) (n := n)) := by
  intro s r h
  change some (Sum.inl (s,fun _ : Fin k => (none : Option α)) :
    (ProgramSlot k q n × HolzerGenLetters α k) ⊕ ProgramSlot k q n) =
      some (Sum.inl (r,fun _ : Fin k => (none : Option α))) at h
  exact congrArg Prod.fst (Sum.inl.inj (Option.some.inj h))

private def holzerGenLetterAtSlot {k q n : ℕ} (x : Fin n → α)
    (s : ProgramSlot k q n) (i : Fin k) : Option α :=
  if h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1 then
    some (x ⟨(s.2 i).val-1,by omega⟩)
  else none

private def holzerGenPutLetter {k : ℕ} (v : HolzerGenLetters α k) (i : Fin k) (b : Option α) :
    HolzerGenLetters α k := fun j => if j = i then b else v j

private def holzerGenReadLayer {k q n : ℕ} (i : Fin k) : HolzerGenLayer α n (HolzerGenWorkSlot α k q n)
  | some (.inl (s,v)) =>
      if h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1 then
        .query ⟨(s.2 i).val-1,by omega⟩
          (fun b => holzerGenReading s (holzerGenPutLetter v i (some b)))
      else .relay (holzerGenReading s (holzerGenPutLetter v i none))
  | z => .relay z

private theorem holzerGenRead_layer_step {k q n : ℕ} (x : Fin n → α)
    (i : Fin k) (s : ProgramSlot k q n) (v : HolzerGenLetters α k) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerStep x (holzerGenReadLayer (α := α) i (holzerGenReading s v)) z ↔
      z = holzerGenReading s (holzerGenPutLetter v i (holzerGenLetterAtSlot x s i)) := by
  by_cases h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1
  · simp only [holzerGenReading,holzerGenReadLayer,holzerGenLetterAtSlot,
      dite_eq_left h,holzerGenLayerStep]
  · simp only [holzerGenReading,holzerGenReadLayer,holzerGenLetterAtSlot,
      dite_eq_right h,holzerGenLayerStep]

private def holzerGenReadMany {k q n : ℕ} (x : Fin n → α) (s : ProgramSlot k q n) :
    List (Fin k) → HolzerGenLetters α k → HolzerGenLetters α k
  | [], v => v
  | i :: is, v => holzerGenReadMany x s is (holzerGenPutLetter v i (holzerGenLetterAtSlot x s i))

private theorem holzerGenRead_many_path {k q n : ℕ} (x : Fin n → α)
    (s : ProgramSlot k q n) (is : List (Fin k)) (v : HolzerGenLetters α k) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerPath x (is.map (holzerGenReadLayer (α := α) (q := q) (n := n))) (holzerGenReading s v) z ↔
      z = holzerGenReading s (holzerGenReadMany x s is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      constructor
      · rintro ⟨u,hu,hp⟩
        have he := (holzerGenRead_layer_step x i s v u).mp hu
        subst u
        exact (ih _).mp hp
      · intro h
        exact ⟨_,(holzerGenRead_layer_step x i s v _).mpr rfl,(ih _).mpr h⟩

private theorem holzerGenRead_many_value {k q n : ℕ} (x : Fin n → α)
    (s : ProgramSlot k q n) (is : List (Fin k)) (v : HolzerGenLetters α k) (j : Fin k) :
    holzerGenReadMany x s is v j = if j ∈ is then holzerGenLetterAtSlot x s j else v j := by
  induction is generalizing v with
  | nil => simp [holzerGenReadMany]
  | cons i is ih =>
      rw [holzerGenReadMany,ih]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases he : j = i <;> simp [holzerGenPutLetter,hj,he]

private def holzerGenReadLayers (k q n : ℕ) : List (HolzerGenLayer α n (HolzerGenWorkSlot α k q n)) :=
  (List.ofFn (fun i : Fin k => i)).map (holzerGenReadLayer (α := α) (q := q) (n := n))

private theorem holzerGenRead_layers_path {k q n : ℕ} (x : Fin n → α)
    (s : ProgramSlot k q n) (v : HolzerGenLetters α k) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerPath x (holzerGenReadLayers (α := α) k q n) (holzerGenReading s v) z ↔
      z = holzerGenReading s (holzerGenLetterAtSlot x s) := by
  have he : holzerGenReadMany x s (List.ofFn (fun i : Fin k => i)) v = holzerGenLetterAtSlot x s := by
    funext j
    rw [holzerGenRead_many_value]
    have hj : j ∈ (List.ofFn (fun i : Fin k => i)) := List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [ite_eq_left hj]
  unfold holzerGenReadLayers
  rw [holzerGenRead_many_path,he]

private def holzerGenSlotView {k q n : ℕ} (s : ProgramSlot k q n)
    (v : HolzerGenLetters α k) : HolzerView α k :=
  fun i => if (s.2 i).val = 0 then .left
    else if (s.2 i).val = n+1 then .right
    else match v i with
      | some b => .letter b
      | none => .left

private theorem holzerGenSlot_view_actual {k q : ℕ} (w : List α)
    (s : ProgramSlot k q w.length) :
    holzerGenSlotView s (holzerGenLetterAtSlot (HolzerGenBPInput w) s) =
      HolzerObserve w (slotConfig s) := by
  funext i
  by_cases hl : (s.2 i).val = 0
  · simp [holzerGenSlotView,HolzerObserve,slotConfig,HolzerRead,hl]
  · by_cases hr : (s.2 i).val = w.length+1
    · simp [holzerGenSlotView,HolzerObserve,slotConfig,HolzerRead,hr]
    · have hp : 0 < (s.2 i).val ∧ (s.2 i).val < w.length+1 := by
        have H := (s.2 i).isLt
        omega
      simp [holzerGenSlotView,holzerGenLetterAtSlot,HolzerGenBPInput,HolzerObserve,slotConfig,HolzerRead,hl,hr,hp]

private def HolzerGenCandidate {k q n : ℕ} (δ : HolzerInstruction α k q)
    (s : ProgramSlot k q n) (v : HolzerGenLetters α k) (r : ProgramSlot k q n) : Prop :=
  ∃ a : HolzerAction k q, HolzerEnabled δ s.1 (holzerGenSlotView s v) a ∧
    r.1 = a.1 ∧ ∀ i, Int.ofNat (r.2 i).val =
      Int.ofNat (s.2 i).val + HolzerOffset (a.2 i)

private theorem holzerGenCandidate_actual {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (w : List α) (t : ℕ) (δ : HolzerInstruction α k q)
    (hδ : (M.program w.length)[t]? = some δ)
    (s r : ProgramSlot k q w.length) :
    HolzerGenCandidate δ s (holzerGenLetterAtSlot (HolzerGenBPInput w) s) r ↔ HolzerGenSlotEdge M w t s r := by
  constructor
  · rintro ⟨a,ha,hs,hp⟩
    rw [holzerGenSlot_view_actual] at ha
    exact ⟨a,δ,hδ,ha,hs,hp⟩
  · rintro ⟨a,η,hη,ha,hs,hp⟩
    change (M.program w.length)[t]? = some η at hη
    have he : δ = η := Option.some.inj (hδ.symm.trans hη)
    subst η
    rw [← holzerGenSlot_view_actual w s] at ha
    exact ⟨a,ha,hs,hp⟩

private def holzerGenChooseSlot {k q n : ℕ} (δ : HolzerInstruction α k q)
    (s : ProgramSlot k q n) (v : HolzerGenLetters α k) : Option (ProgramSlot k q n) := by
  classical
  exact if h : ∃ r, HolzerGenCandidate δ s v r then some (Classical.choose h) else none

private theorem holzerGenChoose_slot_iff {k q n : ℕ} (δ : HolzerInstruction α k q)
    (s : ProgramSlot k q n) (v : HolzerGenLetters α k)
    (hu : ∀ r u, HolzerGenCandidate δ s v r → HolzerGenCandidate δ s v u → r = u)
    (r : ProgramSlot k q n) :
    holzerGenChooseSlot δ s v = some r ↔ HolzerGenCandidate δ s v r := by
  classical
  unfold holzerGenChooseSlot
  by_cases h : ∃ u, HolzerGenCandidate δ s v u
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

private def holzerGenDetLayer {k q n : ℕ} (δ : HolzerInstruction α k q) :
    HolzerGenLayer α n (HolzerGenWorkSlot α k q n)
  | some (.inl (s,v)) =>
      .relay (match holzerGenChooseSlot δ s v with
        | some r => holzerGenReady (α := α) r
        | none => none)
  | _ => .relay none

private theorem holzerGenDet_layer_ready {k q n : ℕ} (x : Fin n → α)
    (δ : HolzerInstruction α k q) (s r : ProgramSlot k q n) (v : HolzerGenLetters α k)
    (hu : ∀ u u', HolzerGenCandidate δ s v u → HolzerGenCandidate δ s v u' → u = u') :
    holzerGenLayerStep x (holzerGenDetLayer δ (holzerGenReading s v)) (holzerGenReady (α := α) r) ↔ HolzerGenCandidate δ s v r := by
  have H := holzerGenChoose_slot_iff δ s v hu r
  cases he : holzerGenChooseSlot δ s v with
  | none =>
      rw [he] at H
      constructor
      · intro h
        have hh : holzerGenReady (α := α) r = (none : HolzerGenWorkSlot α k q n) := by
          simpa only [holzerGenReading,holzerGenDetLayer,he,holzerGenLayerStep] using h
        cases hh
      · intro hr
        have hh := H.mpr hr
        cases hh
  | some u =>
      rw [he] at H
      constructor
      · intro h
        have hh : holzerGenReady (α := α) r = holzerGenReady (α := α) u := by
          simpa only [holzerGenReading,holzerGenDetLayer,he,holzerGenLayerStep] using h
        exact H.mp (congrArg some (holzerGenReady_injective (α := α) hh).symm)
      · intro hr
        have hh : u = r := Option.some.inj (H.mpr hr)
        subst u
        simp only [holzerGenReading,holzerGenDetLayer,he,holzerGenLayerStep]

private def holzerGenPickLayer {k q n : ℕ} (δ : HolzerInstruction α k q)
    (r : ProgramSlot k q n) : HolzerGenLayer α n (HolzerGenWorkSlot α k q n) := by
  classical
  exact fun z => match z with
    | some (.inl (s,v)) =>
        if HolzerGenCandidate δ s v r then .split z (holzerGenSelected (α := α) r) else .relay z
    | _ => .relay z

private theorem holzerGenPick_layer_step {k q n : ℕ} (x : Fin n → α)
    (δ : HolzerInstruction α k q) (s r : ProgramSlot k q n)
    (v : HolzerGenLetters α k) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerStep x (holzerGenPickLayer δ r (holzerGenReading s v)) z ↔
      z = holzerGenReading s v ∨ (HolzerGenCandidate δ s v r ∧ z = holzerGenSelected (α := α) r) := by
  classical
  by_cases h : HolzerGenCandidate δ s v r <;> simp [holzerGenPickLayer,holzerGenReading,holzerGenLayerStep,h]

private theorem holzerGenPick_selected_path {k q n : ℕ} (x : Fin n → α)
    (δ : HolzerInstruction α k q) (rs : List (ProgramSlot k q n))
    (r : ProgramSlot k q n) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerPath x (rs.map (holzerGenPickLayer δ)) (holzerGenSelected (α := α) r) z ↔ z = holzerGenSelected (α := α) r := by
  apply holzerGenLayer_path_relay
  intro f hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  rfl

private theorem holzerGenPick_layers_path {k q n : ℕ} (x : Fin n → α)
    (δ : HolzerInstruction α k q) (s : ProgramSlot k q n) (v : HolzerGenLetters α k)
    (rs : List (ProgramSlot k q n)) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerPath x (rs.map (holzerGenPickLayer δ)) (holzerGenReading s v) z ↔
      z = holzerGenReading s v ∨ ∃ r ∈ rs, HolzerGenCandidate δ s v r ∧ z = holzerGenSelected (α := α) r := by
  induction rs with
  | nil => simp [holzerGenLayerPath]
  | cons r rs ih =>
      constructor
      · rintro ⟨u,hu,hp⟩
        rcases (holzerGenPick_layer_step x δ s r v u).mp hu with he | ⟨hc,he⟩
        · subst u
          rcases ih.mp hp with hh | ⟨j,hj,hc,hz⟩
          · exact Or.inl hh
          · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,hc,hz⟩
        · subst u
          exact Or.inr ⟨r,List.mem_cons_self ..,hc,
            (holzerGenPick_selected_path x δ rs r z).mp hp⟩
      · rintro (h | ⟨j,hj,hc,hz⟩)
        · exact ⟨holzerGenReading s v,(holzerGenPick_layer_step x δ s r v _).mpr (Or.inl rfl),
            ih.mpr (Or.inl h)⟩
        · rcases List.mem_cons.mp hj with he | hm
          · subst j
            exact ⟨holzerGenSelected (α := α) r,(holzerGenPick_layer_step x δ s r v _).mpr (Or.inr ⟨hc,rfl⟩),
              (holzerGenPick_selected_path x δ rs r z).mpr hz⟩
          · exact ⟨holzerGenReading s v,(holzerGenPick_layer_step x δ s r v _).mpr (Or.inl rfl),
              ih.mpr (Or.inr ⟨j,hm,hc,hz⟩)⟩

private def holzerGenCommitLayer {k q n : ℕ} : HolzerGenLayer α n (HolzerGenWorkSlot α k q n)
  | some (.inr r) => .relay (holzerGenReady (α := α) r)
  | _ => .relay none

private def holzerGenSelectLayers {k q n : ℕ} (det : Bool) (δ : HolzerInstruction α k q) :
    List (HolzerGenLayer α n (HolzerGenWorkSlot α k q n)) :=
  if det then [holzerGenDetLayer δ] else (List.ofFn (programSlotCode k q n).symm).map (holzerGenPickLayer δ) ++ [holzerGenCommitLayer]

private def holzerGenMacroLayers {k q n : ℕ} (det : Bool) (δ : HolzerInstruction α k q) :
    List (HolzerGenLayer α n (HolzerGenWorkSlot α k q n)) :=
  holzerGenReadLayers (α := α) k q n ++ holzerGenSelectLayers det δ

private theorem holzerGenSelect_layers_ready {k q n : ℕ} (x : Fin n → α)
    (det : Bool) (δ : HolzerInstruction α k q)
    (s r : ProgramSlot k q n) (v : HolzerGenLetters α k)
    (hu : det = true → ∀ u u', HolzerGenCandidate δ s v u → HolzerGenCandidate δ s v u' → u = u') :
    holzerGenLayerPath x (holzerGenSelectLayers det δ) (holzerGenReading s v) (holzerGenReady (α := α) r) ↔
      HolzerGenCandidate δ s v r := by
  cases det with
  | true =>
      change holzerGenLayerPath x [holzerGenDetLayer δ] (holzerGenReading s v) (holzerGenReady (α := α) r) ↔ _
      rw [holzerGenLayer_path_one]
      exact holzerGenDet_layer_ready x δ s r v (hu rfl)
  | false =>
      change holzerGenLayerPath x ((List.ofFn (programSlotCode k q n).symm).map (holzerGenPickLayer δ) ++ [holzerGenCommitLayer])
        (holzerGenReading s v) (holzerGenReady (α := α) r) ↔ _
      rw [holzerGenLayer_path_append]
      constructor
      · rintro ⟨z,hz,hr⟩
        have he := (holzerGenLayer_path_one x _ _ _).mp hr
        rcases (holzerGenPick_layers_path x δ s v _ z).mp hz with h | ⟨u,_,hc,h⟩
        · subst z
          change holzerGenReady (α := α) r = (none : HolzerGenWorkSlot α k q n) at he
          cases he
        · subst z
          change holzerGenReady (α := α) r = holzerGenReady (α := α) u at he
          have hh := holzerGenReady_injective (α := α) he
          subst u
          exact hc
      · intro hr
        refine ⟨holzerGenSelected (α := α) r,(holzerGenPick_layers_path x δ s v _ _).mpr
          (Or.inr ⟨r,List.mem_ofFn.mpr ⟨programSlotCode k q n r,Equiv.symm_apply_apply _ _⟩,hr,rfl⟩),?_⟩
        exact (holzerGenLayer_path_one x _ _ _).mpr rfl

private theorem holzerGenMacro_ready {k q n : ℕ} (x : Fin n → α)
    (det : Bool) (δ : HolzerInstruction α k q) (s r : ProgramSlot k q n)
    (hu : det = true → ∀ u u', HolzerGenCandidate δ s (holzerGenLetterAtSlot x s) u →
      HolzerGenCandidate δ s (holzerGenLetterAtSlot x s) u' → u = u') :
    holzerGenLayerPath x (holzerGenMacroLayers det δ) (holzerGenReady (α := α) s) (holzerGenReady (α := α) r) ↔
      HolzerGenCandidate δ s (holzerGenLetterAtSlot x s) r := by
  unfold holzerGenMacroLayers
  rw [holzerGenLayer_path_append]
  constructor
  · rintro ⟨z,hz,hr⟩
    have he := (holzerGenRead_layers_path x s (fun _ => none) z).mp hz
    subst z
    exact (holzerGenSelect_layers_ready x det δ s r _ hu).mp hr
  · intro hr
    exact ⟨_,(holzerGenRead_layers_path x s (fun _ => none) _).mpr rfl,
      (holzerGenSelect_layers_ready x det δ s r _ hu).mpr hr⟩

private theorem holzerGenMacro_sink {k q n : ℕ} (x : Fin n → α)
    (det : Bool) (δ : HolzerInstruction α k q) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerPath x (holzerGenMacroLayers det δ) none z ↔ z = none := by
  apply holzerGenLayer_path_relay
  intro f hf
  unfold holzerGenMacroLayers at hf
  rcases List.mem_append.mp hf with hr | hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · cases det with
    | true =>
        change f ∈ [holzerGenDetLayer δ] at hs
        rw [List.mem_singleton] at hs
        subst f
        rfl
    | false =>
        change f ∈ (List.ofFn (programSlotCode k q n).symm).map (holzerGenPickLayer δ) ++ [holzerGenCommitLayer] at hs
        rcases List.mem_append.mp hs with hp | hc
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
          rfl
        · rw [List.mem_singleton] at hc
          subst f
          rfl

private def HolzerGenAtBoundary {k q n : ℕ} (z : HolzerGenWorkSlot α k q n) : Prop :=
  z = none ∨ ∃ s, z = holzerGenReady (α := α) s

private theorem holzerGenDet_layer_boundary {k q n : ℕ} (x : Fin n → α)
    (δ : HolzerInstruction α k q) (u z : HolzerGenWorkSlot α k q n)
    (h : holzerGenLayerStep x (holzerGenDetLayer δ u) z) : HolzerGenAtBoundary z := by
  cases u with
  | none => exact Or.inl h
  | some u =>
      cases u with
      | inr r => exact Or.inl h
      | inl p =>
          obtain ⟨s,v⟩ := p
          cases he : holzerGenChooseSlot δ s v with
          | none =>
              exact Or.inl (by simpa only [holzerGenDetLayer,he,holzerGenLayerStep] using h)
          | some r =>
              exact Or.inr ⟨r,by simpa only [holzerGenDetLayer,he,holzerGenLayerStep] using h⟩

private theorem holzerGenCommit_layer_boundary {k q n : ℕ} (x : Fin n → α)
    (u z : HolzerGenWorkSlot α k q n) (h : holzerGenLayerStep x (holzerGenCommitLayer (α := α) u) z) : HolzerGenAtBoundary z := by
  cases u with
  | none => exact Or.inl h
  | some u =>
      cases u with
      | inl p => exact Or.inl h
      | inr r => exact Or.inr ⟨r,h⟩

private theorem holzerGenMacro_boundary {k q n : ℕ} (x : Fin n → α)
    (det : Bool) (δ : HolzerInstruction α k q) (u z : HolzerGenWorkSlot α k q n)
    (h : holzerGenLayerPath x (holzerGenMacroLayers det δ) u z) : HolzerGenAtBoundary z := by
  unfold holzerGenMacroLayers at h
  obtain ⟨v,_,hv⟩ := (holzerGenLayer_path_append x _ _ _ _).mp h
  cases det with
  | true =>
      change holzerGenLayerPath x [holzerGenDetLayer δ] v z at hv
      exact holzerGenDet_layer_boundary x δ v z ((holzerGenLayer_path_one x _ _ _).mp hv)
  | false =>
      change holzerGenLayerPath x ((List.ofFn (programSlotCode k q n).symm).map (holzerGenPickLayer δ) ++ [holzerGenCommitLayer]) v z at hv
      obtain ⟨r,_,hr⟩ := (holzerGenLayer_path_append x _ _ _ _).mp hv
      exact holzerGenCommit_layer_boundary x r z ((holzerGenLayer_path_one x _ _ _).mp hr)

private def holzerGenCompileLayers {k q n : ℕ} (det : Bool)
    (ds : List (HolzerInstruction α k q)) : List (HolzerGenLayer α n (HolzerGenWorkSlot α k q n)) :=
  ds.flatMap (holzerGenMacroLayers det)

private theorem holzerGenCompile_layers_boundary {k q n : ℕ} (x : Fin n → α)
    (det : Bool) (ds : List (HolzerInstruction α k q)) (u z : HolzerGenWorkSlot α k q n)
    (hu : HolzerGenAtBoundary u) (h : holzerGenLayerPath x (holzerGenCompileLayers det ds) u z) : HolzerGenAtBoundary z := by
  induction ds generalizing u with
  | nil =>
      change z = u at h
      subst z
      exact hu
  | cons δ ds ih =>
      change holzerGenLayerPath x (holzerGenMacroLayers det δ ++ holzerGenCompileLayers det ds) u z at h
      obtain ⟨v,hv,hz⟩ := (holzerGenLayer_path_append x _ _ _ _).mp h
      exact ih v (holzerGenMacro_boundary x det δ u v hv) hz

private theorem holzerGenCompile_prefix {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (det : Bool) (hd : det = true → HolzerNuDeterministic M) (w : List α)
    (t : ℕ) (ht : t ≤ (M.program w.length).length) (r : ProgramSlot k q w.length) :
    holzerGenLayerPath (HolzerGenBPInput w) (holzerGenCompileLayers det ((M.program w.length).take t))
      (holzerGenReady (α := α) (programSlot (HolzerInitial M.start))) (holzerGenReady (α := α) r) ↔ HolzerGenSlotReach M w t r := by
  induction t generalizing r with
  | zero =>
      change holzerGenReady (α := α) r = holzerGenReady (α := α) (programSlot (HolzerInitial M.start)) ↔
        r = programSlot (HolzerInitial M.start)
      exact ⟨fun he => holzerGenReady_injective (α := α) (k := k) (q := q) (n := w.length) he,
        fun he => congrArg (holzerGenReady (α := α) (k := k) (q := q) (n := w.length)) he⟩
  | succ t ih =>
      have hlt : t < (M.program w.length).length := by omega
      let δ := (M.program w.length)[t]'hlt
      have hδ : (M.program w.length)[t]? = some δ :=
        getElem?_pos (M.program w.length) t hlt
      have he : (M.program w.length).take (t+1) =
          (M.program w.length).take t ++ [δ] :=
        List.take_succ_eq_append_getElem hlt
      have hcompile : holzerGenCompileLayers (n := w.length) det ((M.program w.length).take (t+1)) =
          holzerGenCompileLayers det ((M.program w.length).take t) ++ holzerGenMacroLayers det δ := by
        rw [he]
        unfold holzerGenCompileLayers
        rw [List.flatMap_append]
        change _ ++ (holzerGenMacroLayers det δ ++ []) = _
        rw [List.append_nil]
      rw [hcompile,holzerGenLayer_path_append]
      have hmacro (s : ProgramSlot k q w.length) :
          holzerGenLayerPath (HolzerGenBPInput w) (holzerGenMacroLayers det δ) (holzerGenReady (α := α) s) (holzerGenReady (α := α) r) ↔
            HolzerGenSlotEdge M w t s r := by
        have hu (hdet : det = true) (u v : ProgramSlot k q w.length)
            (hu : HolzerGenCandidate δ s (holzerGenLetterAtSlot (HolzerGenBPInput w) s) u)
            (hv : HolzerGenCandidate δ s (holzerGenLetterAtSlot (HolzerGenBPInput w) s) v) : u = v :=
          holzerGenSlotEdge_unique M (hd hdet) w t s u v
            ((holzerGenCandidate_actual M w t δ hδ s u).mp hu)
            ((holzerGenCandidate_actual M w t δ hδ s v).mp hv)
        exact (holzerGenMacro_ready _ det δ s r hu).trans (holzerGenCandidate_actual M w t δ hδ s r)
      constructor
      · rintro ⟨z,hz,hr⟩
        have hb := holzerGenCompile_layers_boundary (HolzerGenBPInput w) det _ _ z
          (Or.inr ⟨programSlot (HolzerInitial M.start),rfl⟩) hz
        rcases hb with h | ⟨s,h⟩
        · subst z
          have hh := (holzerGenMacro_sink (HolzerGenBPInput w) det δ _).mp hr
          cases hh
        · subst z
          exact ⟨s,(ih (by omega) s).mp hz,(hmacro s).mp hr⟩
      · rintro ⟨s,hs,hr⟩
        exact ⟨holzerGenReady (α := α) s,(ih (by omega) s).mpr hs,(hmacro s).mpr hr⟩

private theorem holzerGenRead_layer_det {k q n : ℕ} (i : Fin k) (z : HolzerGenWorkSlot α k q n) :
    holzerGenLayerDet (holzerGenReadLayer (α := α) i z) := by
  cases z with
  | none => trivial
  | some z =>
      cases z with
      | inr r => trivial
      | inl p =>
          obtain ⟨s,v⟩ := p
          by_cases h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1
          · simp only [holzerGenReadLayer,dite_eq_left h,holzerGenLayerDet]
          · simp only [holzerGenReadLayer,dite_eq_right h,holzerGenLayerDet]

private theorem holzerGenDet_layer_det {k q n : ℕ} (δ : HolzerInstruction α k q)
    (z : HolzerGenWorkSlot α k q n) : holzerGenLayerDet (holzerGenDetLayer δ z) := by
  cases z with
  | none => trivial
  | some z => cases z <;> trivial

private theorem holzerGenCompile_layers_det {k q n : ℕ} (ds : List (HolzerInstruction α k q)) :
    ∀ f ∈ holzerGenCompileLayers (n := n) true ds, ∀ z, holzerGenLayerDet (f z) := by
  intro f hf z
  obtain ⟨δ,_,hf⟩ := List.mem_flatMap.mp hf
  change f ∈ holzerGenReadLayers (α := α) k q n ++ [holzerGenDetLayer δ] at hf
  rcases List.mem_append.mp hf with hr | hd
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact holzerGenRead_layer_det i z
  · rw [List.mem_singleton] at hd
    subst f
    exact holzerGenDet_layer_det δ z

private def holzerGenAcceptingSlot {k q n : ℕ} (M : HolzerNonuniformMachine α k q)
    (z : HolzerGenWorkSlot α k q n) : Prop :=
  ∃ s : ProgramSlot k q n, z = holzerGenReady (α := α) s ∧ s.1 ∈ M.final

section

variable [Fintype α]

private def holzerGenMachineProgram {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (det : Bool) (n : ℕ) : HolzerGenProgram α n :=
  holzerGenNumberProgram (holzerGenCompileLayers (n := n) det (M.program n))
    (holzerGenReady (α := α) (programSlot (HolzerInitial M.start))) (holzerGenAcceptingSlot M)

private theorem holzerGenMachine_program_accepts {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) (det : Bool)
    (hd : det = true → HolzerNuDeterministic M) (w : List α) :
    HolzerGenBPAccepts (holzerGenMachineProgram M det w.length) (HolzerGenBPInput w) ↔
      HolzerNonuniformAccepts M w := by
  unfold holzerGenMachineProgram
  rw [holzerGenNumber_program_accepts,holzerGenSlotAccepts_iff]
  have hp (s : ProgramSlot k q w.length) :=
    holzerGenCompile_prefix M det hd w (M.program w.length).length le_rfl s
  simp only [List.take_length] at hp
  constructor
  · rintro ⟨z,hz,s,he,hf⟩
    subst z
    exact ⟨s,(hp s).mp hz,hf⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨holzerGenReady (α := α) s,(hp s).mpr hs,s,rfl,hf⟩

private theorem holzerGenWork_slot_card (k q n : ℕ) :
    Fintype.card (HolzerGenWorkSlot α k q n) =
      (q*(n+2)^k)*(Fintype.card α+1)^k + q*(n+2)^k + 1 := by
  simp [HolzerGenWorkSlot,HolzerGenLetters]

private theorem holzerGenMachine_program_width {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) (det : Bool) (n : ℕ) :
    (holzerGenMachineProgram M det n).width ≤ (q*(Fintype.card α+1)^k+q+1)*(n+2)^k := by
  change Fintype.card (HolzerGenWorkSlot α k q n) ≤ _
  rw [holzerGenWork_slot_card (α := α)]
  have hp : 1 ≤ (n+2)^k := pow_pos (by omega : 0 < n+2) _
  calc
    _ ≤ (q*(n+2)^k)*(Fintype.card α+1)^k + q*(n+2)^k + (n+2)^k := by omega
    _ = _ := by ring

end

private theorem holzerGenMacro_length_bound {k q n : ℕ} (det : Bool)
    (δ : HolzerInstruction α k q) :
    (holzerGenMacroLayers (n := n) det δ).length ≤ (k+q*2^k+1)*(n+1)^k := by
  have hp : 1 ≤ (n+1)^k := pow_pos (Nat.succ_pos n) _
  have hpow : (n+2)^k ≤ 2^k*(n+1)^k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hq := Nat.mul_le_mul_left q hpow
  have hk := Nat.mul_le_mul_left (k+1) hp
  rw [Nat.mul_one] at hk
  have hbound : k + q*(n+2)^k + 1 ≤ (k+q*2^k+1)*(n+1)^k := by
    calc
      _ ≤ (k+1)*(n+1)^k + q*(2^k*(n+1)^k) := by omega
      _ = _ := by ring
  cases det with
  | false =>
      simpa [holzerGenMacroLayers,holzerGenReadLayers,holzerGenSelectLayers,programSlot_card,
        Nat.add_assoc] using hbound
  | true =>
      have hh : k+1 ≤ k+q*(n+2)^k+1 := by omega
      simpa [holzerGenMacroLayers,holzerGenReadLayers,holzerGenSelectLayers] using hh.trans hbound

private theorem holzerGenCompile_length_bound {k q n : ℕ} (det : Bool)
    (ds : List (HolzerInstruction α k q)) :
    (holzerGenCompileLayers (n := n) det ds).length ≤ ds.length*((k+q*2^k+1)*(n+1)^k) := by
  induction ds with
  | nil => simp [holzerGenCompileLayers]
  | cons δ ds ih =>
      change (holzerGenMacroLayers (n := n) det δ ++ holzerGenCompileLayers det ds).length ≤ _
      rw [List.length_append,List.length_cons,Nat.succ_mul]
      have hd := holzerGenMacro_length_bound (n := n) det δ
      omega

/-- Holzer, Lemma 12, machine-to-program direction. The program has
width O((n+2)^k), polynomial depth, and no split nodes in the deterministic
case. This uses ordinary Nu machines, not a data-independent restriction. -/
theorem holzerNu_subset_genBP (α : Type) (k : ℕ) (det : Bool) :
    HolzerNuClass α k det false ⊆ HolzerGenBPClass α k det := by
  intro L h
  obtain ⟨hfin,hne,hk,q,M,hd,_,hL⟩ := h
  let : Finite α := hfin
  let : Fintype α := Fintype.ofFinite α
  obtain ⟨C,e,hC,hpoly⟩ := M.polynomial
  refine ⟨hfin,hne,hk,holzerGenMachineProgram M det,q*(Fintype.card α+1)^k+q+1,
    C*(k+q*2^k+1),e+k,by omega,mul_pos hC (by omega),?_,?_⟩
  · intro n
    refine ⟨holzerGenMachine_program_width M det n,?_,?_⟩
    · change (holzerGenCompileLayers (n := n) det (M.program n)).length ≤ _
      calc
        _ ≤ (M.program n).length*((k+q*2^k+1)*(n+1)^k) :=
          holzerGenCompile_length_bound det _
        _ ≤ (C*(n+1)^e)*((k+q*2^k+1)*(n+1)^k) :=
          Nat.mul_le_mul_right _ (hpoly n)
        _ = _ := by rw [pow_add]; ring
    · intro he
      subst det
      exact holzerGenNumber_program_det _ _ _ (holzerGenCompile_layers_det (M.program n))
  · intro w
    have hm := holzerGenMachine_program_accepts M det hd w
    rw [← hL]
    exact hm.symm

end

end Agafonov.Holzer
