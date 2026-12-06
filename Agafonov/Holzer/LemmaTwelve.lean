module
public import Agafonov.Holzer.BranchingProgramProof
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Branching programs from timed machine configurations

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Lemma 12.
Simultaneous observations are refined into individual binary queries.
In the nondeterministic case, candidate target slots are scanned in a
finite list. This costs polynomial depth but no additional width exponent.
The rejecting sink represents a prematurely blocked computation.
-/

namespace Agafonov.Holzer

noncomputable section

private inductive LayerNode (n : ℕ) (S : Type) where
  | query (i : Fin n) (l r : S)
  | split (l r : S)
  | relay (r : S)

private def layerStep {n : ℕ} {S : Type} (x : Fin n → Bool)
    (v : LayerNode n S) (r : S) : Prop :=
  match v with
  | .query i l u => r = (if x i then u else l)
  | .split l u => r = l ∨ r = u
  | .relay u => r = u

private def layerDet {n : ℕ} {S : Type} (v : LayerNode n S) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

private abbrev Layer (n : ℕ) (S : Type) := S → LayerNode n S

private def layerPath {n : ℕ} {S : Type} (x : Fin n → Bool) :
    List (Layer n S) → S → S → Prop
  | [], s, r => r = s
  | f :: fs, s, r => ∃ u, layerStep x (f s) u ∧ layerPath x fs u r

private theorem layer_path_one {n : ℕ} {S : Type} (x : Fin n → Bool)
    (f : Layer n S) (s r : S) :
    layerPath x [f] s r ↔ layerStep x (f s) r := by
  constructor
  · rintro ⟨u,hu,he⟩
    change r = u at he
    subst u
    exact hu
  · intro h
    exact ⟨r,h,rfl⟩

private theorem layer_path_append {n : ℕ} {S : Type} (x : Fin n → Bool)
    (fs gs : List (Layer n S)) (s r : S) :
    layerPath x (fs ++ gs) s r ↔
      ∃ u, layerPath x fs s u ∧ layerPath x gs u r := by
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

private theorem layer_path_relay {n : ℕ} {S : Type} (x : Fin n → Bool)
    (fs : List (Layer n S)) (s r : S)
    (h : ∀ f ∈ fs, f s = .relay s) :
    layerPath x fs s r ↔ r = s := by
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

private def numberNode {n : ℕ} {S : Type} [Fintype S]
    (v : LayerNode n S) : HolzerBranchNode n (Fintype.card S) :=
  match v with
  | .query i l r => .query i (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .split l r => .split (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .relay r => .relay (Fintype.equivFin S r)

private theorem number_node_step {n : ℕ} {S : Type} [Fintype S]
    (x : Fin n → Bool) (v : LayerNode n S) (r : S) :
    HolzerBranchStep x (numberNode v) (Fintype.equivFin S r) ↔
      layerStep x v r := by
  cases v with
  | query i l u =>
      cases h : x i <;> simp [numberNode,HolzerBranchStep,layerStep,h]
  | split l u => simp [numberNode,HolzerBranchStep,layerStep]
  | relay u => simp [numberNode,HolzerBranchStep,layerStep]

private def numberProgram {n : ℕ} {S : Type} [Fintype S]
    (fs : List (Layer n S)) (s : S) (F : S → Prop) : HolzerLayeredProgram n := by
  classical
  exact ⟨Fintype.card S,fs.length,Fintype.equivFin S s,
    Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)),
    fun i j => numberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j))⟩

private theorem number_program_reach {n : ℕ} {S : Type} [Fintype S]
    (fs : List (Layer n S)) (s : S) (F : S → Prop) (x : Fin n → Bool)
    (t : ℕ) (ht : t ≤ fs.length) (r : S) :
    HolzerBPReach (numberProgram fs s F) x t (Fintype.equivFin S r) ↔
      layerPath x (fs.take t) s r := by
  induction t generalizing r with
  | zero =>
      change Fintype.equivFin S r = Fintype.equivFin S s ↔ r = s
      exact (Fintype.equivFin S).injective.eq_iff
  | succ t ih =>
      have hlt : t < fs.length := by omega
      rw [List.take_succ_eq_append_getElem hlt,layer_path_append]
      constructor
      · rintro ⟨h,u,hu,he⟩
        let v := (Fintype.equivFin S).symm u
        have hv : Fintype.equivFin S v = u := Equiv.apply_symm_apply _ _
        refine ⟨v,(ih (by omega) v).mp ?_,(layer_path_one x _ _ _).mpr ?_⟩
        · rw [hv]
          exact hu
        · apply (number_node_step x _ r).mp
          exact he
      · rintro ⟨v,hv,he⟩
        refine ⟨hlt,Fintype.equivFin S v,(ih (by omega) v).mpr hv,?_⟩
        have hh := (number_node_step x ((fs[t]'hlt) v) r).mpr
          ((layer_path_one x _ _ _).mp he)
        change HolzerBranchStep x
          (numberNode ((fs[t]'hlt) ((Fintype.equivFin S).symm (Fintype.equivFin S v))))
          (Fintype.equivFin S r)
        rw [Equiv.symm_apply_apply]
        exact hh

private theorem number_program_accepts {n : ℕ} {S : Type} [Fintype S]
    (fs : List (Layer n S)) (s : S) (F : S → Prop) (x : Fin n → Bool) :
    HolzerBPAccepts (numberProgram fs s F) x ↔
      ∃ r, layerPath x fs s r ∧ F r := by
  classical
  constructor
  · rintro ⟨u,hu,hF⟩
    let r := (Fintype.equivFin S).symm u
    have he : Fintype.equivFin S r = u := Equiv.apply_symm_apply _ _
    have hr : HolzerBPReach (numberProgram fs s F) x fs.length
        (Fintype.equivFin S r) := by
      rw [he]
      exact hu
    have hp := (number_program_reach fs s F x fs.length le_rfl r).mp hr
    rw [List.take_length] at hp
    refine ⟨r,hp,?_⟩
    change u ∈ Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)) at hF
    exact (Finset.mem_filter.mp hF).2
  · rintro ⟨r,hr,hF⟩
    refine ⟨Fintype.equivFin S r,?_ ,?_⟩
    · apply (number_program_reach fs s F x fs.length le_rfl r).mpr
      rw [List.take_length]
      exact hr
    · change Fintype.equivFin S r ∈
        Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.symm_apply_apply]
      exact hF

private theorem number_program_det {n : ℕ} {S : Type} [Fintype S]
    (fs : List (Layer n S)) (s : S) (F : S → Prop)
    (h : ∀ f ∈ fs, ∀ r, layerDet (f r)) :
    HolzerBPDeterministic (numberProgram fs s F) := by
  intro i j
  have hv : layerDet ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) :=
    h _ (List.getElem_mem i.isLt) _
  have hn : (numberProgram fs s F).nodes i j =
      numberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) := rfl
  rw [hn]
  generalize (fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j) = v at hv ⊢
  cases v with
  | query i l r => trivial
  | split l r => exact hv
  | relay r => trivial

private abbrev SlotBits (k : ℕ) := Fin k → Bool
private abbrev WorkSlot (k q n : ℕ) :=
  Option ((ProgramSlot k q n × SlotBits k) ⊕ ProgramSlot k q n)

private def reading {k q n : ℕ} (s : ProgramSlot k q n)
    (v : SlotBits k) : WorkSlot k q n := some (.inl (s,v))

private def selected {k q n : ℕ} (s : ProgramSlot k q n) :
    WorkSlot k q n := some (.inr s)

private def ready {k q n : ℕ} (s : ProgramSlot k q n) :
    WorkSlot k q n := reading s (fun _ => false)

private theorem ready_injective {k q n : ℕ} :
    Function.Injective (ready (k := k) (q := q) (n := n)) := by
  intro s r h
  change some (Sum.inl (s,fun _ : Fin k => false) :
    (ProgramSlot k q n × SlotBits k) ⊕ ProgramSlot k q n) =
      some (Sum.inl (r,fun _ : Fin k => false)) at h
  exact congrArg Prod.fst (Sum.inl.inj (Option.some.inj h))

private def bitAtSlot {k q n : ℕ} (x : Fin n → Bool)
    (s : ProgramSlot k q n) (i : Fin k) : Bool :=
  if h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1 then
    x ⟨(s.2 i).val-1,by omega⟩
  else false

private def putBit {k : ℕ} (v : SlotBits k) (i : Fin k) (b : Bool) :
    SlotBits k := fun j => if j = i then b else v j

private def readLayer {k q n : ℕ} (i : Fin k) : Layer n (WorkSlot k q n)
  | some (.inl (s,v)) =>
      if h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1 then
        .query ⟨(s.2 i).val-1,by omega⟩
          (reading s (putBit v i false)) (reading s (putBit v i true))
      else .relay (reading s (putBit v i false))
  | z => .relay z

private theorem read_layer_step {k q n : ℕ} (x : Fin n → Bool)
    (i : Fin k) (s : ProgramSlot k q n) (v : SlotBits k) (z : WorkSlot k q n) :
    layerStep x (readLayer i (reading s v)) z ↔
      z = reading s (putBit v i (bitAtSlot x s i)) := by
  by_cases h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1
  · let j : Fin n := ⟨(s.2 i).val-1,by omega⟩
    have hb : bitAtSlot x s i = x j := by
      unfold bitAtSlot
      rw [dite_eq_left h]
    rw [hb]
    have he : readLayer i (reading s v) =
        LayerNode.query j (reading s (putBit v i false)) (reading s (putBit v i true)) := by
      simp only [reading,readLayer,dite_eq_left h]
      rfl
    rw [he]
    cases hx : x j <;> simp [layerStep,hx]
  · simp only [reading,readLayer,bitAtSlot,dite_eq_right h,layerStep]

private def readMany {k q n : ℕ} (x : Fin n → Bool) (s : ProgramSlot k q n) :
    List (Fin k) → SlotBits k → SlotBits k
  | [], v => v
  | i :: is, v => readMany x s is (putBit v i (bitAtSlot x s i))

private theorem read_many_path {k q n : ℕ} (x : Fin n → Bool)
    (s : ProgramSlot k q n) (is : List (Fin k)) (v : SlotBits k) (z : WorkSlot k q n) :
    layerPath x (is.map (readLayer (q := q) (n := n))) (reading s v) z ↔
      z = reading s (readMany x s is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      constructor
      · rintro ⟨u,hu,hp⟩
        have he := (read_layer_step x i s v u).mp hu
        subst u
        exact (ih _).mp hp
      · intro h
        exact ⟨_,(read_layer_step x i s v _).mpr rfl,(ih _).mpr h⟩

private theorem read_many_value {k q n : ℕ} (x : Fin n → Bool)
    (s : ProgramSlot k q n) (is : List (Fin k)) (v : SlotBits k) (j : Fin k) :
    readMany x s is v j = if j ∈ is then bitAtSlot x s j else v j := by
  induction is generalizing v with
  | nil => simp [readMany]
  | cons i is ih =>
      rw [readMany,ih]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases he : j = i <;> simp [putBit,hj,he]

private def headList (k : ℕ) : List (Fin k) := List.ofFn id

private def readLayers (k q n : ℕ) : List (Layer n (WorkSlot k q n)) :=
  (headList k).map readLayer

private theorem read_layers_path {k q n : ℕ} (x : Fin n → Bool)
    (s : ProgramSlot k q n) (v : SlotBits k) (z : WorkSlot k q n) :
    layerPath x (readLayers k q n) (reading s v) z ↔
      z = reading s (bitAtSlot x s) := by
  have he : readMany x s (headList k) v = bitAtSlot x s := by
    funext j
    rw [read_many_value]
    have hj : j ∈ headList k := List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [ite_eq_left hj]
  unfold readLayers
  rw [read_many_path,he]

private def slotView {k q n : ℕ} (s : ProgramSlot k q n)
    (v : SlotBits k) : HolzerView Bool k :=
  fun i => if (s.2 i).val = 0 then .left
    else if (s.2 i).val = n+1 then .right else .letter (v i)

private theorem slot_view_actual {k q : ℕ} (w : List Bool)
    (s : ProgramSlot k q w.length) :
    slotView s (bitAtSlot (HolzerBPInput w) s) =
      HolzerObserve w (slotConfig s) := by
  funext i
  by_cases hl : (s.2 i).val = 0
  · simp [slotView,HolzerObserve,slotConfig,HolzerRead,hl]
  · by_cases hr : (s.2 i).val = w.length+1
    · simp [slotView,HolzerObserve,slotConfig,HolzerRead,hr]
    · have hp : 0 < (s.2 i).val ∧ (s.2 i).val < w.length+1 := by
        have H := (s.2 i).isLt
        omega
      simp [slotView,bitAtSlot,HolzerBPInput,HolzerObserve,slotConfig,HolzerRead,hl,hr,hp]

private def Candidate {k q n : ℕ} (δ : HolzerInstruction Bool k q)
    (s : ProgramSlot k q n) (v : SlotBits k) (r : ProgramSlot k q n) : Prop :=
  ∃ a : HolzerAction k q, HolzerEnabled δ s.1 (slotView s v) a ∧
    r.1 = a.1 ∧ ∀ i, Int.ofNat (r.2 i).val =
      Int.ofNat (s.2 i).val + HolzerOffset (a.2 i)

private theorem candidate_actual {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (w : List Bool) (t : ℕ) (δ : HolzerInstruction Bool k q)
    (hδ : (M.program w.length)[t]? = some δ)
    (s r : ProgramSlot k q w.length) :
    Candidate δ s (bitAtSlot (HolzerBPInput w) s) r ↔ SlotEdge M w t s r := by
  constructor
  · rintro ⟨a,ha,hs,hp⟩
    rw [slot_view_actual] at ha
    exact ⟨a,δ,hδ,ha,hs,hp⟩
  · rintro ⟨a,η,hη,ha,hs,hp⟩
    change (M.program w.length)[t]? = some η at hη
    have he : δ = η := Option.some.inj (hδ.symm.trans hη)
    subst η
    rw [← slot_view_actual w s] at ha
    exact ⟨a,ha,hs,hp⟩

private def chooseSlot {S : Type} (P : S → Prop) : Option S := by
  classical
  exact if h : ∃ r, P r then some (Classical.choose h) else none

private theorem choose_slot_iff {S : Type} (P : S → Prop)
    (hu : ∀ r v, P r → P v → r = v) (r : S) :
    chooseSlot P = some r ↔ P r := by
  classical
  unfold chooseSlot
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

private def detLayer {k q n : ℕ} (δ : HolzerInstruction Bool k q) :
    Layer n (WorkSlot k q n)
  | some (.inl (s,v)) =>
      .relay (match chooseSlot (Candidate δ s v) with
        | some r => ready r
        | none => none)
  | _ => .relay none

private theorem det_layer_ready {k q n : ℕ} (x : Fin n → Bool)
    (δ : HolzerInstruction Bool k q) (s r : ProgramSlot k q n) (v : SlotBits k)
    (hu : ∀ u u', Candidate δ s v u → Candidate δ s v u' → u = u') :
    layerStep x (detLayer δ (reading s v)) (ready r) ↔ Candidate δ s v r := by
  have H := choose_slot_iff (Candidate δ s v) hu r
  cases he : chooseSlot (Candidate δ s v) with
  | none =>
      rw [he] at H
      constructor
      · intro h
        have hh : ready r = (none : WorkSlot k q n) := by
          simpa only [reading,detLayer,he,layerStep] using h
        cases hh
      · intro hr
        have hh := H.mpr hr
        cases hh
  | some u =>
      rw [he] at H
      constructor
      · intro h
        have hh : ready r = ready u := by
          simpa only [reading,detLayer,he,layerStep] using h
        exact H.mp (congrArg some (ready_injective hh).symm)
      · intro hr
        have hh : u = r := Option.some.inj (H.mpr hr)
        subst u
        simp only [reading,detLayer,he,layerStep]

private def pickLayer {k q n : ℕ} (δ : HolzerInstruction Bool k q)
    (r : ProgramSlot k q n) : Layer n (WorkSlot k q n) := by
  classical
  exact fun z => match z with
    | some (.inl (s,v)) =>
        if Candidate δ s v r then .split z (selected r) else .relay z
    | _ => .relay z

private theorem pick_layer_step {k q n : ℕ} (x : Fin n → Bool)
    (δ : HolzerInstruction Bool k q) (s r : ProgramSlot k q n)
    (v : SlotBits k) (z : WorkSlot k q n) :
    layerStep x (pickLayer δ r (reading s v)) z ↔
      z = reading s v ∨ (Candidate δ s v r ∧ z = selected r) := by
  classical
  by_cases h : Candidate δ s v r <;> simp [pickLayer,reading,layerStep,h]

private theorem pick_selected_path {k q n : ℕ} (x : Fin n → Bool)
    (δ : HolzerInstruction Bool k q) (rs : List (ProgramSlot k q n))
    (r : ProgramSlot k q n) (z : WorkSlot k q n) :
    layerPath x (rs.map (pickLayer δ)) (selected r) z ↔ z = selected r := by
  apply layer_path_relay
  intro f hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  rfl

private theorem pick_layers_path {k q n : ℕ} (x : Fin n → Bool)
    (δ : HolzerInstruction Bool k q) (s : ProgramSlot k q n) (v : SlotBits k)
    (rs : List (ProgramSlot k q n)) (z : WorkSlot k q n) :
    layerPath x (rs.map (pickLayer δ)) (reading s v) z ↔
      z = reading s v ∨ ∃ r ∈ rs, Candidate δ s v r ∧ z = selected r := by
  induction rs with
  | nil => simp [layerPath]
  | cons r rs ih =>
      constructor
      · rintro ⟨u,hu,hp⟩
        rcases (pick_layer_step x δ s r v u).mp hu with he | ⟨hc,he⟩
        · subst u
          rcases ih.mp hp with hh | ⟨j,hj,hc,hz⟩
          · exact Or.inl hh
          · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,hc,hz⟩
        · subst u
          exact Or.inr ⟨r,List.mem_cons_self ..,hc,
            (pick_selected_path x δ rs r z).mp hp⟩
      · rintro (h | ⟨j,hj,hc,hz⟩)
        · exact ⟨reading s v,(pick_layer_step x δ s r v _).mpr (Or.inl rfl),
            ih.mpr (Or.inl h)⟩
        · rcases List.mem_cons.mp hj with he | hm
          · subst j
            exact ⟨selected r,(pick_layer_step x δ s r v _).mpr (Or.inr ⟨hc,rfl⟩),
              (pick_selected_path x δ rs r z).mpr hz⟩
          · exact ⟨reading s v,(pick_layer_step x δ s r v _).mpr (Or.inl rfl),
              ih.mpr (Or.inr ⟨j,hm,hc,hz⟩)⟩

private def commitLayer {k q n : ℕ} : Layer n (WorkSlot k q n)
  | some (.inr r) => .relay (ready r)
  | _ => .relay none

private def slotList (k q n : ℕ) : List (ProgramSlot k q n) :=
  List.ofFn (programSlotCode k q n).symm

private theorem slot_list_mem {k q n : ℕ} (r : ProgramSlot k q n) :
    r ∈ slotList k q n :=
  List.mem_ofFn.mpr ⟨programSlotCode k q n r,Equiv.symm_apply_apply _ _⟩

private def selectLayers {k q n : ℕ} (det : Bool) (δ : HolzerInstruction Bool k q) :
    List (Layer n (WorkSlot k q n)) :=
  if det then [detLayer δ] else (slotList k q n).map (pickLayer δ) ++ [commitLayer]

private def macroLayers {k q n : ℕ} (det : Bool) (δ : HolzerInstruction Bool k q) :
    List (Layer n (WorkSlot k q n)) :=
  readLayers k q n ++ selectLayers det δ

private theorem select_layers_ready {k q n : ℕ} (x : Fin n → Bool)
    (det : Bool) (δ : HolzerInstruction Bool k q)
    (s r : ProgramSlot k q n) (v : SlotBits k)
    (hu : det = true → ∀ u u', Candidate δ s v u → Candidate δ s v u' → u = u') :
    layerPath x (selectLayers det δ) (reading s v) (ready r) ↔
      Candidate δ s v r := by
  cases det with
  | true =>
      change layerPath x [detLayer δ] (reading s v) (ready r) ↔ _
      rw [layer_path_one]
      exact det_layer_ready x δ s r v (hu rfl)
  | false =>
      change layerPath x ((slotList k q n).map (pickLayer δ) ++ [commitLayer])
        (reading s v) (ready r) ↔ _
      rw [layer_path_append]
      constructor
      · rintro ⟨z,hz,hr⟩
        have he := (layer_path_one x _ _ _).mp hr
        rcases (pick_layers_path x δ s v _ z).mp hz with h | ⟨u,_,hc,h⟩
        · subst z
          change ready r = (none : WorkSlot k q n) at he
          cases he
        · subst z
          change ready r = ready u at he
          have hh := ready_injective he
          subst u
          exact hc
      · intro hr
        refine ⟨selected r,(pick_layers_path x δ s v _ _).mpr
          (Or.inr ⟨r,slot_list_mem r,hr,rfl⟩),?_⟩
        exact (layer_path_one x _ _ _).mpr rfl

private theorem macro_ready {k q n : ℕ} (x : Fin n → Bool)
    (det : Bool) (δ : HolzerInstruction Bool k q) (s r : ProgramSlot k q n)
    (hu : det = true → ∀ u u', Candidate δ s (bitAtSlot x s) u →
      Candidate δ s (bitAtSlot x s) u' → u = u') :
    layerPath x (macroLayers det δ) (ready s) (ready r) ↔
      Candidate δ s (bitAtSlot x s) r := by
  unfold macroLayers
  rw [layer_path_append]
  constructor
  · rintro ⟨z,hz,hr⟩
    have he := (read_layers_path x s (fun _ => false) z).mp hz
    subst z
    exact (select_layers_ready x det δ s r _ hu).mp hr
  · intro hr
    exact ⟨_,(read_layers_path x s (fun _ => false) _).mpr rfl,
      (select_layers_ready x det δ s r _ hu).mpr hr⟩

private theorem macro_sink {k q n : ℕ} (x : Fin n → Bool)
    (det : Bool) (δ : HolzerInstruction Bool k q) (z : WorkSlot k q n) :
    layerPath x (macroLayers det δ) none z ↔ z = none := by
  apply layer_path_relay
  intro f hf
  unfold macroLayers at hf
  rcases List.mem_append.mp hf with hr | hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · cases det with
    | true =>
        change f ∈ [detLayer δ] at hs
        rw [List.mem_singleton] at hs
        subst f
        rfl
    | false =>
        change f ∈ (slotList k q n).map (pickLayer δ) ++ [commitLayer] at hs
        rcases List.mem_append.mp hs with hp | hc
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
          rfl
        · rw [List.mem_singleton] at hc
          subst f
          rfl

private def AtBoundary {k q n : ℕ} (z : WorkSlot k q n) : Prop :=
  z = none ∨ ∃ s, z = ready s

private theorem det_layer_boundary {k q n : ℕ} (x : Fin n → Bool)
    (δ : HolzerInstruction Bool k q) (u z : WorkSlot k q n)
    (h : layerStep x (detLayer δ u) z) : AtBoundary z := by
  cases u with
  | none => exact Or.inl h
  | some u =>
      cases u with
      | inr r => exact Or.inl h
      | inl p =>
          obtain ⟨s,v⟩ := p
          cases he : chooseSlot (Candidate δ s v) with
          | none =>
              exact Or.inl (by simpa only [detLayer,he,layerStep] using h)
          | some r =>
              exact Or.inr ⟨r,by simpa only [detLayer,he,layerStep] using h⟩

private theorem commit_layer_boundary {k q n : ℕ} (x : Fin n → Bool)
    (u z : WorkSlot k q n) (h : layerStep x (commitLayer u) z) : AtBoundary z := by
  cases u with
  | none => exact Or.inl h
  | some u =>
      cases u with
      | inl p => exact Or.inl h
      | inr r => exact Or.inr ⟨r,h⟩

private theorem macro_boundary {k q n : ℕ} (x : Fin n → Bool)
    (det : Bool) (δ : HolzerInstruction Bool k q) (u z : WorkSlot k q n)
    (h : layerPath x (macroLayers det δ) u z) : AtBoundary z := by
  unfold macroLayers at h
  obtain ⟨v,_,hv⟩ := (layer_path_append x _ _ _ _).mp h
  cases det with
  | true =>
      change layerPath x [detLayer δ] v z at hv
      exact det_layer_boundary x δ v z ((layer_path_one x _ _ _).mp hv)
  | false =>
      change layerPath x ((slotList k q n).map (pickLayer δ) ++ [commitLayer]) v z at hv
      obtain ⟨r,_,hr⟩ := (layer_path_append x _ _ _ _).mp hv
      exact commit_layer_boundary x r z ((layer_path_one x _ _ _).mp hr)

private def compileLayers {k q n : ℕ} (det : Bool)
    (ds : List (HolzerInstruction Bool k q)) : List (Layer n (WorkSlot k q n)) :=
  ds.flatMap (macroLayers det)

private theorem compile_layers_boundary {k q n : ℕ} (x : Fin n → Bool)
    (det : Bool) (ds : List (HolzerInstruction Bool k q)) (u z : WorkSlot k q n)
    (hu : AtBoundary u) (h : layerPath x (compileLayers det ds) u z) : AtBoundary z := by
  induction ds generalizing u with
  | nil =>
      change z = u at h
      subst z
      exact hu
  | cons δ ds ih =>
      change layerPath x (macroLayers det δ ++ compileLayers det ds) u z at h
      obtain ⟨v,hv,hz⟩ := (layer_path_append x _ _ _ _).mp h
      exact ih v (macro_boundary x det δ u v hv) hz

private theorem compile_prefix {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (det : Bool) (hd : det = true → HolzerNuDeterministic M) (w : List Bool)
    (t : ℕ) (ht : t ≤ (M.program w.length).length) (r : ProgramSlot k q w.length) :
    layerPath (HolzerBPInput w) (compileLayers det ((M.program w.length).take t))
      (ready (programSlot (HolzerInitial M.start))) (ready r) ↔ SlotReach M w t r := by
  induction t generalizing r with
  | zero =>
      change ready r = ready (programSlot (HolzerInitial M.start)) ↔
        r = programSlot (HolzerInitial M.start)
      exact ⟨fun he => ready_injective (k := k) (q := q) (n := w.length) he,
        fun he => congrArg (ready (k := k) (q := q) (n := w.length)) he⟩
  | succ t ih =>
      have hlt : t < (M.program w.length).length := by omega
      let δ := (M.program w.length)[t]'hlt
      have hδ : (M.program w.length)[t]? = some δ :=
        getElem?_pos (M.program w.length) t hlt
      have he : (M.program w.length).take (t+1) =
          (M.program w.length).take t ++ [δ] :=
        List.take_succ_eq_append_getElem hlt
      have hcompile : compileLayers (n := w.length) det ((M.program w.length).take (t+1)) =
          compileLayers det ((M.program w.length).take t) ++ macroLayers det δ := by
        rw [he]
        unfold compileLayers
        rw [List.flatMap_append]
        change _ ++ (macroLayers det δ ++ []) = _
        rw [List.append_nil]
      rw [hcompile,layer_path_append]
      have hmacro (s : ProgramSlot k q w.length) :
          layerPath (HolzerBPInput w) (macroLayers det δ) (ready s) (ready r) ↔
            SlotEdge M w t s r := by
        have hu (hdet : det = true) (u v : ProgramSlot k q w.length)
            (hu : Candidate δ s (bitAtSlot (HolzerBPInput w) s) u)
            (hv : Candidate δ s (bitAtSlot (HolzerBPInput w) s) v) : u = v :=
          slotEdge_unique M (hd hdet) w t s u v
            ((candidate_actual M w t δ hδ s u).mp hu)
            ((candidate_actual M w t δ hδ s v).mp hv)
        exact (macro_ready _ det δ s r hu).trans (candidate_actual M w t δ hδ s r)
      constructor
      · rintro ⟨z,hz,hr⟩
        have hb := compile_layers_boundary (HolzerBPInput w) det _ _ z
          (Or.inr ⟨programSlot (HolzerInitial M.start),rfl⟩) hz
        rcases hb with h | ⟨s,h⟩
        · subst z
          have hh := (macro_sink (HolzerBPInput w) det δ _).mp hr
          cases hh
        · subst z
          exact ⟨s,(ih (by omega) s).mp hz,(hmacro s).mp hr⟩
      · rintro ⟨s,hs,hr⟩
        exact ⟨ready s,(ih (by omega) s).mpr hs,(hmacro s).mpr hr⟩

private theorem read_layer_det {k q n : ℕ} (i : Fin k) (z : WorkSlot k q n) :
    layerDet (readLayer i z) := by
  cases z with
  | none => trivial
  | some z =>
      cases z with
      | inr r => trivial
      | inl p =>
          obtain ⟨s,v⟩ := p
          by_cases h : 0 < (s.2 i).val ∧ (s.2 i).val < n+1
          · simp only [readLayer,dite_eq_left h,layerDet]
          · simp only [readLayer,dite_eq_right h,layerDet]

private theorem det_layer_det {k q n : ℕ} (δ : HolzerInstruction Bool k q)
    (z : WorkSlot k q n) : layerDet (detLayer δ z) := by
  cases z with
  | none => trivial
  | some z => cases z <;> trivial

private theorem compile_layers_det {k q n : ℕ} (ds : List (HolzerInstruction Bool k q)) :
    ∀ f ∈ compileLayers (n := n) true ds, ∀ z, layerDet (f z) := by
  intro f hf z
  obtain ⟨δ,_,hf⟩ := List.mem_flatMap.mp hf
  change f ∈ readLayers k q n ++ [detLayer δ] at hf
  rcases List.mem_append.mp hf with hr | hd
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact read_layer_det i z
  · rw [List.mem_singleton] at hd
    subst f
    exact det_layer_det δ z

private def acceptingSlot {k q n : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (z : WorkSlot k q n) : Prop :=
  ∃ s : ProgramSlot k q n, z = ready s ∧ s.1 ∈ M.final

private def machineProgram {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (det : Bool) (n : ℕ) : HolzerLayeredProgram n :=
  numberProgram (compileLayers (n := n) det (M.program n))
    (ready (programSlot (HolzerInitial M.start))) (acceptingSlot M)

private theorem machine_program_accepts {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q) (det : Bool)
    (hd : det = true → HolzerNuDeterministic M) (w : List Bool) :
    HolzerBPAccepts (machineProgram M det w.length) (HolzerBPInput w) ↔
      HolzerNonuniformAccepts M w := by
  unfold machineProgram
  rw [number_program_accepts,slotAccepts_iff]
  have hp (s : ProgramSlot k q w.length) :=
    compile_prefix M det hd w (M.program w.length).length le_rfl s
  simp only [List.take_length] at hp
  constructor
  · rintro ⟨z,hz,s,he,hf⟩
    subst z
    exact ⟨s,(hp s).mp hz,hf⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨ready s,(hp s).mpr hs,s,rfl,hf⟩

private theorem work_slot_card (k q n : ℕ) :
    Fintype.card (WorkSlot k q n) = (q*(n+2)^k)*2^k + q*(n+2)^k + 1 := by
  simp [WorkSlot,SlotBits]

private theorem machine_program_width {k q : ℕ}
    (M : HolzerNonuniformMachine Bool k q) (det : Bool) (n : ℕ) :
    (machineProgram M det n).width ≤ (q*2^k+q+1)*(n+2)^k := by
  change Fintype.card (WorkSlot k q n) ≤ _
  rw [work_slot_card]
  have hp : 1 ≤ (n+2)^k := pow_pos (by omega : 0 < n+2) _
  calc
    _ ≤ (q*(n+2)^k)*2^k + q*(n+2)^k + (n+2)^k := by omega
    _ = _ := by ring

private theorem macro_length_bound {k q n : ℕ} (det : Bool)
    (δ : HolzerInstruction Bool k q) :
    (macroLayers (n := n) det δ).length ≤ (k+q*2^k+1)*(n+1)^k := by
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
      simpa [macroLayers,readLayers,headList,selectLayers,slotList,programSlot_card,
        Nat.add_assoc] using hbound
  | true =>
      have hh : k+1 ≤ k+q*(n+2)^k+1 := by omega
      simpa [macroLayers,readLayers,headList,selectLayers] using hh.trans hbound

private theorem compile_length_bound {k q n : ℕ} (det : Bool)
    (ds : List (HolzerInstruction Bool k q)) :
    (compileLayers (n := n) det ds).length ≤ ds.length*((k+q*2^k+1)*(n+1)^k) := by
  induction ds with
  | nil => simp [compileLayers]
  | cons δ ds ih =>
      change (macroLayers (n := n) det δ ++ compileLayers det ds).length ≤ _
      rw [List.length_append,List.length_cons,Nat.succ_mul]
      have hd := macro_length_bound (n := n) det δ
      omega

/-- Holzer, Lemma 12, machine-to-program direction. The program has
width O((n+2)^k), polynomial depth, and no split nodes in the deterministic
case. This uses ordinary Nu machines, not a data-independent restriction. -/
theorem holzerNu_subset_bp (k : ℕ) (det : Bool) :
    HolzerNuClass Bool k det false ⊆ HolzerBPClass k det := by
  intro L h
  obtain ⟨_,_,hk,q,M,hd,_,hL⟩ := h
  obtain ⟨C,e,hC,hpoly⟩ := M.polynomial
  refine ⟨hk,machineProgram M det,q*2^k+q+1,C*(k+q*2^k+1),e+k,
    by omega,mul_pos hC (by omega),?_,?_⟩
  · intro n
    refine ⟨machine_program_width M det n,?_,?_⟩
    · change (compileLayers (n := n) det (M.program n)).length ≤ _
      calc
        _ ≤ (M.program n).length*((k+q*2^k+1)*(n+1)^k) :=
          compile_length_bound det _
        _ ≤ (C*(n+1)^e)*((k+q*2^k+1)*(n+1)^k) :=
          Nat.mul_le_mul_right _ (hpoly n)
        _ = _ := by rw [pow_add]; ring
    · intro he
      subst det
      exact number_program_det _ _ _ (compile_layers_det (M.program n))
  · intro w
    have hm := machine_program_accepts M det hd w
    rw [← hL]
    exact hm.symm

end

end Agafonov.Holzer
