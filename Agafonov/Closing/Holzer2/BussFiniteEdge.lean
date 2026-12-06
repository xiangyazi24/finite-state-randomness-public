module
public import Agafonov.Closing.Holzer2.DyadicLocalEdges
@[expose] public section

/-!
# Finite successor table for numbered configuration slots

Holzer (2002), Lemma 7. The outcomes of position comparisons,
marker probes, and a selected data read determine the edge.
The finite table does not need the positions themselves.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

local instance finiteEdgeSymbolFintype : Fintype (HolzerTapeSym Bool) where
  elems := {.left, .right, .letter false, .letter true}
  complete a := by
    cases a with
    | left => simp
    | right => simp
    | letter b => cases b <;> simp

/-- The slot data retained in finite control after the coordinate probes. -/
structure BussSlotFields (k q : ℕ) where
  /-- The fixed source state. -/
  state : Fin q
  /-- The k bits buffered by read phases. -/
  buffer : Fin k → Fin 2
  /-- Pending or selected mode. -/
  mode : Fin 2
  /-- Markers combined with buffered letters. -/
  view : HolzerView Bool k
  /-- Every position is on the first cell. -/
  atStart : Bool
  deriving Fintype

def bussSlotFields {k q n : ℕ} (c : HolzerConfig k q n)
    (v : Fin k → Fin 2) (m : Fin 2) : BussSlotFields k q :=
  ⟨c.state, v, m, layerGapBufferedView c v, decide (∀ i, (c.pos i).val = 1)⟩

/-- The relay has a distinct code; padding has no slot. -/
def bussSlotDescription {k q n : ℕ} :
    Option (LayerGapConfigSlot k q n) → Option (Fin 1 ⊕ BussSlotFields k q)
  | none => none
  | some (.inl j) => some (.inl j)
  | some (.inr (c, v, m)) => some (.inr (bussSlotFields c v m))

def bussAcceptingField {k q : ℕ} (M : HolzerMachine Bool k q)
    (s : BussSlotFields k q) : Prop :=
  (¬ ∃ a, HolzerEnabled M.instruction s.state s.view a) ∧ s.state ∈ M.final

def bussSameConfig {k q : ℕ} (s t : BussSlotFields k q) (same : Bool) : Prop :=
  s.state = t.state ∧ same = true

/-- A fixed successor table takes the two slot descriptions,
the position-relation bits, and the single read-phase bit. -/
def bussFiniteEdge {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (phase : LayerGapConfigPhase k q) (source target : Option (Fin 1 ⊕ BussSlotFields k q))
    (same : Bool) (moves : Fin k → HolzerDir → Bool) (bit : Bool) : Prop := by
  classical
  exact match phase, source, target with
  | .init, some (.inl _), some (.inr t) =>
      t.state = M.start ∧ t.atStart = true ∧ t.buffer = (fun _ => 0) ∧ t.mode = 0
  | .init, _, _ => False
  | _, some (.inl _), some (.inl _) => True
  | .read i, some (.inr s), some (.inr t) =>
      bussSameConfig s t same ∧
        if s.mode = 0 then t.buffer = Function.update s.buffer i (if bit then 1 else 0) ∧ t.mode = 0
        else t.buffer = s.buffer ∧ t.mode = s.mode
  | .choose a, some (.inr s), some (.inr t) =>
      let copy := bussSameConfig s t same ∧ t.buffer = s.buffer ∧ t.mode = s.mode
      if s.mode = 0 ∧ HolzerEnabled M.instruction s.state s.view a then
        (t.state = a.1 ∧ (∀ i, moves i (a.2 i) = true) ∧ t.buffer = (fun _ => 0) ∧ t.mode = 1) ∨
          (det = false ∧ copy)
      else copy
  | .finish, some (.inr s), some (.inl _) =>
      s.mode = 0 ∧ bussAcceptingField M s
  | .finish, some (.inr s), some (.inr t) =>
      s.mode ≠ 0 ∧ bussSameConfig s t same ∧ t.buffer = (fun _ => 0) ∧ t.mode = 0
  | _, _, _ => False

def positionRelation (left right : ℕ) : HolzerDir → Prop
  | .left => right + 1 = left
  | .stay => right = left
  | .right => right = left + 1

/-- The deterministic bit of the finite successor table. -/
def bussFiniteEdgeBit {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (phase : LayerGapConfigPhase k q) (source target : Option (Fin 1 ⊕ BussSlotFields k q))
    (same : Bool) (moves : Fin k → HolzerDir → Bool) (bit : Bool) : Bool := by
  classical
  exact decide (bussFiniteEdge M det phase source target same moves bit)

/-- Interpret the three comparison flags of each pair of position fields. -/
def bussSlotMoves {k q n : ℕ} (s t : Option (LayerGapConfigSlot k q n))
    (i : Fin k) (dir : HolzerDir) : Bool := by
  classical
  exact match s,t with
  | some (.inr (c, _, _)), some (.inr (d, _, _)) =>
      decide (positionRelation (c.pos i).val (d.pos i).val dir)
  | _, _ => false

/-- The equality bit summarizes all stay comparisons. -/
def bussSlotSame {k q n : ℕ} (s t : Option (LayerGapConfigSlot k q n)) : Bool := by
  classical
  exact decide (∀ i, bussSlotMoves s t i .stay = true)

private theorem bussSameConfig_iff {k q n : ℕ} (c d : HolzerConfig k q n)
    (v w : Fin k → Fin 2) (m l : Fin 2) :
    bussSameConfig (bussSlotFields c v m) (bussSlotFields d w l)
      (bussSlotSame (some (.inr (c, v, m))) (some (.inr (d, w, l)))) ↔ d = c := by
  rw [bussSameConfig, bussSlotSame, decide_eq_true_iff]
  change (c.state = d.state ∧
    ∀ i, bussSlotMoves (some (.inr (c, v, m))) (some (.inr (d, w, l))) i .stay = true) ↔ _
  simp only [bussSlotMoves, positionRelation]
  constructor
  · rintro ⟨hs, hp⟩
    exact dyadicConfig_eq hs.symm (funext fun i => Fin.ext (@of_decide_eq_true _ (Classical.propDecidable _) (hp i)))
  · rintro rfl
    exact ⟨rfl, fun _ => @decide_eq_true _ (Classical.propDecidable _) rfl⟩

/-- Once the finite observations are supplied, the successor table
agrees with the source graph for every slot and microphase. -/
theorem bussFiniteEdge_iff {k q n : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (phase : LayerGapConfigPhase k q) (s t : LayerGapConfigSlot k q n) (bit : Bool) :
    bussFiniteEdge M det phase (bussSlotDescription (some s)) (bussSlotDescription (some t))
        (bussSlotSame (some s) (some t)) (bussSlotMoves (some s) (some t)) bit ↔
      t ∈ layerGapSuccessors M det phase s bit := by
  classical
  cases s with
  | inl a =>
      cases t with
      | inl b => cases phase <;> simp [bussFiniteEdge, bussSlotDescription, layerGapSuccessors,
          layerGapLive, layerGapPending, Subsingleton.elim b a]
      | inr b =>
          obtain ⟨d, w, l⟩ := b
          cases phase <;> simp [bussFiniteEdge, bussSlotDescription, bussSlotFields,
            layerGapSuccessors, layerGapLive, layerGapPending]
          constructor
          · rintro ⟨hs, hp, hb, hm⟩
            exact ⟨dyadicConfig_eq hs (funext fun i => Fin.ext (hp i)), hb, hm⟩
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
  | inr a =>
      obtain ⟨c, v, m⟩ := a
      cases t with
      | inl b =>
          cases phase with
          | init => simp [bussFiniteEdge, bussSlotDescription, layerGapSuccessors]
          | read i =>
              simp only [bussFiniteEdge, bussSlotDescription, layerGapSuccessors]
              split
              · simp [layerGapPending]
              · simp
          | choose a =>
              simp only [bussFiniteEdge, bussSlotDescription, layerGapSuccessors]
              split
              · split
                · cases det <;> simp [layerGapPending, layerGapSelected]
                · simp [layerGapPending]
              · simp
          | finish =>
              have hb : b = 0 := Subsingleton.elim _ _
              subst b
              change (m = 0 ∧ ((¬ ∃ a, HolzerEnabled M.instruction c.state
                (layerGapBufferedView c v) a) ∧ c.state ∈ M.final)) ↔ _
              by_cases hm : m = 0
              · by_cases ha : (¬ ∃ a, HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) ∧
                    c.state ∈ M.final
                · simp [layerGapSuccessors, hm, ha, layerGapAcceptSlot]
                · have hempty : layerGapSuccessors M det .finish (.inr (c, v, m)) bit = [] := by
                    simp only [layerGapSuccessors, ite_eq_left hm, ite_eq_right ha]
                  rw [hempty]
                  exact ⟨fun h => (ha h.2).elim, fun h => by cases h⟩
              · simp [layerGapSuccessors, hm, layerGapLive, layerGapPending]
      | inr b =>
          obtain ⟨d, w, l⟩ := b
          have hstate := bussSameConfig_iff c d v w m l
          cases phase with
          | init => simp [bussFiniteEdge, bussSlotDescription, layerGapSuccessors]
          | read i =>
              change (bussSameConfig (bussSlotFields c v m) (bussSlotFields d w l)
                  (bussSlotSame (some (.inr (c, v, m))) (some (.inr (d, w, l)))) ∧
                (if m = 0 then w = Function.update v i (if bit then 1 else 0) ∧ l = 0
                  else w = v ∧ l = m)) ↔ _
              rw [hstate]
              by_cases hm : m = 0
              · simp [layerGapSuccessors, layerGapPending, hm]
              · simp [layerGapSuccessors, hm]
          | choose a =>
              change (if m = 0 ∧ HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a then
                (d.state = a.1 ∧
                  (∀ i, bussSlotMoves (some (.inr (c, v, m))) (some (.inr (d, w, l))) i (a.2 i) = true) ∧
                  w = (fun _ => 0) ∧ l = 1) ∨
                (det = false ∧ bussSameConfig (bussSlotFields c v m) (bussSlotFields d w l)
                  (bussSlotSame (some (.inr (c, v, m))) (some (.inr (d, w, l)))) ∧ w = v ∧ l = m)
                else bussSameConfig (bussSlotFields c v m) (bussSlotFields d w l)
                  (bussSlotSame (some (.inr (c, v, m))) (some (.inr (d, w, l)))) ∧ w = v ∧ l = m) ↔ _
              rw [hstate]
              by_cases hm : m = 0
              · by_cases ha : HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a
                · rw [ite_eq_left (And.intro hm ha)]
                  have hmove : (d.state = a.1 ∧
                      ∀ i, bussSlotMoves (some (.inr (c, v, m))) (some (.inr (d, w, l))) i (a.2 i) = true) ↔
                      d = layerGapMoveConfig c a := by
                    rw [dyadicMotionFields_iff M c d v a ha]
                    simp only [bussSlotMoves, positionRelation]
                    apply and_congr_right
                    intro _
                    apply forall_congr'
                    intro i
                    exact @decide_eq_true_iff _ (Classical.propDecidable _)
                  have hselected : (d.state = a.1 ∧
                      (∀ i, bussSlotMoves (some (.inr (c, v, m))) (some (.inr (d, w, l))) i (a.2 i) = true) ∧
                      w = (fun _ => 0) ∧ l = 1) ↔
                      d = layerGapMoveConfig c a ∧ w = (fun _ => 0) ∧ l = 1 := by
                    constructor
                    · rintro ⟨hs, hp, hw, hl⟩
                      exact ⟨hmove.mp ⟨hs, hp⟩, hw, hl⟩
                    · rintro ⟨hd, hw, hl⟩
                      exact ⟨(hmove.mpr hd).1, (hmove.mpr hd).2, hw, hl⟩
                  rw [hselected]
                  cases det
                  · simp [layerGapSuccessors, hm, ha, layerGapPending, layerGapSelected, or_comm]
                  · simp [layerGapSuccessors, hm, ha, layerGapSelected]
                · simp [layerGapSuccessors, layerGapPending, hm, ha]
              · simp [layerGapSuccessors, hm]
          | finish =>
              change (m ≠ 0 ∧ bussSameConfig (bussSlotFields c v m) (bussSlotFields d w l)
                (bussSlotSame (some (.inr (c, v, m))) (some (.inr (d, w, l)))) ∧
                w = (fun _ => 0) ∧ l = 0) ↔ _
              rw [hstate]
              by_cases hm : m = 0
              · by_cases ha : (¬ ∃ a, HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) ∧
                    c.state ∈ M.final
                · simp [layerGapSuccessors, hm, ha, layerGapAcceptSlot]
                · have hempty : layerGapSuccessors M det .finish (.inr (c, v, m)) bit = [] := by
                    simp only [layerGapSuccessors, ite_eq_left hm, ite_eq_right ha]
                  rw [hempty]
                  exact ⟨fun h => (h.1 hm).elim, fun h => by cases h⟩
              · simp [layerGapSuccessors, layerGapLive, layerGapPending, hm]

/-- The finite table with the decoded observations produces exactly
the word's numbered edge bit, including either invalid slot. -/
theorem bussFiniteEdge_numbered {k q n : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (x : Fin n → Bool) (phase : LayerGapConfigPhase k q)
    (u v : Fin (dyadicConfigWidth k q n)) :
    let s := dyadicConfigDecode k q n u
    let t := dyadicConfigDecode k q n v
    let bit := (s.bind (layerGapPhaseQuery phase) |>.map x).getD false
    bussFiniteEdgeBit M det phase (bussSlotDescription s) (bussSlotDescription t)
      (bussSlotSame s t) (bussSlotMoves s t) bit =
      dyadicConfigEdge (dyadicConfigEmbedding k q n) M det x phase u v := by
  classical
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [dyadicConfigEdge_decode]
  cases hs : dyadicConfigDecode k q n u <;> cases ht : dyadicConfigDecode k q n v
  · cases phase <;> simp [bussFiniteEdgeBit, bussFiniteEdge, bussSlotDescription] <;> exact decide_false _
  · rename_i t
    rcases t with j | ⟨c, buf, mode⟩ <;>
      cases phase <;> simp [bussFiniteEdgeBit, bussFiniteEdge, bussSlotDescription] <;> exact decide_false _
  · rename_i s
    rcases s with j | ⟨c, buf, mode⟩ <;>
      cases phase <;> simp [bussFiniteEdgeBit, bussFiniteEdge, bussSlotDescription] <;> exact decide_false _
  · rw [bussFiniteEdgeBit, decide_eq_true_iff, bussFiniteEdge_iff]
    simp [layerGapActualSuccessors]


end

end Agafonov.Closing.Holzer2
