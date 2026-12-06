module
public import Agafonov.Closing.Holzer2.DyadicLayerWord
@[expose] public section

/-!
# Configuration paths in dyadic LayerGap words

Holzer (2002), Lemma 7. A finite embedding gives each genuine microstate
a row in the dyadic serializer. Empty dummy rows and the absence of
successors to them preserve accessibility and the local degree cap.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

variable {k q n B d : ℕ}

/-- Number the successors of a real slot by the embedding and assign
an empty list to a dummy row. -/
def dyadicConfigSuccessors (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (i : Fin B) : List (Fin B) := by
  classical
  exact if h : ∃ s, E s = i then
    (layerGapActualSuccessors M det x phase (Classical.choose h)).map E
  else []

/-- Embedded vertices keep their original successor lists. -/
theorem dyadicConfigSuccessors_image (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (s : LayerGapConfigSlot k q n) :
    dyadicConfigSuccessors E M det x phase (E s) =
      (layerGapActualSuccessors M det x phase s).map E := by
  classical
  have h : ∃ u, E u = E s := ⟨s, rfl⟩
  have he : Classical.choose h = s := E.injective (Classical.choose_spec h)
  rw [dyadicConfigSuccessors, dite_eq_left h, he]

/-- A padding vertex has no successors. -/
theorem dyadicConfigSuccessors_dummy (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (i : Fin B) (hi : ∀ s, E s ≠ i) :
    dyadicConfigSuccessors E M det x phase i = [] := by
  classical
  rw [dyadicConfigSuccessors, dite_eq_right (fun ⟨s, hs⟩ => hi s hs)]

private theorem dyadicConfigSuccessors_bound (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (i : Fin B) :
    (dyadicConfigSuccessors E M det x phase i).length ≤ layerGapDegreeCap det := by
  classical
  by_cases hi : ∃ s, E s = i
  · obtain ⟨s, rfl⟩ := hi
    rw [dyadicConfigSuccessors_image, List.length_map]
    exact layerGapSuccessors_bound M det phase s _
  · rw [dyadicConfigSuccessors, dite_eq_right hi]
    exact Nat.zero_le _

/-- The serialized indicator for a numbered source and target. -/
def dyadicConfigEdge (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (i j : Fin B) : Bool :=
  decide (j ∈ dyadicConfigSuccessors E M det x phase i)

/-- The edge indicator tests the embedded successor list. -/
theorem dyadicConfigEdge_iff (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (i j : Fin B) :
    dyadicConfigEdge E M det x phase i j = true ↔
      j ∈ dyadicConfigSuccessors E M det x phase i := by
  rw [dyadicConfigEdge, decide_eq_true_iff]

/-- No real row has more true indicators than its list of actual
successors, even if that list were to contain a repeated slot. -/
theorem dyadicConfigEdge_degree (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phase : LayerGapConfigPhase k q) (i : Fin B) :
    ((List.ofFn (dyadicConfigEdge E M det x phase i)).filter id).length ≤
      layerGapDegreeCap det := by
  classical
  let marked := (List.finRange B).filter (dyadicConfigEdge E M det x phase i)
  let children := dyadicConfigSuccessors E M det x phase i
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  change marked.length ≤ layerGapDegreeCap det
  have hnodup : marked.Nodup := (List.nodup_finRange B).filter _
  have hsub : marked.toFinset ⊆ children.toFinset := by
    intro j hj
    have hm : j ∈ marked := List.mem_toFinset.mp hj
    have hb : dyadicConfigEdge E M det x phase i j = true := (List.mem_filter.mp hm).2
    exact List.mem_toFinset.mpr ((dyadicConfigEdge_iff E M det x phase i j).mp hb)
  calc
    marked.length = marked.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ children.toFinset.card := Finset.card_le_card hsub
    _ ≤ children.length := List.toFinset_card_le _
    _ ≤ layerGapDegreeCap det := dyadicConfigSuccessors_bound E M det x phase i

/-- The accepting terminal tag is assigned precisely to the encoded
accepting slot. -/
def dyadicConfigTag (E : LayerGapConfigSlot k q n ↪ Fin B) (i : Fin B) : Bool :=
  decide (i = E layerGapAcceptSlot)

/-- A path from an embedded row has only embedded targets. Its sequence
of edges and its terminal check agree with the source slot path. -/
theorem dyadicConfigReach_iff (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phaseAt : Fin d → LayerGapConfigPhase k q) (ls : List (Fin d))
    (s : LayerGapConfigSlot k q n) :
    DyadicLayerReach (fun l => dyadicConfigEdge E M det x (phaseAt l))
        (dyadicConfigTag E) ls (E s) ↔
      LayerGapSlotPath M det x (ls.map phaseAt) s layerGapAcceptSlot := by
  induction ls generalizing s with
  | nil =>
      change (decide (E s = E layerGapAcceptSlot) = true) ↔ layerGapAcceptSlot = s
      rw [decide_eq_true_iff]
      exact ⟨fun h => (E.injective h).symm, fun h => congrArg E h.symm⟩
  | cons l ls ih =>
      constructor
      · rintro ⟨j, hj, hpath⟩
        have hm := (dyadicConfigEdge_iff E M det x (phaseAt l) (E s) j).mp hj
        rw [dyadicConfigSuccessors_image] at hm
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
        exact ⟨u, hu, (ih u).mp hpath⟩
      · rintro ⟨u, hu, hpath⟩
        refine ⟨E u, (dyadicConfigEdge_iff E M det x (phaseAt l) (E s) (E u)).mpr ?_,
          (ih u).mpr hpath⟩
        rw [dyadicConfigSuccessors_image]
        exact List.mem_map.mpr ⟨u, hu, rfl⟩

/-- The serialized graph of a prescribed configuration-phase list. -/
def dyadicConfigInstance (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phases : List (LayerGapConfigPhase k q)) : LayerGapInstance :=
  dyadicLayerInstance (fun l => dyadicConfigEdge E M det x (phases.get l)) (dyadicConfigTag E)

/-- Binary encoding of the numbered configuration graph. -/
def dyadicConfigWord (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phases : List (LayerGapConfigPhase k q)) : List Bool :=
  (dyadicConfigInstance E M det x phases).word

/-- The word represents acceptance from row zero when the slot used
both to start initialization and to tag acceptance is numbered zero. -/
theorem dyadicConfigWord_path_iff (E : LayerGapConfigSlot k q n ↪ Fin B)
    (M : HolzerMachine Bool k q) (det : Bool) (x : Fin n → Bool)
    (phases : List (LayerGapConfigPhase k q)) (hphases : 0 < phases.length)
    (hB : 2 ≤ B) (hzero : (E layerGapAcceptSlot).val = 0) :
    dyadicConfigWord E M det x phases ∈ HolzerLayerGap det ↔
      LayerGapSlotPath M det x phases layerGapAcceptSlot layerGapAcceptSlot := by
  have he : E layerGapAcceptSlot = (⟨0, by omega⟩ : Fin B) := Fin.ext hzero
  have hpath := dyadicConfigReach_iff E M det x phases.get (List.ofFn id) layerGapAcceptSlot
  have hlist : (List.ofFn id).map phases.get = phases := by
    rw [List.map_ofFn]
    exact List.ofFn_get phases
  rw [he, hlist] at hpath
  exact (dyadicLayerWord_mem_iff hphases hB (fun l => dyadicConfigEdge E M det x (phases.get l))
    (dyadicConfigTag E) det (fun l i => dyadicConfigEdge_degree E M det x (phases.get l) i)).trans
      hpath

/-- Any number of macro rounds at least the number of source
configurations captures exactly blocked-final acceptance. -/
theorem dyadicConfigWord_correct (M : HolzerMachine Bool k q) (det : Bool) (w : List Bool)
    (E : LayerGapConfigSlot k q w.length ↪ Fin B) (T : ℕ)
    (hB : 2 ≤ B) (hzero : (E layerGapAcceptSlot).val = 0)
    (hdet : det = true → HolzerDeterministic M.instruction)
    (hT : layerGapConfigCount k q w.length ≤ T) :
    dyadicConfigWord E M det (HolzerBPInput w) (.init :: layerGapRounds k q T) ∈
      HolzerLayerGap det ↔ HolzerUniformAccepts M w := by
  rw [dyadicConfigWord_path_iff E M det (HolzerBPInput w) (.init :: layerGapRounds k q T)
      (by simp) hB hzero,
    layerGapBoundary_iff M det w hdet]
  constructor
  · rintro (⟨c, _, he⟩ | ⟨_, u, _, c, hc, hb, hf⟩)
    · change Sum.inl (0 : Fin 1) =
        Sum.inr (c, (fun _ : Fin k => (0 : Fin 2)), (0 : Fin 2)) at he
      cases he
    · exact ⟨u, c, ⟨hc, hb⟩, hf⟩
  · intro ha
    obtain ⟨t, ht, c, hc, hb, hf⟩ := Logspace.heads_accepts_short M w ha
    exact Or.inr ⟨rfl, t, ht.trans_le hT, c, hc, hb, hf⟩


end

end Agafonov.Closing.Holzer2
