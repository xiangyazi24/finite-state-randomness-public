module
public import Agafonov.Closing.Holzer2.BussPayloadStages
public import Agafonov.Closing.Holzer2.BussSlotObservation
@[expose] public section

/-!
# Finite control for one numbered edge

Holzer (2002), Lemma 7. Retain the mode, buffer, state, marker
observations and displacement flags of the two slots. The edge
predicate reads only this finite record at the end.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

local instance edgeControlDirectionFintype : Fintype HolzerDir := derive_fintype% HolzerDir
local instance edgeControlSymbolFintype : Fintype (HolzerTapeSym Bool) := derive_fintype% (HolzerTapeSym Bool)
local instance edgeControlPhaseFintype (k q : ℕ) : Fintype (LayerGapConfigPhase k q) :=
  derive_fintype% (LayerGapConfigPhase k q)

/-- The finite record assembled by the payload and coordinate readers.
Side zero is the source and side one is the target. -/
structure BussEdgeData (k q : ℕ) where
  /-- The retained candidate output symbol. -/
  candidate : Option Bool
  /-- The requested bit of the three-bit indicator. -/
  remainder : Fin 3
  /-- The selected source microphase. -/
  phase : LayerGapConfigPhase k q
  /-- Whether each original slot number was zero. -/
  relay : Fin 2 → Bool
  /-- Fixed-width mode, buffer and state fields of each side. -/
  payload : Fin 2 → BussPayloadData k q
  /-- A marked-input query result for each position. -/
  probes : Fin 2 → Fin k → Option (HolzerTapeSym Bool)
  /-- Whether each position equals the initial coordinate. -/
  atOne : Fin 2 → Fin k → Bool
  /-- Equality and signed displacement flags for each coordinate pair. -/
  comparisons : Fin k → BussComparison

abbrev BussEdgeFields (k q : ℕ) :=
  Option Bool × Fin 3 × LayerGapConfigPhase k q × (Fin 2 → Bool) ×
    (Fin 2 → BussPayloadData k q) × (Fin 2 → Fin k → Option (HolzerTapeSym Bool)) ×
    (Fin 2 → Fin k → Bool) × (Fin k → BussComparison)

/-- The edge evaluator stores only finitely many flags and slot observations. -/
instance edgeControlDataFintype (k q : ℕ) : Fintype (BussEdgeData k q) := by
  classical
  letI : Fintype (Fin k → Option (HolzerTapeSym Bool)) := inferInstance
  letI : Fintype (Fin 2 → Fin k → Option (HolzerTapeSym Bool)) := inferInstance
  letI : Fintype (Fin k → Bool) := inferInstance
  letI : Fintype (Fin 2 → Fin k → Bool) := inferInstance
  letI : Fintype (Fin 2 → BussPayloadData k q) := inferInstance
  letI : Fintype (Fin k → BussComparison) := inferInstance
  letI : Fintype ((Fin 2 → Fin k → Bool) × (Fin k → BussComparison)) := inferInstance
  letI : Fintype ((Fin 2 → Fin k → Option (HolzerTapeSym Bool)) ×
    (Fin 2 → Fin k → Bool) × (Fin k → BussComparison)) := inferInstance
  letI : Fintype ((Fin 2 → BussPayloadData k q) × (Fin 2 → Fin k → Option (HolzerTapeSym Bool)) ×
    (Fin 2 → Fin k → Bool) × (Fin k → BussComparison)) := inferInstance
  letI : Fintype (BussEdgeFields k q) := inferInstance
  exact Fintype.ofEquiv (BussEdgeFields k q) {
    toFun := fun ⟨candidate, remainder, phase, relay, payload, probes, atOne, comparisons⟩ =>
      ⟨candidate, remainder, phase, relay, payload, probes, atOne, comparisons⟩
    invFun := fun data => ⟨data.candidate, data.remainder, data.phase, data.relay, data.payload,
      data.probes, data.atOne, data.comparisons⟩
    left_inv := by
      rintro ⟨candidate, remainder, phase, relay, payload, probes, atOne, comparisons⟩
      rfl
    right_inv := by
      intro data
      cases data
      rfl }

/-- Interpret one side's retained observations as a slot. -/
def bussEdgeSide {k q : ℕ} (data : BussEdgeData k q) (side : Fin 2) :
    Option (Fin 1 ⊕ BussSlotFields k q) :=
  let bits := (data.payload side).1.val
  bussSlotObservation (q := q) (data.relay side) (data.payload side).2.val
    (dyadicPayloadBuffer k bits) (dyadicPayloadMode bits) (data.probes side) (data.atOne side)

/-- The low mode-and-buffer scan, capped state scan and marked
coordinate reads provide the slot description of the original number. -/
theorem bussEdgeSide_correct {k q : ℕ} (w : List Bool) (data : BussEdgeData k q) (side : Fin 2)
    (j : Fin (dyadicConfigWidth k q w.length))
    (hrelay : data.relay side = decide (j.val = 0))
    (hlow : (data.payload side).1.val = (j.val - 1) % 2 ^ (k + 1))
    (hstate : (data.payload side).2.val = min q (dyadicPayloadState k w.length (j.val - 1)))
    (hprobe : data.probes side = fun i =>
      Agafonov.Closing.Holzer.markedQuery w (dyadicPayloadPosition k w.length (j.val - 1) i))
    (hone : data.atOne side = fun i => decide (dyadicPayloadPosition k w.length (j.val - 1) i = 1)) :
    bussEdgeSide data side = bussSlotDescription (dyadicConfigDecode k q w.length j) := by
  let v := j.val - 1
  have hb : dyadicPayloadBuffer k (v % 2 ^ (k + 1)) = dyadicPayloadBuffer k v := by
    funext i
    apply Fin.ext
    change bussBinaryField (1 + i.val) 1 (v % 2 ^ (k + 1)) = bussBinaryField (1 + i.val) 1 v
    exact bussBinaryField_truncate _ _ _ _ (by have := i.isLt; omega)
  have hm : dyadicPayloadMode (v % 2 ^ (k + 1)) = dyadicPayloadMode v := by
    apply Fin.ext
    exact bussBinaryField_truncate 0 1 (k + 1) v (by omega)
  unfold bussEdgeSide
  rw [hrelay, hstate, hprobe, hone, hlow, bussSlotObservation_state_cap, hb, hm]
  exact bussSlotObservation_numbered k q w j

def scanDisplacement (s : BussComparison) : HolzerDir → Bool
  | .left => s.downMatches && !s.downCarry
  | .stay => s.equal
  | .right => s.upMatches && !s.upCarry

/-- Interpret the ripple and equality flags when both slots have
positions. Other slot pairs have no position relations. -/
def bussEdgeDisplacement {k q : ℕ} (data : BussEdgeData k q) (i : Fin k) : HolzerDir → Bool :=
  match bussEdgeSide data 0, bussEdgeSide data 1 with
  | some (.inr _), some (.inr _) => scanDisplacement (data.comparisons i)
  | _, _ => fun _ => false

/-- In a read phase, return the letter observed at the selected
source coordinate. Restricted cases return the default zero bit. -/
def bussEdgeReadBit {k q : ℕ} (data : BussEdgeData k q) : Bool :=
  match data.phase, bussEdgeSide data 0 with
  | .read i, some (.inr _) =>
      match data.probes 0 i with
      | some (.letter b) => b
      | _ => false
  | _, _ => false

/-- The finite edge result from the two slot descriptions and the
coordinate and letter tests. -/
def bussEdgeDataBit {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (data : BussEdgeData k q) : Bool := by
  classical
  exact bussFiniteEdgeBit M det data.phase (bussEdgeSide data 0) (bussEdgeSide data 1)
    (decide (∀ i, bussEdgeDisplacement data i .stay = true))
    (bussEdgeDisplacement data) (bussEdgeReadBit data)

/-- The final state compares the requested indicator bit with the
original candidate symbol. -/
def bussEdgeDataAccept {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (data : BussEdgeData k q) : Bool :=
  decide ((layerGapCode (layerGapIndicator (bussEdgeDataBit M det data)))[data.remainder.val]? = data.candidate)

/-- A marked query at the selected coordinate supplies the same
read bit as the source phase table. -/
theorem bussEdgeReadBit_correct {k q : ℕ} (w : List Bool) (data : BussEdgeData k q)
    (s : Option (LayerGapConfigSlot k q w.length)) (hs : bussEdgeSide data 0 = bussSlotDescription s)
    (hprobe : ∀ c b mode, s = some (.inr (c, b, mode)) → ∀ i,
      data.probes 0 i = Agafonov.Closing.Holzer.markedQuery w (c.pos i).val) :
    bussEdgeReadBit data = (s.bind (layerGapPhaseQuery data.phase) |>.map (HolzerBPInput w)).getD false := by
  unfold bussEdgeReadBit
  rw [hs]
  cases s with
  | none => cases data.phase <;> rfl
  | some s =>
      cases s with
      | inl a => cases data.phase <;> rfl
      | inr s =>
          obtain ⟨c, b, mode⟩ := s
          cases hp : data.phase with
          | read i =>
              change (match data.probes 0 i with
                | some (.letter bit) => bit
                | _ => false) = layerGapReadBit (HolzerBPInput w) c i
              rw [hprobe c b mode rfl i]
              exact dyadicReadProbe_correct w c i
          | init => rfl
          | choose a => rfl
          | finish => rfl

/-- The two coordinate words and their paired scan give exactly the
position relations of the two decoded slots. -/
theorem bussEdgeDisplacement_correct {k q n : ℕ} (data : BussEdgeData k q)
    (s t : Option (LayerGapConfigSlot k q n)) (hs : bussEdgeSide data 0 = bussSlotDescription s)
    (ht : bussEdgeSide data 1 = bussSlotDescription t)
    (hscan : ∀ c d b v m p, s = some (.inr (c, b, m)) → t = some (.inr (d, v, p)) → ∀ i,
      ∃ pairs : List (Bool × Bool), data.comparisons i = pairs.foldl bussComparisonStep bussComparisonStart ∧
        bussLowValue (pairs.map Prod.fst) = (c.pos i).val ∧ bussLowValue (pairs.map Prod.snd) = (d.pos i).val) :
    bussEdgeDisplacement data = bussSlotMoves s t := by
  funext i dir
  unfold bussEdgeDisplacement
  rw [hs, ht]
  cases s with
  | none => cases t <;> rfl
  | some s =>
      cases s with
      | inl a => cases t <;> rfl
      | inr s =>
          cases t with
          | none => rfl
          | some t =>
              cases t with
              | inl a => rfl
              | inr t =>
                  obtain ⟨c, b, m⟩ := s
                  obtain ⟨d, v, p⟩ := t
                  obtain ⟨pairs, hq, hc, hd⟩ := hscan c d b v m p rfl rfl i
                  obtain ⟨heq, _, hup, hdown⟩ := bussComparison_spec pairs
                  rw [hc, hd] at heq hup hdown
                  apply Bool.eq_iff_iff.mpr
                  change scanDisplacement (data.comparisons i) dir = true ↔ _
                  rw [hq]
                  simp only [bussSlotMoves, decide_eq_true_iff]
                  cases dir with
                  | left =>
                      change _ ↔ (d.pos i).val + 1 = (c.pos i).val
                      exact hdown.trans eq_comm
                  | stay =>
                      change _ ↔ (d.pos i).val = (c.pos i).val
                      exact heq.trans eq_comm
                  | right =>
                      change _ ↔ (d.pos i).val = (c.pos i).val + 1
                      exact hup

/-- Once the scans supply the decoded observations, the final
controller tests exactly the indexed edge indicator. -/
theorem bussEdgeDataBit_correct {k q n : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (x : Fin n → Bool) (data : BussEdgeData k q) (u v : Fin (dyadicConfigWidth k q n))
    (hs : bussEdgeSide data 0 = bussSlotDescription (dyadicConfigDecode k q n u))
    (ht : bussEdgeSide data 1 = bussSlotDescription (dyadicConfigDecode k q n v))
    (hm : bussEdgeDisplacement data = bussSlotMoves (dyadicConfigDecode k q n u) (dyadicConfigDecode k q n v))
    (hb : bussEdgeReadBit data = ((dyadicConfigDecode k q n u).bind (layerGapPhaseQuery data.phase) |>.map x).getD false) :
    bussEdgeDataBit M det data = dyadicConfigEdge (dyadicConfigEmbedding k q n) M det x data.phase u v := by
  unfold bussEdgeDataBit
  rw [hs, ht, hm, hb]
  exact bussFiniteEdge_numbered M det x data.phase u v


end

end Agafonov.Closing.Holzer2
