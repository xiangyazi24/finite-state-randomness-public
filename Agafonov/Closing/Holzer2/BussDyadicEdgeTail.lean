module
public import Agafonov.Closing.Holzer2.BussEdgeRun
public import Agafonov.Closing.Holzer2.BussEdgeTarget
public import Agafonov.Closing.Holzer2.BussDyadicDispatch
public import Agafonov.Closing.Holzer2.BussDyadicProjection
public import Agafonov.Closing.Holzer2.BussMountedAddressDecode
public import Agafonov.Closing.Holzer2.BussSymbolTail
@[expose] public section

/-!
# Finite-control evaluation after symbol dispatch

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Structural tokens terminate immediately. Numbered edge tests retain
the finite observations and run the coordinate program.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The initial finite observations of an edge test. -/
def bussDyadicEdgeSeed (k q : ℕ) : Bool × BussEdgeData k q :=
  (false, ⟨none, 0, .init, fun _ => false, fun _ => (0, 0), fun _ _ => none,
    fun _ _ => false, fun _ => bussComparisonStart⟩)

/-- The configured dyadic edge stage sequence. -/
abbrev bussDyadicEdgeProgram {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) :=
  bussEdgeProgram (bussCanonicalEdgePlacement k) M det (bussDyadicEdgeSeed k q)

/-- Initialize the edge control from decoded slot metadata. -/
def bussDyadicEdgeData (k q : ℕ)
    (row column : BussFieldMetadata) (candidate : Option Bool) (rem : Fin 3)
    (phase : LayerGapConfigPhase k q) (shift : Bool) : BussEdgeMemory k q :=
  let relayTarget := if shift then !column.high && decide (column.lowValue.val = 1) else column.isZero
  (shift, { (bussDyadicEdgeSeed k q).2 with
    candidate := candidate
    remainder := rem
    phase := phase
    relay := ![row.isZero, relayTarget] })

/-- Enter the edge program with the decoded metadata. -/
def bussDyadicEdgeStart {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (row column : BussFieldMetadata) (candidate : Option Bool) (rem : Fin 3)
    (phase : LayerGapConfigPhase k q) (shift : Bool) : Fin (bussDyadicEdgeProgram M det).control :=
  (bussDyadicEdgeProgram M det).enter candidate (bussDyadicEdgeData k q row column candidate rem phase shift)

/-- The mathematical edge indicator selected by the two decoded fields. -/
def bussDyadicEdgeFn {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (w row col : List Bool)
    (hr : bussLowValue row < dyadicConfigWidth k q w.length) (phase : LayerGapConfigPhase k q)
    (shift : Bool) : Bool :=
  dyadicEdgeAt (dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w)
    phase ⟨bussLowValue row, hr⟩) (if shift then bussLowValue col - 1 else bussLowValue col)

/-- The edge workspace together with its decoded finite observations. -/
def bussDyadicEdgeInput {k q : ℕ} (row col : List Bool) (candidate : Option Bool)
    (rem : Fin 3) (phase : LayerGapConfigPhase k q) (shift : Bool)
    (heads : Fin ((11 + 2 * k) + 2) → ℕ)
    (cells : Fin ((11 + 2 * k) + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k) :=
  ⟨bussDyadicEdgeData k q (bussFieldMetadata row) (bussFieldMetadata col) candidate rem phase shift, heads, cells⟩

/-- Execute the selected structural token or numbered edge with its logarithmic time bound. -/
theorem bussDyadicSymbolTail_run {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w row col : List Bool) (time : ℕ) (candidate : Option Bool) (rem : Fin 3) (overflow : Bool)
    (action : BussSymbolAction k q) (hk : 0 < k)
    (heads : Fin ((11 + 2 * k) + 2) → ℕ)
    (cells : Fin ((11 + 2 * k) + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hinput : ∀ (phase : LayerGapConfigPhase k q) (shift : Bool),
      BussEdgeInput w row col (bussDyadicEdgeInput row col candidate rem phase shift heads cells))
    (hr : bussLowValue row < dyadicConfigWidth k q w.length)
    (htarget : ∀ (phase : LayerGapConfigPhase k q) (shift : Bool), action = .edge phase shift →
      let v := if shift then bussLowValue col - 1 else bussLowValue col
      v < dyadicConfigWidth k q w.length ∧ bussLowValue col = v + shift.toNat ∧
        (bussDyadicEdgeData k q (bussFieldMetadata row) (bussFieldMetadata col) candidate rem phase shift).2.relay 1 =
          decide (v = 0)) :
    let G := (bussDyadicEdgeProgram M det).routine
    let R := bussSymbolTail G
    let choose := bussDyadicEdgeStart M det (bussFieldMetadata row) (bussFieldMetadata col)
    let start : HolzerLogtimeConfig R.toMachine :=
      ⟨bussSymbolTailStart G choose candidate rem overflow action, heads, cells⟩
    ∃ steps z, steps ≤ 2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1) ∧
      bussContinue R.toMachine w time (some start) steps = some z ∧
      holzerLogtimeAction R.toMachine w (time + steps) z = none ∧
      (R.accept z.state = true ↔
        (if overflow then none else bussSymbolActionBit action rem (bussDyadicEdgeFn M det w row col hr)) =
          candidate) := by
  let E := bussDyadicEdgeProgram M det
  let G := E.routine
  let R := bussSymbolTail G
  let choose := bussDyadicEdgeStart M det (bussFieldMetadata row) (bussFieldMetadata col)
  cases overflow
  case true =>
    let z : HolzerLogtimeConfig R.toMachine :=
      ⟨bussSymbolTailStart G choose candidate rem true (.token none), heads, cells⟩
    have hz := bussSymbolTail_token G choose candidate rem true none w time heads cells
    refine ⟨0, z, Nat.zero_le _, rfl, ?_, ?_⟩
    · exact hz.1
    · exact hz.2
  case false =>
    cases action with
    | token value =>
      let z : HolzerLogtimeConfig R.toMachine :=
        ⟨bussSymbolTailStart G choose candidate rem false (.token value), heads, cells⟩
      have hz := bussSymbolTail_token G choose candidate rem false value w time heads cells
      refine ⟨0, z, Nat.zero_le _, rfl, ?_, ?_⟩
      · exact hz.1
      · exact hz.2
    | edge phase shift =>
      let v := if shift then bussLowValue col - 1 else bussLowValue col
      let before := bussDyadicEdgeInput row col candidate rem phase shift heads cells
      obtain ⟨hv, hc, hrelay⟩ := htarget phase shift rfl
      let slots : Fin 2 → Fin (dyadicConfigWidth k q w.length) := ![⟨bussLowValue row, hr⟩, ⟨v, hv⟩]
      have hrly (s : Fin 2) : before.data.2.relay s = decide ((slots s).val = 0) := by
        fin_cases s
        · exact (bussFieldMetadata_spec row).1
        · exact hrelay
      obtain ⟨steps, z, ht, hz, hb, ha⟩ := bussCanonicalEdgeProgram_run M det (bussDyadicEdgeSeed k q)
        w row col time candidate hk before (hinput phase shift) slots rfl hc hrly rfl
      have hz' : bussContinue G.toMachine w time (some (bussStageSequenceEntry E candidate before)) steps = some z := hz
      have hm := bussSymbolTailEdge_continue G w time steps (some (bussStageSequenceEntry E candidate before))
      rw [hz'] at hm
      have hstop := bussSymbolTailEdge_exit G w (time + steps) z
      refine ⟨steps, bussSymbolTailEdge G z, ht, hm, hstop.1.mpr hb, ?_⟩
      rw [hstop.2, ha]
      change _ = candidate ↔
        (layerGapCode (layerGapIndicator (bussDyadicEdgeFn M det w row col hr phase shift)))[rem.val]? = candidate
      unfold bussDyadicEdgeFn dyadicEdgeAt
      rewrite [dite_eq_left hv]
      have hphase : before.data.2.phase = phase := rfl
      have hslot0 : slots 0 = ⟨bussLowValue row, hr⟩ := rfl
      have hslot1 : slots 1 = ⟨v, hv⟩ := rfl
      have hedge : dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w)
          before.data.2.phase (slots 0) (slots 1) =
        dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w)
          phase ⟨bussLowValue row, hr⟩ ⟨v, hv⟩ := by
        rw [hphase, hslot0, hslot1]
      have hrem : before.data.2.remainder = rem := rfl
      rewrite [hedge, hrem]
      rfl


end

end Agafonov.Closing.Holzer2
