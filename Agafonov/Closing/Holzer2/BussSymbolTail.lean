module
public import Agafonov.Closing.Holzer2.BussFieldFlags
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-!
# Choose a structural symbol or a numbered edge

Holzer (2002), Lemma 7. Once the finite address fields have been
scanned, the suffix can stop with a structural bit or run the
selected local edge predicate on the same tapes.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

variable {t d k q : ℕ}

def symbolTailCode (d : ℕ) : Bool ⊕ Fin d ≃ Fin (Fintype.card (Bool ⊕ Fin d)) :=
  Fintype.equivFin _

/-- Lift an edge predicate to a control that can also be stopped
with a supplied answer. -/
def bussSymbolTail (G : BussRoutine 1 t d) : BussRoutine 1 t (Fintype.card (Bool ⊕ Fin d)) where
  start := fun _ => symbolTailCode d (.inl false)
  accept := fun q => match (symbolTailCode d).symm q with
    | .inl ok => ok
    | .inr s => G.accept s
  query := fun q => match (symbolTailCode d).symm q with
    | .inl _ => false
    | .inr s => G.query s
  next := fun q seen response => match (symbolTailCode d).symm q with
    | .inl _ => none
    | .inr s => (G.next s seen response).map (fun (s', act) => (symbolTailCode d (.inr s'), act))

/-- The capped address determines blank on overflow. Otherwise either
return the selected structural bit or dispatch to the edge predicate. -/
def bussSymbolTailStart (G : BussRoutine 1 t d)
    (choose : Option Bool → Fin 3 → LayerGapConfigPhase k q → Bool → Fin d)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) (action : BussSymbolAction k q) :
    Fin (bussSymbolTail G).toMachine.control :=
  symbolTailCode d <| if overflow then .inl (decide (none = candidate))
    else match action with
    | .token value => .inl (decide (value.bind (fun token => (layerGapCode token)[rem.val]?) = candidate))
    | .edge phase shift => .inr (choose candidate rem phase shift)

/-- Lift the local edge configuration keeping the tape placement. -/
def bussSymbolTailEdge (G : BussRoutine 1 t d) (z : HolzerLogtimeConfig G.toMachine) :
    HolzerLogtimeConfig (bussSymbolTail G).toMachine :=
  ⟨symbolTailCode d (.inr z.state), z.head, z.cells⟩

private theorem tailEdge_action (G : BussRoutine 1 t d) (w : List Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine) :
    holzerLogtimeAction (bussSymbolTail G).toMachine w time (bussSymbolTailEdge G z) =
      (holzerLogtimeAction G.toMachine w time z).map (fun (q, act) => (symbolTailCode d (.inr q), act)) := by
  simp only [holzerLogtimeAction, bussSymbolTail, bussSymbolTailEdge, BussRoutine.toMachine, Equiv.symm_apply_apply]

/-- The lifted edge stage runs for exactly the local predicate's
duration and at the same absolute times. -/
theorem bussSymbolTailEdge_continue (G : BussRoutine 1 t d) (w : List Bool) (time steps : ℕ)
    (z : Option (HolzerLogtimeConfig G.toMachine)) :
    bussContinue (bussSymbolTail G).toMachine w time (z.map (bussSymbolTailEdge G)) steps =
      (bussContinue G.toMachine w time z steps).map (bussSymbolTailEdge G) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      change (bussContinue (bussSymbolTail G).toMachine w time (z.map (bussSymbolTailEdge G)) steps).bind
          (bussStep (bussSymbolTail G).toMachine w (time + steps)) =
        ((bussContinue G.toMachine w time z steps).bind (bussStep G.toMachine w (time + steps))).map
          (bussSymbolTailEdge G)
      rw [ih]
      cases bussContinue G.toMachine w time z steps with
      | none => rfl
      | some u =>
          simp only [Option.map_some, Option.bind_some, bussStep, tailEdge_action]
          cases holzerLogtimeAction G.toMachine w (time + steps) u with
          | none => rfl
          | some a =>
              obtain ⟨s, act⟩ := a
              rfl

/-- The lifted edge predicate blocks exactly when the original
predicate blocks, with the same answer. -/
theorem bussSymbolTailEdge_exit (G : BussRoutine 1 t d) (w : List Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine) :
    (holzerLogtimeAction (bussSymbolTail G).toMachine w time (bussSymbolTailEdge G z) = none ↔
      holzerLogtimeAction G.toMachine w time z = none) ∧
      (bussSymbolTail G).accept (bussSymbolTailEdge G z).state = G.accept z.state := by
  constructor
  · rw [tailEdge_action]
    cases holzerLogtimeAction G.toMachine w time z <;> simp
  · simp only [bussSymbolTail, bussSymbolTailEdge, Equiv.symm_apply_apply]

/-- Overflow and structural tokens block at their entry. The
acceptance bit compares the actual symbol with the candidate. -/
theorem bussSymbolTail_token (G : BussRoutine 1 t d)
    (choose : Option Bool → Fin 3 → LayerGapConfigPhase k q → Bool → Fin d)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) (value : Option LayerGapToken)
    (w : List Bool) (time : ℕ) (head : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    let z : HolzerLogtimeConfig (bussSymbolTail G).toMachine :=
      ⟨bussSymbolTailStart G choose candidate rem overflow (.token value), head, cells⟩
    holzerLogtimeAction (bussSymbolTail G).toMachine w time z = none ∧
      ((bussSymbolTail G).accept z.state = true ↔
        (if overflow then none else value.bind (fun token => (layerGapCode token)[rem.val]?)) = candidate) := by
  cases overflow <;> simp [holzerLogtimeAction, bussSymbolTail, bussSymbolTailStart]


end

end Agafonov.Closing.Holzer2
