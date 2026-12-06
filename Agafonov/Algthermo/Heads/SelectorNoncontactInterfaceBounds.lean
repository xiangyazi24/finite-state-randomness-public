module
public import Agafonov.Algthermo.Heads.SelectorNoncontactStage
@[expose] public section

/-!
# Finite union of all noncontact block capital tests

The actual stage capital bound of *Selection-based multi-head
Kamae–Weiss* (§3.14.15) guesses only finite entrance and exit
controls, rank and physical addresses, and the incoming gambler
configuration. The source words and old corridor are integrated
inside each fixed interface test.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

/-- Three selector controls, incoming gambler state and positions,
and fourteen physical/rank coordinates describe the fixed test. -/
structure SelectorNoncontactInterface (q r k H : ℕ) where
  /-- Source, front and source exit controls. -/
  controls : Fin 3 → Fin q
  /-- Incoming gambler state. -/
  gamblerState : Fin r
  /-- All incoming gambler trailing positions. -/
  gamblerPositions : Fin k → Fin (H+2)
  /-- Source endpoints, target coordinates, stage and copy schedule,
      ranks and trailer coordinates. -/
  coordinates : Fin 14 → Fin (H+2)
  deriving Fintype

/-- The interface count is polynomial in the physical horizon. -/
theorem selectorNoncontactInterface_card (q r k H : ℕ) :
    Fintype.card (SelectorNoncontactInterface q r k H) = q^3*r*(H+2)^(k+14) := by
  let e : SelectorNoncontactInterface q r k H ≃ (Fin 3 → Fin q) × Fin r × (Fin k → Fin (H+2)) × (Fin 14 → Fin (H+2)) :=
    ⟨fun θ => (θ.controls,θ.gamblerState,θ.gamblerPositions,θ.coordinates),
      fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,fun θ => by cases θ; rfl,fun p => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add]
  ac_rfl

/-- The exact matching event for one finite noncontact interface. -/
def selectorNoncontactInterfaceBad {q r k : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (u : List (Fin 2)) (H : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (T : ℝ)
    (θ : SelectorNoncontactInterface q r k H) : Set (ℕ → Fin 2) :=
  let a := (θ.coordinates 0).val
  let c := (θ.coordinates 1).val
  let t := (θ.coordinates 2).val
  let L := (θ.coordinates 3).val
  let left := (θ.coordinates 4).val
  let first := (θ.coordinates 5).val
  let last := (θ.coordinates 6).val
  let lag := (θ.coordinates 7).val
  let r₀ := (θ.coordinates 8).val
  let r₁ := (θ.coordinates 9).val
  let exitRank := (θ.coordinates 10).val
  let sourceTail := (θ.coordinates 11).val
  let frontTail := (θ.coordinates 12).val
  let exitTail := (θ.coordinates 13).val
  let p := fun i => (θ.gamblerPositions i).val
  {raw | corridorStageStart K (j+1) ≤ a ∧ a ≤ c ∧ c ≤ corridorStageStart K (j+1)+corridorStageWidth K (j+1)/2 ∧
    corridorStageStart K (j+1)+corridorStageWidth K (j+1)/2 ≤ t ∧
    t+L ≤ corridorStageStart K (j+1)+corridorStageWidth K (j+1) ∧ lag ≤ first ∧ first ≤ r₁/2 ∧
    r₀ = 2*(r₁/2-lag) ∧ (∀ i, p i+L < a ∨ c ≤ p i) ∧
    (let x := selectorGatedTape R K M P u raw;
      SelectorHoleMatch R K M P j x a c t L left first last lag r₀ r₁ exitRank
        (θ.controls 0) (θ.controls 1) (θ.controls 2) sourceTail frontTail exitTail ∧
      T ≤ (blockTrace G (prefixList x t) θ.gamblerState p (prefixList (fun i => x (t+i)) L)).factors.prod)}

/-- The uniform bad-event bound for every actual noncontact block
of the stage, without conditioning on its matching interface. -/
theorem selectorNoncontactInterfaceBad_bound {q r k : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2))
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (H : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (T : ℝ) (hT : 0 < T) :
    fairRootLaw ℕ (⋃ θ : SelectorNoncontactInterface q r k H, selectorNoncontactInterfaceBad R K M P j u H G T θ) ≤
      ((q : ℝ≥0∞)^3*(r : ℝ≥0∞))*((H+2 : ℕ) : ℝ≥0∞)^(k+14)*ENNReal.ofReal (1/T) := by
  have hrow (θ : SelectorNoncontactInterface q r k H) :
      fairRootLaw ℕ (selectorNoncontactInterfaceBad R K M P j u H G T θ) ≤ ENNReal.ofReal (1/T) := by
    let E := selectorNoncontactInterfaceBad R K M P j u H G T θ
    by_cases h : E.Nonempty
    · obtain ⟨raw,hraw⟩ := h
      obtain ⟨ha,hac,hc,ht,hH,hlag,hfirst,hr,haway,hmatch⟩ := hraw
      apply selectorNoncontactStage_tail R K M P j hM hK u hu
        (θ.coordinates 0).val (θ.coordinates 1).val (θ.coordinates 2).val (θ.coordinates 3).val
        (θ.coordinates 4).val (θ.coordinates 5).val (θ.coordinates 6).val (θ.coordinates 7).val
        (θ.coordinates 8).val (θ.coordinates 9).val (θ.coordinates 10).val
        (θ.controls 0) (θ.controls 1) (θ.controls 2) (θ.coordinates 11).val (θ.coordinates 12).val (θ.coordinates 13).val
        ha hac hc ht hH hlag hfirst hr G θ.gamblerState (fun i => (θ.gamblerPositions i).val) haway T hT E
      intro raw hraw
      exact hraw.2.2.2.2.2.2.2.2.2
    · change fairRootLaw ℕ E ≤ ENNReal.ofReal (1/T)
      rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact zero_le
  calc
    _ ≤ ∑ θ : SelectorNoncontactInterface q r k H, fairRootLaw ℕ
      (selectorNoncontactInterfaceBad R K M P j u H G T θ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _θ : SelectorNoncontactInterface q r k H, ENNReal.ofReal (1/T) := Finset.sum_le_sum (fun θ _ => hrow θ)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,selectorNoncontactInterface_card,Nat.cast_mul,Nat.cast_pow]

end
end Agafonov.Algthermo.Heads
