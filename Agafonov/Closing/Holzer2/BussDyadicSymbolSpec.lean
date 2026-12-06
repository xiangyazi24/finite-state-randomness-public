module
public import Agafonov.Closing.Holzer2.BussTokenDispatch
public import Agafonov.Closing.Holzer2.DyadicReduction
@[expose] public section

/-!
# Symbol lookup for the dyadic word

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The finite grammar tests select a structural token or an edge indicator.
Division by three then selects the requested bit of that token.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

def reductionPhases (k q n : ℕ) : List (LayerGapConfigPhase k q) :=
  .init :: layerGapRounds k q (dyadicConfigWidth k q n)

theorem reductionPhases_length (k q n : ℕ) :
    (reductionPhases k q n).length = dyadicConfigWidth k q n * layerGapMacroLength k q + 1 := by
  simp only [reductionPhases, List.length_cons, layerGapRounds_length]

/-- The phase selected by the numerical layer of the dyadic layout. -/
def bussDyadicPhase {k q n : ℕ}
    (l : Fin (dyadicConfigWidth k q n * layerGapMacroLength k q + 1)) : LayerGapConfigPhase k q :=
  (reductionPhases k q n).get (l.cast (reductionPhases_length k q n).symm)

/-- The edge table on consecutive numbered layers of the dyadic reduction. -/
def bussDyadicEdgeAt {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (w : List Bool)
    (l : Fin (dyadicConfigWidth k q w.length * layerGapMacroLength k q + 1)) :
    Fin (dyadicConfigWidth k q w.length) → Fin (dyadicConfigWidth k q w.length) → Bool :=
  dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w) (bussDyadicPhase l)

/-- At layer zero the edge table uses initialization. Other layers
select one entry from the fixed list of macro phases. -/
theorem bussDyadicPhaseAt {k q n : ℕ}
    (l : Fin (dyadicConfigWidth k q n * layerGapMacroLength k q + 1)) :
    some (bussDyadicPhase l) =
      if l.val = 0 then some .init
      else (layerGapMacroPhases k q)[(l.val - 1) % layerGapMacroLength k q]? := by
  have hl : l.val < (reductionPhases k q n).length := by
    rw [reductionPhases_length]
    exact l.isLt
  have he := dyadicLayerPhase_lookup k q (dyadicConfigWidth k q n) l.val l.isLt
  change (reductionPhases k q n)[l.val]? = _ at he
  rw [List.getElem?_eq_getElem hl] at he
  exact he

/-- A finite phase lookup selects the actual numbered edge table. -/
theorem bussDyadicEdgeAt_phase {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) (l : Fin (dyadicConfigWidth k q w.length * layerGapMacroLength k q + 1))
    (phase : LayerGapConfigPhase k q)
    (h : (if l.val = 0 then some .init
      else (layerGapMacroPhases k q)[(l.val - 1) % layerGapMacroLength k q]?) = some phase) :
    bussDyadicEdgeAt M det w l =
      dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w) phase := by
  unfold bussDyadicEdgeAt
  rw [Option.some.inj ((bussDyadicPhaseAt l).trans h)]

/-- The quotient's three fields select a token, and the remainder
selects its bit. The same equation returns blank beyond the word. -/
theorem bussDyadicSymbol_lookup {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) (z : ℕ) (rem : Fin 3) :
    let B := dyadicConfigWidth k q w.length
    let S := dyadicLayerStride B
    let R := dyadicRowStride B
    (dyadicReductionWord M det w)[3 * z + rem.val]? =
      (bussDispatchedToken (bussDyadicEdgeAt M det w) (z / S) (z % S / R) (z % S % R)).bind
        (fun token => (layerGapCode token)[rem.val]?) := by
  let B := dyadicConfigWidth k q w.length
  let H := layerGapMacroLength k q
  let phases := reductionPhases k q w.length
  let E := dyadicConfigEmbedding k q w.length
  let source := HolzerBPInput w
  let edge : Fin phases.length → Fin B → Fin B → Bool :=
    fun i => dyadicConfigEdge E M det source (phases.get i)
  have hlen : phases.length = B * H + 1 := reductionPhases_length k q w.length
  have hB : 2 ≤ B := by
    dsimp [B]
    rw [dyadicConfigWidth_pow]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 1 + _ + _ by omega)
  have hH : 0 < H := by simp [H, layerGapMacroLength]
  have hdiv : (3 * z + rem.val) / 3 = z := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      Nat.div_eq_of_lt rem.isLt, Nat.zero_add]
  have hmod : (3 * z + rem.val) % 3 = rem.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rem.isLt]
  have htag : dyadicConfigTag E = fun i => decide (i.val = 0) := by
    funext i
    have hz : (E layerGapAcceptSlot).val = 0 := dyadicConfigEmbedding_accept k q w.length
    simp only [dyadicConfigTag, Fin.ext_iff, hz]
  change (dyadicLayerInstance edge (dyadicConfigTag E)).word[3 * z + rem.val]? = _
  rw [dyadicLayerWord_lookup hB, hdiv, hmod, htag, bussDispatchedToken_correct hB hH]
  have he : ∀ j : Fin phases.length, edge j = bussDyadicEdgeAt M det w (j.cast hlen) := by
    intro j
    have hj : (j.cast hlen).cast (reductionPhases_length k q w.length).symm = j := Fin.ext rfl
    exact congrArg (fun i => dyadicConfigEdge E M det source (phases.get i)) hj.symm
  refine congrArg (fun tok : Option LayerGapToken => tok.bind (fun token => (layerGapCode token)[rem.val]?)) ?_
  unfold dyadicLayerTokenAt
  by_cases hl : z / dyadicLayerStride B < phases.length
  · have hl' : z / dyadicLayerStride B < B * H + 1 := hlen ▸ hl
    rw [dite_eq_left hl, dite_eq_left hl']
    by_cases hr : z % dyadicLayerStride B / dyadicRowStride B < B
    · let j : Fin phases.length := ⟨z / dyadicLayerStride B, hl⟩
      let j' : Fin (B * H + 1) := ⟨z / dyadicLayerStride B, hl'⟩
      have hj : j.cast hlen = j' := Fin.ext rfl
      have hedge : edge j = bussDyadicEdgeAt M det w j' :=
        (he j).trans (congrArg (bussDyadicEdgeAt M det w) hj)
      have htoken := congrArg (fun edges : Fin B → Fin B → Bool => some (dyadicRowTokenAt
        (edges ⟨z % dyadicLayerStride B / dyadicRowStride B, hr⟩)
        (z % dyadicLayerStride B / dyadicRowStride B)
        (z % dyadicLayerStride B % dyadicRowStride B))) hedge
      simpa only [dite_eq_left hr] using htoken
    · simp only [dite_eq_right hr]
  · have hl' : ¬ z / dyadicLayerStride B < B * H + 1 := hlen ▸ hl
    rw [dite_eq_right hl, dite_eq_right hl', hlen]


end

end Agafonov.Closing.Holzer2
