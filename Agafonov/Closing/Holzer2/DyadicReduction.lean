module
public import Agafonov.Closing.Holzer2.DyadicConfigCodes
public import Agafonov.Closing.Holzer2.DyadicConfigWord
public import Agafonov.Holzer.HeadsToLogspace
@[expose] public section

/-!
# Canonical binary layout for the configuration reduction

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Fixed-width configuration fields and dyadic token strides give a
polynomial reduction to the original layered language. A local
random-access symbol machine is the remaining supplier for logtime.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

private theorem dyadicWidth_two (k q n : ℕ) : 2 ≤ dyadicConfigWidth k q n := by
  rw [dyadicConfigWidth_pow]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 1 + _ + _ by omega)

/-- Configuration-graph encoding with dyadic row and layer strides
(Holzer, Lemma 7). -/
def dyadicReductionWord {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) : List Bool :=
  dyadicConfigWord (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w)
    (.init :: layerGapRounds k q (dyadicConfigWidth k q w.length))

/-- The dyadic word reduces blocked-final acceptance to the fixed
two-head accessibility language (Holzer, Lemma 7). -/
theorem dyadicReductionWord_correct {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (hdet : det = true → HolzerDeterministic M.instruction) (w : List Bool) :
    HolzerUniformAccepts M w ↔ dyadicReductionWord M det w ∈ HolzerLayerGap det :=
  (dyadicConfigWord_correct M det w (dyadicConfigEmbedding k q w.length) _
    (dyadicWidth_two k q w.length) (dyadicConfigEmbedding_accept k q w.length)
    hdet (dyadicConfigWidth_covers k q w.length)).symm

/-- Exact polynomial length of the serialized dyadic word. -/
theorem dyadicReductionWord_length {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) :
    let B := dyadicConfigWidth k q w.length
    (dyadicReductionWord M det w).length =
      3 * ((B * layerGapMacroLength k q + 1) * (2 * B ^ 2) + (B + 2)) := by
  unfold dyadicReductionWord dyadicConfigWord dyadicConfigInstance
  rw [dyadicLayerWord_length (dyadicWidth_two k q w.length), dyadicLayerStride_eq,
    List.length_cons, layerGapRounds_length]

/-- Polynomial growth of the dyadic reduction (Buss, §3). -/
theorem dyadicReductionWord_polynomial {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) :
    ∃ C : ℕ, 0 < C ∧ ∀ w, (dyadicReductionWord M det w).length ≤ C * (w.length + 1) ^ (k * 3) := by
  let H := layerGapMacroLength k q
  let P := 2 * (dyadicStateCap q * 8 ^ k) * (2 ^ k * 2)
  refine ⟨3 * ((H + 1) * 2 + 2) * P ^ 3, by unfold P dyadicStateCap; positivity, ?_⟩
  intro w
  let B := dyadicConfigWidth k q w.length
  have hB : 2 ≤ B := dyadicWidth_two k q w.length
  have hb : B ≤ P * (w.length + 1) ^ k := dyadicConfigWidth_polynomial k q w.length
  have hd : B * H + 1 ≤ (H + 1) * B := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm H B]
    omega
  have hB3 : B ≤ B ^ 3 := by
    calc
      _ = B ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : B + 2 ≤ 2 * B ^ 3 := by omega
  rw [dyadicReductionWord_length]
  change 3 * ((B * H + 1) * (2 * B ^ 2) + (B + 2)) ≤ _
  calc
    _ ≤ 3 * (((H + 1) * B) * (2 * B ^ 2) + 2 * B ^ 3) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hd) ht)
    _ = 3 * ((H + 1) * 2 + 2) * B ^ 3 := by ring
    _ ≤ 3 * ((H + 1) * 2 + 2) * (P * (w.length + 1) ^ k) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by
      rw [mul_pow, ← pow_mul]
      ring

/-- A Buss symbol machine for the dyadic word supplies the remaining
canonical-address obligation (Holzer, Lemma 7). -/
theorem canonicalLemmaSeven_of_dyadicSymbols
    (h : ∀ k q (M : HolzerMachine Bool k q) det,
      0 < k → (det = true → HolzerDeterministic M.instruction) →
      HolzerCanonicalDLogtimeReduction (dyadicReductionWord M det)) :
    HolzerCanonicalLogtimeLemmaSevenStatement := by
  intro det
  have hway := holzerLayerGap_oneWay det
  have htwo := holzerUniformClass_oneWay_subset 2 det hway
  refine ⟨hway, ?_, ?_⟩
  · cases det
    · exact holzerHeadsToLogspace_holds.2 2 (by decide) htwo
    · exact holzerHeadsToLogspace_holds.1 2 (by decide) htwo
  · intro A hA
    have hm : ∃ k, 0 < k ∧ A ∈ HolzerUniformClass Bool k det false := by
      cases det
      · exact holzerLogspaceToHeads_holds.2 A hA
      · exact holzerLogspaceToHeads_holds.1 A hA
    obtain ⟨k, hk, _, _, _, q, M, hdet, _, hl⟩ := hm
    refine ⟨dyadicReductionWord M det, h k q M det hk hdet, fun w => ?_⟩
    rw [← hl]
    exact dyadicReductionWord_correct M det hdet w


end

end Agafonov.Closing.Holzer2
