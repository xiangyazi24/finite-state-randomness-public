module
public import Agafonov.Holzer.LayerGapProjectionIndexed
public import Agafonov.Holzer.LayerGapLanguageEq
public import Agafonov.Holzer.HeadReverseHalf
@[expose] public section

/-! # Lemma 7 from numerical indexability

Holzer (2002), Lemma 7. The target languages are fixed for each flag;
the reduction varies with the source head machine. -/

namespace Agafonov.Holzer

open Logspace

/-- Uniform configuration graph reduction, with the only remaining
supplier being numerical indexability (Holzer, Lemma 7). -/
theorem holzerHeads_layerProjection (h : HolzerIndexedArithmeticStatement)
    {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (hdet : det = true → HolzerDeterministic M.instruction) :
    ∃ f ∈ HolzerIndexedProjectionRed,
      ∀ w, HolzerUniformAccepts M w ↔ f w ∈ HolzerLayerGap det := by
  exact ⟨layerGapConfigWord M det,
    layerGapConfigWord_indexedProjection h M det,
    fun w => (layerGapConfig_correct M det w hdet).symm⟩

/-- Every language in the indicated two-way head class reduces to
the corresponding fixed layered language (Holzer, Lemma 7). -/
theorem holzerUniformClass_layerProjection
    (h : HolzerIndexedArithmeticStatement) {k : ℕ}
    (det : Bool) (A : Set (List Bool))
    (ha : A ∈ HolzerUniformClass Bool k det false) :
    ∃ f ∈ HolzerIndexedProjectionRed,
      ∀ w, w ∈ A ↔ f w ∈ HolzerLayerGap det := by
  obtain ⟨_hfin, _hne, _hk, q, M, hdet, _how, hA⟩ := ha
  obtain ⟨f, hf, he⟩ := holzerHeads_layerProjection h M det hdet
  refine ⟨f, hf, ?_⟩
  intro w
  rw [← hA]
  exact he w

/-- Deterministic logspace reduces to the degree-one graph language (Holzer, Lemma 7). -/
theorem holzerLogspaceL_layerProjection
    (h : HolzerIndexedArithmeticStatement)
    (A : Set (List Bool)) (ha : A ∈ LogspaceL) :
    ∃ f ∈ HolzerIndexedProjectionRed,
      ∀ w, w ∈ A ↔ f w ∈ HolzerLayerGap true := by
  obtain ⟨k, _hk, hA⟩ := holzerLogspaceToHeads_holds.1 A ha
  exact holzerUniformClass_layerProjection h true A hA

/-- Nondeterministic logspace reduces to the degree-two graph language (Holzer, Lemma 7). -/
theorem holzerLogspaceNL_layerProjection
    (h : HolzerIndexedArithmeticStatement)
    (A : Set (List Bool)) (ha : A ∈ LogspaceNL) :
    ∃ f ∈ HolzerIndexedProjectionRed,
      ∀ w, w ∈ A ↔ f w ∈ HolzerLayerGap false := by
  obtain ⟨k, _hk, hA⟩ := holzerLogspaceToHeads_holds.2 A ha
  exact holzerUniformClass_layerProjection h false A hA

/-- Exact frozen Lemma 7, conditional only on the arithmetic suppliers (Holzer, Lemma 7). -/
theorem holzerLemmaSeven_of_indexed (h : HolzerIndexedArithmeticStatement) :
    HolzerLemmaSevenStatement HolzerIndexedProjectionRed := by
  constructor
  · exact ⟨HolzerLayerGap true, holzerLayerGap_oneWay true,
      holzerLogspaceL_layerProjection h⟩
  · exact ⟨HolzerLayerGap false, holzerLayerGap_oneWay false,
      holzerLogspaceNL_layerProjection h⟩

end Agafonov.Holzer

