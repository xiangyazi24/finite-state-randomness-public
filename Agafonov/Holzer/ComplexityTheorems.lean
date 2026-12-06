module
public import Agafonov.Holzer.ComplexityStatement
public import Agafonov.Holzer.BarringtonForward
public import Agafonov.Holzer.BarringtonBackward
public import Agafonov.Holzer.LayeredToDag
public import Agafonov.Holzer.DagToLayered
public import Agafonov.Holzer.GapProgramFamily
public import Agafonov.Holzer.GapReduction
public import Agafonov.Holzer.LemmaTwelveEquality
public import Agafonov.Holzer.CollapseConverse
@[expose] public section

/-!
# Nonuniform NC¹, L/poly and NL/poly in the Holzer comparison

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116: Theorem 5(2),
Theorem 13, Lemma 14 and Corollary 15, assembled from Barrington's
theorem (both halves), the equivalence of polynomial-size acyclic and
layered programs, Lemma 12, Corollary 11 and the projection reduction to
the accessibility languages.
-/

namespace Agafonov.Holzer

/-- Deterministic constant-width programs are nondeterministic ones. -/
theorem holzerConstantWidth_det_subset :
    HolzerConstantWidthBPClass true ⊆ HolzerConstantWidthBPClass false := by
  rintro L ⟨B, C, D, e, hC, hD, h, hL⟩
  exact ⟨B, C, D, e, hC, hD,
    fun n => ⟨(h n).1, (h n).2.1, fun hd => absurd hd (by decide)⟩, hL⟩

/-- Constant-width programs are polynomial-size acyclic programs. -/
theorem holzerConstantWidth_subset_polySize (det : Bool) :
    HolzerConstantWidthBPClass det ⊆ HolzerPolySizeBPClass det := by
  intro L hL
  apply HolzerLayeredToDagStatement_holds 1 det
  obtain ⟨B, C, D, e, hC, hD, h, hLang⟩ := hL
  refine ⟨Nat.one_pos, B, C, D, e, hC, hD, fun n => ⟨?_, (h n).2.1, (h n).2.2⟩,
    hLang⟩
  calc
    (B n).width ≤ C := (h n).1
    _ ≤ C * (n + 2) ^ 1 := by
      rw [pow_one]
      exact Nat.le_mul_of_pos_right C (by omega)

/-- Barrington's theorem: constant-width polynomial-depth programs
decide exactly the languages of nonuniform NC¹. -/
theorem HolzerBarringtonStatement_holds : HolzerBarringtonStatement := by
  intro det
  have hf := HolzerBarringtonForwardStatement_holds
  have hb := HolzerBarringtonBackwardStatement_holds
  cases det
  · exact Set.Subset.antisymm hb (hf.trans holzerConstantWidth_det_subset)
  · exact Set.Subset.antisymm (holzerConstantWidth_det_subset.trans hb) hf

/-- Holzer, Theorem 5(2): nonuniform NC¹ is the nonuniform
data-independent class. -/
theorem HolzerTheoremFiveTwoStatement_holds : HolzerTheoremFiveTwoStatement := by
  intro k hk det mode
  have hB := HolzerBarringtonStatement_holds det
  ext L
  rw [← hB]
  exact (HolzerCorollaryElevenStatement_holds det mode L).2 k hk

/-- Holzer, Theorem 13. -/
theorem HolzerTheoremThirteenStatement_holds : HolzerTheoremThirteenStatement := by
  intro det L
  constructor
  · intro h
    obtain ⟨k, hk, hL⟩ := HolzerDagToLayeredStatement_holds det L h
    refine ⟨k, hk, ?_⟩
    rw [HolzerLemmaTwelveStatement_holds k hk det]
    exact hL
  · rintro ⟨k, hk, hL⟩
    rw [HolzerLemmaTwelveStatement_holds k hk det] at hL
    exact HolzerLayeredToDagStatement_holds k det hL

/-- Holzer, Lemma 14. -/
theorem HolzerLemmaFourteenStatement_holds : HolzerLemmaFourteenStatement := by
  intro det
  rw [HolzerLemmaTwelveStatement_holds 1 Nat.one_pos det]
  exact HolzerGapProgramStatement_holds det

/-- Holzer, Corollary 15. -/
theorem HolzerCorollaryFifteenStatement_holds : HolzerCorollaryFifteenStatement := by
  intro det mode
  have hB := HolzerBarringtonStatement_holds det
  have hNu : HolzerNuDiClass Bool 1 det false mode = HolzerConstantWidthBPClass det := by
    ext L
    exact (HolzerCorollaryElevenStatement_holds det mode L).2 1 Nat.one_pos
  constructor
  · intro hEq L hL
    rw [HolzerLemmaTwelveStatement_holds 1 Nat.one_pos det] at hL
    have hp : L ∈ HolzerPolySizeBPClass det := HolzerLayeredToDagStatement_holds 1 det hL
    rw [← hEq, ← hB] at hp
    rw [hNu]
    exact hp
  · intro hsub
    have hg : HolzerGapLanguage det ∈ HolzerNuDiClass Bool 1 det false mode :=
      hsub (HolzerLemmaFourteenStatement_holds det)
    rw [hNu] at hg
    have hred := HolzerGapReductionStatement_holds det hg
    apply Set.Subset.antisymm
    · rw [← hB]
      exact holzerConstantWidth_subset_polySize det
    · rw [← hB]
      exact hred

end Agafonov.Holzer
