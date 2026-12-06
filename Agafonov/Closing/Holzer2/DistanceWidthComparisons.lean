module
public import Agafonov.Closing.Holzer.DistanceWidth
public import Agafonov.Holzer.ProgramComparisons
@[expose] public section

/-!
# Class equalities for shortest-distance width

Holzer (2002), Lemma 12 and Corollary 11. The shortest-distance version
of Lemma 12 asks whether linear-width layered programs already capture
polynomial-size programs. The shortest-distance Corollary 11 asks
whether nonuniform NC¹ equals nondeterministic logspace with advice.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

private theorem layeredWidth_mono {k l : ℕ} (hkl : k ≤ l) (det : Bool) :
    HolzerBPClass k det ⊆ HolzerBPClass l det := by
  rintro A ⟨hk, B, C, D, e, hC, hD, hB, hA⟩
  refine ⟨hk.trans_le hkl, B, C, D, e, hC, hD, ?_, hA⟩
  intro n
  obtain ⟨hw, hd, hdet⟩ := hB n
  have hbase : 1 ≤ n + 2 := by omega
  exact ⟨hw.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hbase hkl)), hd, hdet⟩

/-- It is enough to compare the linear-width layered class with
polynomial-size acyclic programs, separately for each flag. -/
theorem dagWidthLemmaTwelve_iff_linearLayered :
    HolzerDagWidthLemmaTwelveStatement ↔
      ∀ det, HolzerBPClass 1 det = HolzerPolySizeBPClass det := by
  rw [Agafonov.Closing.Holzer.dagWidthLemmaTwelve_iff_collapse]
  constructor
  · intro h det
    rw [← HolzerLemmaTwelveStatement_holds 1 Nat.one_pos det]
    exact h 1 det Nat.one_pos
  · intro h k det hk
    rw [HolzerLemmaTwelveStatement_holds k hk det]
    apply Set.Subset.antisymm (HolzerLayeredToDagStatement_holds k det)
    rw [← h det]
    exact layeredWidth_mono hk det

/-- Equivalently, each linear-width layered class must capture
the corresponding logarithmic-space class with polynomial advice. -/
theorem dagWidthLemmaTwelve_iff_linearLayeredAdvice :
    HolzerDagWidthLemmaTwelveStatement ↔
      ∀ det, HolzerBPClass 1 det = HolzerSpaceAdvice det := by
  rw [dagWidthLemmaTwelve_iff_linearLayered]
  constructor
  · intro h det
    exact (h det).trans (holzerPolySize_eq_spaceAdvice det)
  · intro h det
    exact (h det).trans (holzerPolySize_eq_spaceAdvice det).symm

/-- The shortest-distance Corollary 11 is equivalent to nonuniform
NC¹ equalling nondeterministic logspace with polynomial advice. -/
theorem dagWidthCorollaryEleven_iff_nc_eq_nlAdvice :
    HolzerDagWidthCorollaryElevenStatement ↔
      HolzerNCOneClass = HolzerAdvicePoly LogspaceNL := by
  rw [Agafonov.Closing.Holzer.dagWidthCorollaryEleven_iff_collapse]
  have hn : HolzerPolySizeBPClass false = HolzerAdvicePoly LogspaceNL :=
    holzerPolySize_eq_spaceAdvice false
  constructor
  · intro h
    exact (h false).trans hn
  · intro h det
    have hfalse : HolzerNCOneClass = HolzerPolySizeBPClass false := h.trans hn.symm
    cases det
    · exact hfalse
    · apply Set.Subset.antisymm
      · rw [← HolzerBarringtonStatement_holds true]
        exact holzerConstantWidth_subset_polySize true
      · rw [hfalse]
        exact holzerPolySize_det_subset

/-- If the shortest-distance Corollary 11 holds, constant-width
programs already suffice for the linear-width comparison in Lemma 12. -/
theorem dagWidthCorollaryEleven_implies_lemmaTwelve
    (h : HolzerDagWidthCorollaryElevenStatement) :
    HolzerDagWidthLemmaTwelveStatement := by
  apply dagWidthLemmaTwelve_iff_linearLayered.mpr
  intro det
  apply Set.Subset.antisymm (HolzerLayeredToDagStatement_holds 1 det)
  have he := (Agafonov.Closing.Holzer.dagWidthCorollaryEleven_iff_collapse.mp h) det
  rw [← he, ← HolzerBarringtonStatement_holds det]
  rintro A ⟨B, C, D, e, hC, hD, hB, hA⟩
  refine ⟨Nat.one_pos, B, C, D, e, hC, hD, ?_, hA⟩
  intro n
  obtain ⟨hw, hd, hdet⟩ := hB n
  refine ⟨hw.trans ?_, hd, hdet⟩
  rw [pow_one]
  exact Nat.le_mul_of_pos_right C (by omega)


end Agafonov.Closing.Holzer2
