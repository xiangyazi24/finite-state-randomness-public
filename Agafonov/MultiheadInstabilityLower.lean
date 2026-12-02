import Agafonov.MultiheadHierarchyBadFamily
import Agafonov.MultiheadInstabilityStatement

/-!
# A common gambler on the two parity streams

Huang, Li, Lutz and Lutz, *Multi-Head Finite-State Dimension*, Theorem 6.1.
For each gambler and rational margin, the missing direction determines
a stream on which capital satisfies the hierarchy block recurrence.
A single Boolean source eventually avoids the bad prefixes for all codes.
-/

namespace Agafonov

private def laneForDirection {h : ℕ} (j : Fin h) : Bool :=
  decide (j.val + 1 = h)

private theorem mem_selection_for_direction {h : ℕ} (hh : 2 ≤ h) (j : Fin h) :
    j ∈ instabilitySelection h (laneForDirection j) := by
  have hj := j.isLt
  by_cases hlast : j.val + 1 = h
  · have hjpos : 0 < j.val := by omega
    simp [instabilitySelection, laneForDirection, hlast, hjpos]
  · have hjlt : j.val + 1 < h := by omega
    simp [instabilitySelection, laneForDirection, hlast, hjlt]

/-- At a given head count, some shared source makes the two-stream set attain
both full predimensions (Theorem 6.1). -/
theorem exists_instabilityStream_pair_dimensions (h : ℕ) (hh : 2 ≤ h) :
    ∃ R : ℕ → Bool,
      Multihead.dimH h {instabilityStream h false R, instabilityStream h true R} = 1 ∧
      Multihead.DimH h {instabilityStream h false R, instabilityStream h true R} = 1 := by
  have hhpos : 0 < h := by omega
  let selection := fun j : Fin h => instabilitySelection h (laneForDirection j)
  have hexists (c : Code (h - 1)) :
      ∃ j : Fin h, Nonempty (StreamBadFamily c
        (instabilityStream h (laneForDirection j))) :=
    selected_badFamily_exists hhpos c selection (mem_selection_for_direction hh)
  choose direction hfamily using hexists
  let fam (c : Code (h - 1)) :
      StreamBadFamily c (instabilityStream h (laneForDirection (direction c))) :=
    Classical.choice (hfamily c)
  obtain ⟨R, havoid⟩ := one_source (h := h) fam
  let X : Set (ℕ → Fin 2) := {instabilityStream h false R, instabilityStream h true R}
  have hrecurrences (t q : ℕ)
      (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) (h - 1))
      (eta : ℚ) (heta : 0 < eta) :
      ∃ Y ∈ X, ∃ (gamma : ℝ) (n₀ : ℕ), 0 ≤ gamma ∧ gamma < 1 ∧
        CapitalRec gamma (eta : ℝ) n₀
          (fun N => G.finiteCapital 1 (prefixList Y N)) := by
    let c : Code (h - 1) := fromG G eta heta
    let lane := laneForDirection (direction c)
    have hmem : instabilityStream h lane R ∈ X := by
      cases lane <;> simp [X]
    obtain ⟨avoidStart, havoidB⟩ := havoid c
    exact ⟨instabilityStream h lane R, hmem, (fam c).capitalRec G eta heta R avoidStart havoidB⟩
  obtain ⟨_, hD, hStrong⟩ := lower_dimensions_of_set_recurrences h hhpos X hrecurrences
  exact ⟨R, le_antisymm (Multihead.dimH_le_one (by decide) hhpos X) hD,
    le_antisymm (Multihead.DimH_le_one (by decide) hhpos X) hStrong⟩

end Agafonov

#print axioms Agafonov.exists_instabilityStream_pair_dimensions
