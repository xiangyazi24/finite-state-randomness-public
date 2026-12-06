module
public import Agafonov.Algthermo.Energy.CommonMarker
@[expose] public section

/-!
# Max-product masses on return channels

The max-plus energy in §5 of *Partition functions of finite-state energies
and loss of normality* is the logarithm of a max-product mass on a
nonempty path family. The mass takes value zero when the path family
is empty, so it can also be used for entries of the marker.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo

noncomputable section

/-- Max-product mass of a specified family of legal runs. -/
def tropicalFilteredMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop) : ℝ :=
  sSup (insert 0 ((fun q => (2 : ℝ) ^ M.tropicalRunWeight w q) ''
    {q | M.Legal w q ∧ p q}))

private theorem tropicalFilteredSet_finite {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop) :
    (insert 0 ((fun q => (2 : ℝ) ^ M.tropicalRunWeight w q) ''
      {q | M.Legal w q ∧ p q})).Finite :=
  ((Set.toFinite _).image _).insert _

/-- An upper bound for all the permitted runs also bounds the
max-product mass if it is nonnegative. -/
theorem tropicalFilteredMass_le {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop) {K : ℝ}
    (hK : 0 ≤ K)
    (h : ∀ q, M.Legal w q → p q → (2 : ℝ) ^ M.tropicalRunWeight w q ≤ K) :
    tropicalFilteredMass M w p ≤ K := by
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨q, ⟨hq, hp⟩, rfl⟩
  · exact hK
  · exact h q hq hp

/-- The max-product mass is always nonnegative. -/
theorem tropicalFilteredMass_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop) :
    0 ≤ tropicalFilteredMass M w p :=
  le_csSup (tropicalFilteredSet_finite M w p).bddAbove (Set.mem_insert _ _)

/-- The mass of any permissible run is at most the max-product mass. -/
theorem run_le_tropicalFilteredMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop)
    (q : Fin (w.length + 1) → Fin d) (hq : M.Legal w q) (hp : p q) :
    (2 : ℝ) ^ M.tropicalRunWeight w q ≤ tropicalFilteredMass M w p :=
  le_csSup (tropicalFilteredSet_finite M w p).bddAbove
    (Set.mem_insert_of_mem _ ⟨q, ⟨hq, hp⟩, rfl⟩)

/-- A positive max-product mass is attained by a permissible legal run. -/
theorem tropicalFilteredMass_attained {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop)
    (h : 0 < tropicalFilteredMass M w p) :
    ∃ q, M.Legal w q ∧ p q ∧ tropicalFilteredMass M w p = (2 : ℝ) ^ M.tropicalRunWeight w q := by
  have he := Set.Nonempty.csSup_mem ⟨0, Set.mem_insert _ _⟩ (tropicalFilteredSet_finite M w p)
  change tropicalFilteredMass M w p ∈ insert 0 _ at he
  rcases Set.mem_insert_iff.mp he with hz | ⟨q, ⟨hq, hp⟩, heq⟩
  · exact (h.ne' hz).elim
  · exact ⟨q, hq, hp, heq.symm⟩

/-- The max-product mass is the exponential of the frozen tropical
run size whenever a legal run satisfies the restriction. -/
theorem tropicalFilteredMass_eq_exp_runSize {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop)
    (h : ∃ q, M.Legal w q ∧ p q) :
    tropicalFilteredMass M w p = (2 : ℝ) ^ M.runSize .tropical w p := by
  classical
  let S := M.tropicalRunWeight w '' {q | M.Legal w q ∧ p q}
  have hfinite : S.Finite := (Set.toFinite _).image _
  have hnonempty : S.Nonempty := by
    obtain ⟨q, hq, hp⟩ := h
    exact ⟨_, q, ⟨hq, hp⟩, rfl⟩
  have hsize : M.runSize .tropical w p = sSup S := by
    unfold WeightedEdges.runSize
    apply congrArg (sSup : Set ℝ → ℝ)
    ext r
    simp [S, WeightedEdges.tropicalRunWeight]
  rw [hsize]
  obtain ⟨q, ⟨hq, hp⟩, hqtop⟩ := hnonempty.csSup_mem hfinite
  have htwo : (0 : ℝ) < 2 := by norm_num
  apply le_antisymm
  · apply tropicalFilteredMass_le M w p (Real.rpow_nonneg htwo.le _)
    intro z hz hzp
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_csSup hfinite.bddAbove ⟨z, ⟨hz, hzp⟩, rfl⟩)
  · rw [← hqtop]
    exact run_le_tropicalFilteredMass M w p q hq hp

end
end Agafonov.Algthermo.Energy
