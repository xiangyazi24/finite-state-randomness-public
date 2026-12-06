module
public import Agafonov.Holzer.ArbitraryDagWidth
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Nonconsecutive edges in shortest-distance levels

Holzer (2002), Lemma 12, p. 106. A graph edge need not connect
successive shortest-distance levels, even with ordinary tests of
distinct input variables and one sink of each label.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

/-- A five-vertex deterministic DAG with an edge inside one shortest-distance level. -/
abbrev diamondProgram : HolzerDagProgram 3 :=
  ⟨5, 0, fun u =>
    if u.val = 0 then .query 0 1 2
    else if u.val = 1 then .query 1 2 4
    else if u.val = 2 then .query 2 3 4
    else if u.val = 3 then .accept
    else .reject⟩

private theorem diamond_ordered : HolzerDagOrdered diamondProgram := by
  intro u v he
  fin_cases u <;> simp [diamondProgram, HolzerDagEdge] at he
  all_goals rcases he with h | h <;> subst v <;> decide

private theorem diamond_deterministic : HolzerDagDeterministic diamondProgram := by
  intro u
  fin_cases u <;> simp

private theorem diamond_level_one (v : Fin diamondProgram.size)
    (hv : v = 1 ∨ v = 2) : v ∈ holzerDagLevel diamondProgram 1 := by
  change holzerDagReachAt diamondProgram 1 v ∧
    ∀ j < 1, ¬ holzerDagReachAt diamondProgram j v
  constructor
  · exact ⟨0, rfl, hv⟩
  · intro j hj hreach
    have hj' : j = 0 := by omega
    subst j
    change v = 0 at hreach
    rcases hv with h | h
    · rw [h] at hreach
      exact (show (1 : Fin 5) ≠ 0 from by decide) hreach
    · rw [h] at hreach
      exact (show (2 : Fin 5) ≠ 0 from by decide) hreach

/-- Ordered deterministic graphs with an indegree-zero source and
one accepting and one rejecting sink can have an edge within a
single shortest-distance level. This is a counterexample to the
consecutive-level inference in the reverse proof of Lemma 12. -/
theorem shortestDistance_edge_same_level :
    ∃ B : HolzerDagProgram 3, HolzerDagOrdered B ∧ HolzerDagDeterministic B ∧
      (∀ u, ¬ HolzerDagEdge B u B.start) ∧
      (∀ u, ∃ t, holzerDagReachAt B t u) ∧
      (∀ u, match B.nodes u with
        | .query _ l r => l ≠ r
        | .accept | .reject => True
        | _ => False) ∧
      (∃! a, B.nodes a = .accept) ∧ (∃! r, B.nodes r = .reject) ∧
      ∃ u v, u ∈ holzerDagLevel B 1 ∧ v ∈ holzerDagLevel B 1 ∧
        HolzerDagEdge B u v := by
  refine ⟨diamondProgram, diamond_ordered, diamond_deterministic, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u he
    have h := diamond_ordered u diamondProgram.start he
    change u.val < 0 at h
    omega
  · intro u
    fin_cases u
    · exact ⟨0,rfl⟩
    · exact ⟨1,0,rfl,Or.inl rfl⟩
    · exact ⟨1,0,rfl,Or.inr rfl⟩
    · exact ⟨2,2,⟨0,rfl,Or.inr rfl⟩,Or.inl rfl⟩
    · exact ⟨2,1,⟨0,rfl,Or.inl rfl⟩,Or.inr rfl⟩
  · intro u
    fin_cases u <;> simp [diamondProgram]
  · refine ⟨3,rfl,?_⟩
    intro u hu
    fin_cases u <;> simp [diamondProgram] at hu ⊢
  · refine ⟨4,rfl,?_⟩
    intro u hu
    fin_cases u <;> simp [diamondProgram] at hu ⊢
  · exact ⟨1,2,diamond_level_one 1 (Or.inl rfl),diamond_level_one 2 (Or.inr rfl),Or.inl rfl⟩


end Agafonov.Closing.Holzer3
