module
public import Agafonov.Algthermo.Energy.CommonMarker
public import Agafonov.Algthermo.TropicalReachability
@[expose] public section

/-!
# Complete components of a complete automaton

For the component cover in §4 of *Partition functions of finite-state energies
and loss of normality*, a common forbidden word forces every run through that
word to leave its initial component if all components are incomplete.
Reachability ranks bound the number of such changes.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

/-- The unrestricted support reachability in the return-channel definitions
agrees with the reachability used to define component ranks. -/
theorem exists_supports_univ_iff_tropicalReaches {b d : ℕ} (M : WeightedEdges b d)
    (i j : Fin d) :
    (∃ w, M.supports Finset.univ w i j) ↔ M.tropicalReaches i j := by
  constructor
  · rintro ⟨w, q, hq, _, hi, hj⟩
    exact ⟨w, q, hq, hi, hj⟩
  · rintro ⟨w, q, hq, hi, hj⟩
    exact ⟨w, q, hq, fun _ => Finset.mem_univ _, hi, hj⟩

/-- Complete components are exactly the reachable classes admitting an
internal run on every word. -/
theorem completeComponent_iff_tropicalClass {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) :
    M.CompleteComponent J ↔
      (∃ p, J = M.tropicalClassStates p) ∧ ∀ w, ∃ i j, M.supports J w i j := by
  classical
  unfold WeightedEdges.CompleteComponent
  have hclass (p : Fin d) :
      (Finset.univ.filter (fun q =>
        (∃ w, M.supports Finset.univ w p q) ∧ (∃ w, M.supports Finset.univ w q p))) =
        M.tropicalClassStates p := by
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.mem_tropicalClassStates,
      exists_supports_univ_iff_tropicalReaches M]
  simp only [hclass]

/-- Every run whose endpoints lie in one component stays in that component. -/
theorem supports_tropicalClass_of_endpoints {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) {w : List (Fin b)} {i j : Fin d}
    (hw : M.supports Finset.univ w i j) (hi : i ∈ M.tropicalClassStates p)
    (hj : j ∈ M.tropicalClassStates p) :
    M.supports (M.tropicalClassStates p) w i j := by
  obtain ⟨q, hq, _, hqi, hqj⟩ := hw
  exact ⟨q, hq, M.tropicalRun_inClass_of_endpoints p w q hq (hqi.symm ▸ hi) (hqj.symm ▸ hj),
    hqi, hqj⟩

/-- Equal endpoint ranks force an internal run in the initial component. -/
theorem supports_tropicalClass_of_rank_eq {b d : ℕ} (M : WeightedEdges b d)
    {w : List (Fin b)} {i j : Fin d} (hw : M.supports Finset.univ w i j)
    (he : M.tropicalReachRank i = M.tropicalReachRank j) :
    M.supports (M.tropicalClassStates i) w i j := by
  have hij := (exists_supports_univ_iff_tropicalReaches M i j).1 ⟨w, hw⟩
  have hji : M.tropicalReaches j i := by
    by_contra h
    exact (ne_of_lt (M.tropicalReachRank_lt hij h)) he.symm
  exact supports_tropicalClass_of_endpoints M i hw (M.tropicalClassStates_self i)
    ((M.mem_tropicalClassStates i j).2 ⟨hij, hji⟩)

/-- States of a complete component are connected by runs internal to it. -/
theorem completeComponent_connected {b d : ℕ} (M : WeightedEdges b d)
    {J : Finset (Fin d)} (hJ : M.CompleteComponent J) {i j : Fin d}
    (hi : i ∈ J) (hj : j ∈ J) :
    ∃ w, M.supports J w i j := by
  obtain ⟨⟨p, rfl⟩, _⟩ := (completeComponent_iff_tropicalClass M J).1 hJ
  have hip := ((M.mem_tropicalClassStates p i).1 hi).2
  have hpj := ((M.mem_tropicalClassStates p j).1 hj).1
  obtain ⟨w, hw⟩ :=
    (exists_supports_univ_iff_tropicalReaches M i j).2 (M.tropicalReaches_trans hip hpj)
  exact ⟨w, supports_tropicalClass_of_endpoints M p hw hi hj⟩

/-- A single nonempty word is forbidden inside every incomplete component. -/
theorem exists_commonComponentForbiddenWord {b d : ℕ} (M : WeightedEdges b d) (hb : 0 < b) :
    ∃ w : List (Fin b), w ≠ [] ∧ ∀ p : Fin d,
      ¬ M.CompleteComponent (M.tropicalClassStates p) →
        ∀ i j, ¬ M.supports (M.tropicalClassStates p) w i j := by
  classical
  have hchoose (p : Fin d) : ∃ u : List (Fin b),
      ¬ M.CompleteComponent (M.tropicalClassStates p) →
        ∀ i j, ¬ M.supports (M.tropicalClassStates p) u i j := by
    by_cases hp : M.CompleteComponent (M.tropicalClassStates p)
    · exact ⟨[], fun h => (h hp).elim⟩
    · have hnot : ¬ ∀ u, ∃ i j, M.supports (M.tropicalClassStates p) u i j := by
        intro h
        exact hp ((completeComponent_iff_tropicalClass M _).2 ⟨⟨p, rfl⟩, h⟩)
      obtain ⟨u, hu⟩ := not_forall.mp hnot
      exact ⟨u, fun _ i j h => hu ⟨i, j, h⟩⟩
  choose bad hbad using hchoose
  let a : Fin b := ⟨0, hb⟩
  let L : List (List (Fin b)) := Finset.univ.toList.map bad
  refine ⟨a :: L.flatten, List.cons_ne_nil _ _, ?_⟩
  intro p hp i j hij
  have hmem : bad p ∈ L :=
    List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  obtain ⟨l, r, hlr⟩ := List.append_of_mem hmem
  have hw : a :: L.flatten = ((a :: l.flatten) ++ bad p) ++ r.flatten := by
    rw [hlr, List.flatten_append, List.flatten_cons, List.append_assoc]
    rfl
  rw [hw] at hij
  obtain ⟨k, hik, _⟩ := (supports_append_iff M (M.tropicalClassStates p) _ _ i j).1 hij
  obtain ⟨s, _, hsk⟩ := (supports_append_iff M (M.tropicalClassStates p) _ _ i k).1 hik
  exact hbad p hp s k hsk

/-- The reachable set always contains its initial state. -/
theorem reachabilityRank_pos {b d : ℕ} (M : WeightedEdges b d) (p : Fin d) :
    0 < M.tropicalReachRank p := by
  apply Finset.card_pos.mpr
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.tropicalReaches_refl p⟩⟩

private theorem supports_empty_endpoints_eq {b d : ℕ} {M : WeightedEdges b d}
    {J : Finset (Fin d)} {i j : Fin d} (h : M.supports J [] i j) :
    i = j := by
  obtain ⟨q, _, _, hi, hj⟩ := h
  exact hi.symm.trans hj

private theorem repeatedWord_rank_bound {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b))
    (hfall : ∀ i j, M.supports Finset.univ w i j →
      M.tropicalReachRank j < M.tropicalReachRank i)
    (n : ℕ) {i j : Fin d}
    (h : M.supports Finset.univ (repeatedEnergyWord w n) i j) :
    n + M.tropicalReachRank j ≤ M.tropicalReachRank i := by
  induction n generalizing j with
  | zero =>
    have he := supports_empty_endpoints_eq h
    rw [he, Nat.zero_add]
  | succ n ih =>
    change M.supports Finset.univ (repeatedEnergyWord w n ++ w) i j at h
    obtain ⟨k, hik, hkj⟩ := (supports_append_iff M Finset.univ _ w i j).1 h
    have h₁ := ih (j := k) hik
    have h₂ := hfall k j hkj
    omega

/-- Over a nonempty alphabet, a complete automaton has a complete component. -/
theorem exists_completeComponent {b d : ℕ} (M : WeightedEdges b d) (hb : 0 < b)
    (hM : M.Complete) : ∃ J, M.CompleteComponent J := by
  classical
  by_contra h
  obtain ⟨w, _, hw⟩ := exists_commonComponentForbiddenWord M hb
  have hfall (i j : Fin d) (hij : M.supports Finset.univ w i j) :
      M.tropicalReachRank j < M.tropicalReachRank i := by
    have hij' := (exists_supports_univ_iff_tropicalReaches M i j).1 ⟨w, hij⟩
    apply lt_of_le_of_ne (M.tropicalReachRank_le hij')
    intro he
    have hn : ¬ M.CompleteComponent (M.tropicalClassStates i) :=
      fun hc => h ⟨_, hc⟩
    exact hw i hn i j (supports_tropicalClass_of_rank_eq M hij he.symm)
  let u := repeatedEnergyWord w d
  obtain ⟨q, hq⟩ := hM u
  have hr : M.supports Finset.univ u (q 0) (q (Fin.last u.length)) :=
    ⟨q, hq, fun _ => Finset.mem_univ _, rfl, rfl⟩
  have hbound := repeatedWord_rank_bound M w hfall d hr
  have hle := M.tropicalReachRank_le_card (q 0)
  have hpos := reachabilityRank_pos M (q (Fin.last u.length))
  omega

/-- Every component change costs at least one unit of reachability rank.
The sum counts exactly the edges without a path back to their source. -/
theorem legalRun_componentChanges_rank_bound {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length + 1) → Fin d) (hq : M.Legal w q) :
    (∑ k : Fin w.length, if M.tropicalReaches (q k.succ) (q k.castSucc)
      then 0 else (1 : ℕ)) + M.tropicalReachRank (q (Fin.last w.length)) ≤
        M.tropicalReachRank (q 0) := by
  classical
  induction w with
  | nil =>
    change (∑ k : Fin 0, _) + M.tropicalReachRank (q (Fin.last 0)) ≤ M.tropicalReachRank (q 0)
    have hz : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
    rw [Fin.sum_univ_zero, Nat.zero_add, hz]
  | cons a w ih =>
    let r : Fin (w.length + 1) → Fin d := fun k => q k.succ
    have hr : M.Legal w r := fun k => hq k.succ
    have htail := ih r hr
    have hh := M.tropicalReaches_edge (q 0) (r 0) a (hq (0 : Fin (w.length + 1)))
    have hhead : (if M.tropicalReaches (r 0) (q 0) then 0 else (1 : ℕ)) +
        M.tropicalReachRank (r 0) ≤ M.tropicalReachRank (q 0) := by
      split
      · simpa only [Nat.zero_add] using M.tropicalReachRank_le hh
      · rename_i hback
        have hlt := M.tropicalReachRank_lt hh hback
        omega
    change (∑ k : Fin (w.length + 1), if M.tropicalReaches (q k.succ) (q k.castSucc)
      then 0 else (1 : ℕ)) + M.tropicalReachRank (r (Fin.last w.length)) ≤
        M.tropicalReachRank (q 0)
    rw [Fin.sum_univ_succ]
    change ((if M.tropicalReaches (r 0) (q 0) then 0 else (1 : ℕ)) +
        (∑ k : Fin w.length, if M.tropicalReaches (r k.succ) (r k.castSucc)
          then 0 else (1 : ℕ))) + M.tropicalReachRank (r (Fin.last w.length)) ≤
        M.tropicalReachRank (q 0)
    omega

/-- A legal run changes strongly connected components at most (d-1) times. -/
theorem legalRun_componentChanges_le {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (q : Fin (w.length + 1) → Fin d) (hq : M.Legal w q) :
    (∑ k : Fin w.length, if M.tropicalReaches (q k.succ) (q k.castSucc)
      then 0 else (1 : ℕ)) ≤ d - 1 := by
  have h := legalRun_componentChanges_rank_bound M w q hq
  have hpos := reachabilityRank_pos M (q (Fin.last w.length))
  have hle := M.tropicalReachRank_le_card (q 0)
  omega

end Agafonov.Algthermo.Energy
