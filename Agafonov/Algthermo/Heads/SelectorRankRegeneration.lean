module
public import Agafonov.Algthermo.Heads.SelectorRankLaw
@[expose] public section

/-!
# Regenerative rank-block cylinder law

In the unbalanced case of *Selection-based multi-head Kamae–Weiss*
(§3.9.3), the sequence of physical words between fixed selected-rank
boundaries has a simple cylinder law. The exit state of each word is
the entrance state of the next one.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal BigOperators

/-- Sequence of complete rank blocks from the given entrance state. -/
def rankStopChain {q : ℕ} (S : Selector (Fin 2) (Fin q)) (k : ℕ) :
    Fin q → List (List (Fin 2)) → Prop
  | _, [] => True
  | s,w::ws => selectorRankStop S s k w ∧ rankStopChain S k (S.run s w) ws

/-- A nonempty concatenation of rank blocks ends at the
corresponding accumulated rank and has a retained exit state. -/
theorem rankStopChain_flatten {q : ℕ} (S : Selector (Fin 2) (Fin q)) (k : ℕ)
    (s : Fin q) (ws : List (List (Fin 2))) (h : rankStopChain S k s ws)
    (hw : ws ≠ []) : selectorRankStop S s (ws.length*k) ws.flatten := by
  induction ws generalizing s with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨hw₀,hrest⟩ := h
    cases ws with
    | nil =>
      simpa only [List.length_cons,List.length_nil,Nat.zero_add,one_mul,
        List.flatten_cons,List.flatten_nil,List.append_nil] using hw₀
    | cons v vs =>
      have htail := ih (S.run s w) hrest (by simp)
      unfold selectorRankStop at hw₀ htail ⊢
      constructor
      · rw [List.flatten_cons,Selector.select_append,List.length_append,hw₀.1,htail.1,
          List.length_cons,Nat.succ_mul,Nat.add_comm]
        simp only [List.length_cons,Nat.succ_mul]
      · rw [List.flatten_cons,Selector.run_append]
        exact htail.2

/-- The fair physical cylinder of a given sequence of complete
blocks has exactly the product of their fair word probabilities. -/
theorem rankStopChain_cylinder_mass (ws : List (List (Fin 2))) :
    fairRootLaw ℕ {x | prefixList x ws.flatten.length = ws.flatten} =
      (ws.map (fun w => ((2 : ℝ≥0∞)⁻¹)^w.length)).prod := by
  rw [selectorRankStop_cylinder_mass]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatten_cons,List.length_append,List.map_cons,List.prod_cons,← ih,pow_add]

private theorem rankStopChain_first_eq {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (k : ℕ) (s : Fin q) (u v : List (Fin 2))
    (hu : selectorRankStop S s k u) (hv : selectorRankStop S s k v)
    (us vs : List (List (Fin 2))) (hword : u++us.flatten = v++vs.flatten) : u = v := by
  let x (i : ℕ) := (u++us.flatten)[i]?.getD 0
  have hu' : prefixList x u.length = u := by
    apply List.ext_getElem (prefix_length _ _)
    intro i _ hi
    simp only [prefixList,List.getElem_ofFn,x,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,
      Option.getD_some]
  have hv' : prefixList x v.length = v := by
    apply List.ext_getElem (prefix_length _ _)
    intro i _ hi
    simp only [prefixList,List.getElem_ofFn,x,hword,List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi,Option.getD_some]
  by_contra hne
  exact (Set.disjoint_left.mp (selectorRankStop_cylinders_disjoint S s k u v hu hv hne)) hu' hv'

/-- A given physical word can encode at most one sequence of the
specified number of complete rank blocks. -/
theorem rankStopChain_flatten_injective {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (k : ℕ) (s : Fin q) (us vs : List (List (Fin 2)))
    (hu : rankStopChain S k s us) (hv : rankStopChain S k s vs)
    (hlen : us.length = vs.length) (hword : us.flatten = vs.flatten) : us = vs := by
  induction us generalizing s vs with
  | nil =>
    symm
    exact List.length_eq_zero_iff.mp hlen.symm
  | cons u us ih =>
    obtain ⟨hu₀,hut⟩ := hu
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨hv₀,hvt⟩ := hv
      simp only [List.flatten_cons] at hword
      have he := rankStopChain_first_eq S k s u v hu₀ hv₀ us vs hword
      subst v
      rw [List.cons.injEq]
      exact ⟨rfl,ih _ _ hut hvt (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hlen)
        (List.append_cancel_left hword)⟩

end Agafonov.Algthermo.Heads
