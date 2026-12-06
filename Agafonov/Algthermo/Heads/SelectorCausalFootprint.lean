module
public import Agafonov.Algthermo.Heads.SelectorCausalShift
@[expose] public section

/-!
# The used part of the two causal source streams

In the stopped source replays of *Selection-based multi-head
Kamae–Weiss* (§3.9), fixing the consumed prefixes of the selected
and discarded streams fixes the whole physical word. The next
retained position itself needs no letter from beyond those prefixes.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- A causal word of a given length depends only on the initial
segments of its two input streams that it actually consumes. -/
theorem selectorCausalWord_congr_of_counts {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z y' z' : ℕ → Fin 2) (n : ℕ)
    (hy : ∀ i < (S.select s (selectorCausalWord S s y z n)).length, y i = y' i)
    (hz : ∀ i < n-(S.select s (selectorCausalWord S s y z n)).length, z i = z' i) :
    selectorCausalWord S s y z n = selectorCausalWord S s y' z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let w := selectorCausalWord S s y z n
    let k := (S.select s w).length
    let a := selectorCausalLetter S s y z w
    have hw : w.length = n := selectorCausalWord_length S s y z n
    have hk : k ≤ n := (S.select_length_le s w).trans_eq hw
    have hs : selectorCausalWord S s y z (n+1) = w++[a] := rfl
    rw [hs,Selector.select_append] at hy hz
    by_cases hkeep : S.keep (S.run s w) = true
    · have hsel : S.select (S.run s w) [a] = [a] := by simp [Selector.select,hkeep]
      simp only [hsel,List.length_append,List.length_singleton] at hy hz
      have hp : w = selectorCausalWord S s y' z' n := ih
        (fun i hi => hy i (by change i < k at hi; change i < k+1; omega))
        (fun i hi => hz i (by change i < n-k at hi; change i < n+1-(k+1); omega))
      have hv : y k = y' k := hy k (by change k < k+1; omega)
      rw [hs,selectorCausalWord,← hp]
      change w++[a] = w++[selectorCausalLetter S s y' z' w]
      simp only [a,selectorCausalLetter,ite_eq_left hkeep,show (S.select s w).length = k from rfl,hv]
    · have hsel : S.select (S.run s w) [a] = [] := by simp [Selector.select,hkeep]
      simp only [hsel,List.append_nil] at hy hz
      have hp : w = selectorCausalWord S s y' z' n := ih hy
        (fun i hi => hz i (by change i < n-k at hi; change i < n+1-k; omega))
      have hv : z (n-k) = z' (n-k) := hz (n-k) (by change n-k < n+1-k; omega)
      rw [hs,selectorCausalWord,← hp]
      change w++[a] = w++[selectorCausalLetter S s y' z' w]
      simp only [a,selectorCausalLetter,ite_eq_right hkeep,hw,show (S.select s w).length = k from rfl,hv]

/-- The read-before position of a given selected rank in a causal tape. -/
def selectorCausalAtRank {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z : ℕ → Fin 2) (r n : ℕ) : Prop :=
  let w := selectorCausalWord S s y z n
  (S.select s w).length = r ∧ S.keep (S.run s w) = true

/-- Testing whether a physical time is a prescribed retained rank
can replace all selected symbols at or after that rank. -/
theorem selectorCausalAtRank_congr {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z y' z' : ℕ → Fin 2) (r n : ℕ)
    (hy : ∀ i < r, y i = y' i) (hz : ∀ i < n-r, z i = z' i) :
    selectorCausalAtRank S s y z r n ↔ selectorCausalAtRank S s y' z' r n := by
  have hdir (u v u' v' : ℕ → Fin 2) (hu : ∀ i < r, u i = u' i)
      (hv : ∀ i < n-r, v i = v' i) :
      selectorCausalAtRank S s u v r n → selectorCausalAtRank S s u' v' r n := by
    intro h
    obtain ⟨hk,hkeep⟩ := h
    have he := selectorCausalWord_congr_of_counts S s u v u' v' n
      (fun i hi => hu i (hk ▸ hi)) (fun i hi => hv i (hk ▸ hi))
    exact ⟨by rw [← he,hk],by rw [← he,hkeep]⟩
  exact ⟨hdir y z y' z' hy hz,
    hdir y' z' y z (fun i hi => (hy i hi).symm) (fun i hi => (hz i hi).symm)⟩

end Agafonov.Algthermo.Heads
