import Agafonov.Algthermo.SelectorReturnMarkers

/-!
# Causal realization of a prescribed selected stream

At each step the current selector state determines which of two
streams supplies the next symbol. The selected stream is consumed
in order at retained cells; the other stream is consumed in order
at discarded cells. A prescribed initial word is kept literally,
and the continuation starts from its reached state.
-/

namespace Agafonov.Algthermo

open Multihead
noncomputable section

/-- The next letter uses only the word already read and the next
unused symbol of the appropriate stream. -/
def selectorCausalLetter {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (w : List (Fin 2)) : Fin 2 :=
  if S.keep (S.run s w) then y (S.select s w).length
  else z (w.length - (S.select s w).length)

def selectorCausalWord {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n+1 =>
      let w := selectorCausalWord S s y z n
      w ++ [selectorCausalLetter S s y z w]

def selectorCausalTail {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  selectorCausalLetter S s y z (selectorCausalWord S s y z n)

/-- Exactly one physical cell is added on each step. -/
theorem selectorCausalWord_length {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) :
    (selectorCausalWord S s y z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((selectorCausalWord S s y z n) ++
        [selectorCausalLetter S s y z (selectorCausalWord S s y z n)]).length = n+1
      rw [List.length_append, List.length_singleton, ih]

/-- The finite causal words are the actual finite words of the
infinite tape defined by their next-letter rule. -/
theorem selectorCausalTail_word {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) :
    prefixList (selectorCausalTail S s y z) n =
      selectorCausalWord S s y z n := by
  induction n with
  | zero => exact prefix_zero _
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc']
      exact congrArg (fun w => w ++ [selectorCausalTail S s y z n]) ih

/-- Finite selected output agrees with the prescribed selected
stream at every physical horizon, without a density premise. -/
theorem selectorCausalWord_selected {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) :
    S.select s (selectorCausalWord S s y z n) =
      prefixList y (S.select s (selectorCausalWord S s y z n)).length := by
  induction n with
  | zero =>
      change [] = prefixList y 0
      exact (prefix_zero y).symm
  | succ n ih =>
      let w := selectorCausalWord S s y z n
      let a := selectorCausalLetter S s y z w
      change S.select s (w ++ [a]) = prefixList y (S.select s (w ++ [a])).length
      rw [Selector.select_append]
      by_cases h : S.keep (S.run s w) = true
      · have hs : S.select (S.run s w) [a] = [a] := by
          simp [Selector.select, h]
        have ha : a = y (S.select s w).length := if_pos h
        rw [hs, List.length_append, List.length_singleton,
          AdaptiveMultiheadGambler.prefixList_snoc', ha]
        exact congrArg (fun v => v ++ [y (S.select s w).length]) ih
      · have hs : S.select (S.run s w) [a] = [] := by
          simp [Selector.select, h]
        rw [hs, List.append_nil]
        exact ih

/-- At every horizon, the selected and discarded source ranks
are nonnegative and sum to the number of physical cells. -/
theorem selectorCausalWord_rank_partition {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) :
    let k := (S.select s (selectorCausalWord S s y z n)).length
    k + (n-k) = n := by
  dsimp only
  have h := S.select_length_le s (selectorCausalWord S s y z n)
  rw [selectorCausalWord_length] at h
  exact Nat.add_sub_of_le h

/-- Keep a prescribed initial word and generate the remaining
tape from the actual reached selector state. -/
def selectorCausalTape {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (u : List (Fin 2))
    (y z : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if hn : n < u.length then u[n]
  else selectorCausalTail S (S.run S.start u) y z (n-u.length)

theorem selectorCausalTape_initial {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (u : List (Fin 2))
    (y z : ℕ → Fin 2) :
    prefixList (selectorCausalTape S u y z) u.length = u := by
  apply List.ext_getElem
  · exact prefix_length _ _
  · intro i _ hi
    simp only [prefixList, List.getElem_ofFn]
    exact (dif_pos hi : (if hn : i < u.length then u[i]
      else selectorCausalTail S (S.run S.start u) y z (i-u.length)) = u[i])

theorem selectorCausalTape_tail {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (u : List (Fin 2))
    (y z : ℕ → Fin 2) :
    (fun n => selectorCausalTape S u y z (u.length+n)) =
      selectorCausalTail S (S.run S.start u) y z := by
  funext n
  have hn : ¬ u.length+n < u.length := by omega
  simp [selectorCausalTape, hn]

/-- The full physical word has the prescribed initial segment,
then exactly the causally generated continuation. -/
theorem selectorCausalTape_word {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (u : List (Fin 2))
    (y z : ℕ → Fin 2) (n : ℕ) :
    prefixList (selectorCausalTape S u y z) (u.length+n) =
      u ++ selectorCausalWord S (S.run S.start u) y z n := by
  rw [prefix_add, selectorCausalTape_initial, selectorCausalTape_tail,
    selectorCausalTail_word]

/-- The output includes the selected initial word literally and
then the prescribed stream, through the actual continuation rank. -/
theorem selectorCausalTape_selected {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (u : List (Fin 2))
    (y z : ℕ → Fin 2) (n : ℕ) :
    S.select S.start (prefixList (selectorCausalTape S u y z) (u.length+n)) =
      S.select S.start u ++
        prefixList y (S.select (S.run S.start u)
          (selectorCausalWord S (S.run S.start u) y z n)).length := by
  rw [selectorCausalTape_word, Selector.select_append]
  exact congrArg (fun v => S.select S.start u ++ v)
    (selectorCausalWord_selected S (S.run S.start u) y z n)

/-- If the causally generated tape is normal and its initial word
reaches a closed class with a retained state, its output is proper.
This uses the already proved deterministic normal-run theorem. -/
theorem selectorCausalTape_proper_of_normal {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (u : List (Fin 2))
    (hu : S.run S.start u ∈ C) (hk : ∃ s ∈ C, S.keep s = true)
    (y z : ℕ → Fin 2) (hx : IsNormal (selectorCausalTape S u y z)) :
    PositiveDensity (selectorPhysicalFlag S (selectorCausalTape S u y z)) := by
  apply selectorClass_positiveDensity (by decide : 0 < 2) S C hC
    (selectorCausalTape S u y z) hx u.length
  · rw [selectorCausalTape_initial]
    exact hu
  · exact hk

/-- At every rank following the finite selected initial word,
the infinite output equals the prescribed stream, provided the
selection is proper. -/
theorem selectorCausalTape_output_tail {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (u : List (Fin 2))
    (y z : ℕ → Fin 2)
    (hp : PositiveDensity (selectorPhysicalFlag S (selectorCausalTape S u y z))) :
    ∀ j, output (selectorCausalTape S u y z)
      (selectorPhysicalFlag S (selectorCausalTape S u y z))
      ((S.select S.start u).length+j) = y j := by
  let x := selectorCausalTape S u y z
  let P := selectorPhysicalFlag S x
  let k := (S.select S.start u).length
  intro j
  obtain ⟨t, ht, hrank⟩ := positiveDensity_rank_exists P hp (k+j)
  have hinit : retained P u.length = k := by
    change retained (selectorPhysicalFlag S x) u.length = k
    rw [selectorRetained_eq_length]
    change (S.select S.start (prefixList (selectorCausalTape S u y z) u.length)).length = k
    rw [selectorCausalTape_initial]
  have hge : u.length ≤ t := by
    by_cases h : u.length ≤ t
    · exact h
    · have hle : t+1 ≤ u.length := by omega
      have hm : retained P (t+1) ≤ retained P u.length := by
        change retained (selectorPhysicalFlag S x) (t+1) ≤
          retained (selectorPhysicalFlag S x) u.length
        rw [selectorRetained_eq_length, selectorRetained_eq_length]
        exact S.select_prefix_length_mono S.start x hle
      rw [retained_succ, if_pos ht, hrank, hinit] at hm
      omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hge
  let w := selectorCausalWord S (S.run S.start u) y z n
  have hcount : retained P (u.length+n) =
      k + (S.select (S.run S.start u) w).length := by
    change retained (selectorPhysicalFlag S x) (u.length+n) = _
    rw [selectorRetained_eq_length]
    change (S.select S.start (prefixList (selectorCausalTape S u y z) (u.length+n))).length = _
    rw [selectorCausalTape_selected, List.length_append, prefix_length]
  have hindex : (S.select (S.run S.start u) w).length = j := by
    omega
  have hstate : S.run S.start (prefixList x (u.length+n)) =
      S.run (S.run S.start u) w := by
    change S.run S.start (prefixList (selectorCausalTape S u y z) (u.length+n)) = _
    rw [selectorCausalTape_word, Selector.run_append]
  have hkeep : S.keep (S.run (S.run S.start u) w) = true := by
    change S.keep (S.run S.start (prefixList x (u.length+n))) = true at ht
    exact (congrArg S.keep hstate).symm.trans ht
  have hletter : x (u.length+n) = y j := by
    change selectorCausalTape S u y z (u.length+n) = y j
    have he := congrFun (selectorCausalTape_tail S u y z) n
    change selectorCausalTape S u y z (u.length+n) =
      selectorCausalLetter S (S.run S.start u) y z w at he
    rw [he]
    change (if S.keep (S.run (S.run S.start u) w) then
      y (S.select (S.run S.start u) w).length
      else z (w.length-(S.select (S.run S.start u) w).length)) = y j
    rw [if_pos hkeep,hindex]
  change output x P (k+j) = y j
  calc
    _ = output x P (retained P (u.length+n)) :=
      congrArg (output x P) hrank.symm
    _ = x (u.length+n) := output_at_selected x P _ ht
    _ = y j := hletter

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectorCausalWord_length
#print axioms Agafonov.Algthermo.selectorCausalTail_word
#print axioms Agafonov.Algthermo.selectorCausalWord_selected
#print axioms Agafonov.Algthermo.selectorCausalWord_rank_partition
#print axioms Agafonov.Algthermo.selectorCausalTape_initial
#print axioms Agafonov.Algthermo.selectorCausalTape_tail
#print axioms Agafonov.Algthermo.selectorCausalTape_word
#print axioms Agafonov.Algthermo.selectorCausalTape_selected
#print axioms Agafonov.Algthermo.selectorCausalTape_proper_of_normal
#print axioms Agafonov.Algthermo.selectorCausalTape_output_tail
