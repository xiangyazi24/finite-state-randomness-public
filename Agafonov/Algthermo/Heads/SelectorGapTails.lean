module
public import Agafonov.Algthermo.Heads.SelectorCausalShift
public import Agafonov.Algthermo.Heads.FairWindowIndependence
public import Agafonov.Algthermo.SelectorNormalRuns
@[expose] public section

/-!
# Geometric waiting bounds for retained positions

In the causal selector source of *Selection-based multi-head
Kamae–Weiss* (§3.9.1), the next retained letter is approached using
only fresh discarded letters. A common forcing word in a closed
class gives a geometric bound on the first retained time.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

/-- Along a segment containing no retained cells, the causal word is
the corresponding prefix of its discarded stream. -/
theorem selectorCausalWord_of_noRetain {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z : ℕ → Fin 2) (n : ℕ)
    (h : ∀ j < n, S.keep (S.run s (selectorCausalWord S s y z j)) = false) :
    selectorCausalWord S s y z n = prefixList z n ∧
      (S.select s (selectorCausalWord S s y z n)).length = 0 := by
  induction n with
  | zero => simp [selectorCausalWord]
  | succ n ih =>
      obtain ⟨hw,hk⟩ := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n)))
      let u := selectorCausalWord S s y z n
      have hn : S.keep (S.run s u) = false := h n (Nat.lt_succ_self n)
      have ha : selectorCausalLetter S s y z u = z n := by
        unfold selectorCausalLetter
        simp [hn,show (S.select s u).length = 0 from hk,
          show u.length = n from selectorCausalWord_length S s y z n]
      change u++[selectorCausalLetter S s y z u] = prefixList z (n+1) ∧
        (S.select s (u++[selectorCausalLetter S s y z u])).length = 0
      rw [ha,AdaptiveMultiheadGambler.prefixList_snoc']
      refine ⟨congrArg (fun w => w++[z n]) hw,?_⟩
      rw [Selector.select_append]
      have hnil : S.select s u = [] := List.length_eq_zero_iff.mp hk
      simp [hn,Selector.select,hnil]

/-- A word with a prescribed retained checkpoint for every class
state forces retention at some position in that word. -/
theorem selectorCommonWord_forces_retention {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (t : Fin q) (ht : S.keep t = true)
    (W : List (Fin 2))
    (hW : ∀ s ∈ C, ∃ u v : List (Fin 2), W = u++([0]++v) ∧ S.run s u = t)
    (s : Fin q) (hs : s ∈ C) (z : ℕ → Fin 2) (hz : prefixList z W.length = W) :
    ∃ i < W.length, S.keep (S.run s (prefixList z i)) = true := by
  obtain ⟨u,v,he,hreach⟩ := hW s hs
  refine ⟨u.length,by rw [he]; simp only [List.length_append,List.length_singleton]; omega,?_⟩
  have H := prefix_add z u.length ([0]++v).length
  rw [← List.length_append,← he,hz,he] at H
  have hp := (List.append_inj H.symm (prefix_length z u.length)).1
  rw [hp,hreach]
  exact ht

/-- The first retained time on a causal continuation has a geometric
tail on blocks of a fixed length, uniformly over the incoming state
and every prescribed selected stream. -/
theorem selectorFirstRetain_tail {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (t : Fin q) (ht : t ∈ C) (hk : S.keep t = true) :
    ∃ L : ℕ, 0 < L ∧ ∀ s ∈ C, ∀ (y : ℕ → Fin 2) m,
      fairRootLaw ℕ {z | ∀ i < m*L, S.keep (S.run s (selectorCausalWord S s y z i)) = false} ≤
        (1-((2 : ℝ≥0∞)⁻¹)^L)^m := by
  obtain ⟨W,hW⟩ := selectorClass_common_word S C hC t ht [0]
  let L := W.length
  have hL : 0 < L := by
    obtain ⟨u,v,he,_⟩ := hW t ht
    dsimp [L]
    rw [he]
    simp only [List.length_append,List.length_singleton]
    omega
  refine ⟨L,hL,?_⟩
  intro s hs y m
  let addr (i : Fin m) (j : Fin L) := i.val*L+j.val
  let test (_ : Fin m) (w : Fin L → Fin 2) := decide (List.ofFn w ≠ W)
  have hAddr : Function.Injective (fun p : (i : Fin m) × Fin ((fun _ : Fin m => L) i) => addr p.1 p.2) := by
    intro u v he
    have hdiv (i : Fin m) (j : Fin L) : (addr i j)/L = i.val := by
      dsimp [addr]
      rw [Nat.add_comm,Nat.mul_comm i.val L,Nat.add_mul_div_left _ _ hL,
        Nat.div_eq_of_lt j.isLt,Nat.zero_add]
    have hi : u.1 = v.1 := Fin.ext ((hdiv u.1 u.2).symm.trans
      ((congrArg (fun n : ℕ => n/L) he).trans (hdiv v.1 v.2)))
    cases u with
    | mk u₁ u₂ =>
      cases v with
      | mk v₁ v₂ =>
        dsimp at hi
        subst v₁
        exact congrArg (Sigma.mk u₁) (Fin.ext (Nat.add_left_cancel he))
  have hsub : {z : ℕ → Fin 2 | ∀ i < m*L, S.keep (S.run s (selectorCausalWord S s y z i)) = false} ⊆
      {z | (fun i => test i (fun j => z (addr i j))) = fun _ => true} := by
    intro z hz
    funext i
    change decide (prefixList (fun j => z (i.val*L+j)) L ≠ W) = true
    apply decide_eq_true
    intro he
    let s' := S.run s (prefixList z (i.val*L))
    have hs' : s' ∈ C := selectorClass_run_mem S C hC s hs _
    obtain ⟨j,hj,hkeep⟩ := selectorCommonWord_forces_retention S C t hk W hW s' hs' _ he
    have hi : i.val*L+L ≤ m*L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    have hj' : i.val*L+j < m*L := (Nat.add_lt_add_left hj _).trans_le hi
    have hh := hz _ hj'
    rw [(selectorCausalWord_of_noRetain S s y z _ (fun j hj => hz j (hj.trans hj'))).1,
      prefix_add,Selector.run_append] at hh
    exact Bool.false_ne_true (hh.symm.trans hkeep)
  apply (measure_mono hsub).trans
  rw [fairRoot_window_test_product (fun _ : Fin m => L) addr hAddr test]
  have hmass (i : Fin m) : fairRootLaw (Fin L) {w | test i w = true} =
      1-((2 : ℝ≥0∞)⁻¹)^L := by
    let w : Fin L → Fin 2 := fun j => W[j.val]
    have he : {z | test i z = true} = ({w} : Set (Fin L → Fin 2))ᶜ := by
      ext z
      change decide (List.ofFn z ≠ W) = true ↔ z ≠ w
      rw [decide_eq_true_eq,← List.ofFn_getElem (xs := W)]
      exact not_congr List.ofFn_inj
    rw [he,measure_compl (measurableSet_singleton _) (measure_ne_top _ _),measure_univ]
    congr 1
    have he' : ({w} : Set (Fin L → Fin 2)) = {z | ∀ i : Fin L, z i = w i} := by
      ext z
      exact ⟨congrFun,funext⟩
    rw [he']
    simpa only [Fintype.card_fin] using fairRoot_injective_mass (fun j : Fin L => j) w (fun _ _ h => h)
  rw [show (∏ i : Fin m, fairRootLaw (Fin L) {w | test i w = true}) = _ from
    Finset.prod_congr rfl (fun i _ => hmass i)]
  simp

end Agafonov.Algthermo.Heads
