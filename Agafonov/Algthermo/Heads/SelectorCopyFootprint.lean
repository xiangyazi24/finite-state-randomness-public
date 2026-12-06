module
public import Agafonov.Algthermo.Heads.SelectorCopyRoots
public import Agafonov.Algthermo.SelectorFreshWords
public import Agafonov.Algthermo.Heads.SelectorRankLaw
public import Agafonov.Algthermo.Heads.FairRootPredictable
@[expose] public section

/-!
# Root footprint at a stopped selector-copy word

The causal transport in *Selection-based multi-head Kamae–Weiss*
(§§3.9.2–3) exposes roots as the selected and discarded counters
advance. A stopped word at even rank only queries even roots
strictly below its next even rank and discarded roots strictly
below its consumed discarded count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped Classical

noncomputable section

/-- The finite set of roots read on one prescribed physical word. -/
def selectorCopyQueries {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) : Finset SelectorCopyRoots :=
  Finset.univ.image (fun i : Fin w.length => selectorCopyRoot S s g (w.take i.val))

/-- The selector-copy causal word uses the general finite reader
with that copy address at each step. -/
theorem selectorCopyWord_eq_causal {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (z : SelectorCopyRoots → Fin 2) (n : ℕ) :
    freshQueryWord (selectorCopyRoot S s g) z n =
      selectorCausalWord S s (rankCopyTape g (fun i => z (Sum.inl (Sum.inl i)))
          (fun i => z (Sum.inl (Sum.inr i)))) (fun i => z (Sum.inr i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [freshQueryWord,ih]
    exact (selectorCausalWord_root_read S s g z n).symm

/-- The cylinder of a physical copy word depends on its finite
root footprint, even when some observed letters share a root. -/
theorem selectorCopyCylinder_finite {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) (x y : SelectorCopyRoots → Fin 2)
    (h : ∀ i ∈ selectorCopyQueries S s g w, x i = y i) :
    freshQueryWord (selectorCopyRoot S s g) x w.length = w ↔
      freshQueryWord (selectorCopyRoot S s g) y w.length = w := by
  have hx := selectorCausalWord_root_cylinder S s g x w
  have hy := selectorCausalWord_root_cylinder S s g y w
  dsimp only at hx hy
  rw [selectorCopyWord_eq_causal S s g x w.length,selectorCopyWord_eq_causal S s g y w.length,hx,hy]
  apply forall_congr'
  intro i
  rw [h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)]

private theorem selectorConsumed_before {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (w : List (Fin 2)) (i : Fin w.length) :
    let p := w.take i.val
    if S.keep (S.run s p) then (S.select s p).length < (S.select s w).length
      else p.length-(S.select s p).length < w.length-(S.select s w).length := by
  intro p
  let tail := w.drop i.val
  have htail : tail ≠ [] := by
    intro h
    have he := congrArg List.length h
    rw [show tail.length = w.length-i.val from List.length_drop, List.length_nil] at he
    omega
  obtain ⟨a,v,hv⟩ := List.exists_cons_of_ne_nil htail
  have he : w = p++(a::v) := by rw [← hv]; exact (List.take_append_drop _ _).symm
  have hplen := S.select_length_le s p
  have hvlen := S.select_length_le (S.step (S.run s p) a) v
  by_cases hs : S.keep (S.run s p) = true
  · rw [ite_eq_left hs]
    conv_rhs => rw [he,Selector.select_append]
    simp only [List.length_append,Selector.select,ite_eq_left hs,List.length_cons]
    omega
  · rw [ite_eq_right hs]
    have hnew : (S.select s w).length =
        (S.select s p).length+(S.select (S.step (S.run s p) a) v).length := by
      conv_lhs => rw [he,Selector.select_append]
      simp only [Selector.select,ite_eq_right hs,List.length_append]
    have hwlen : w.length = p.length+v.length+1 := by
      conv_lhs => rw [he]
      simp only [List.length_append,List.length_cons,Nat.add_assoc]
    omega

private theorem firstRoot_rank_le (g : ℕ → ℕ) (r i : ℕ)
    (h : rankCopyRoot g r = Sum.inl i) : i ≤ r/2 := by
  unfold rankCopyRoot at h
  split at h
  · exact (Sum.inl.inj h).symm.le
  · split at h
    · cases h
    · exact (Sum.inl.inj h).symm.trans_le (rankCopyCount_le g _)

/-- A word that has consumed exactly an even number of selected
letters leaves every even root at or beyond that rank unread. -/
theorem selectorCopyQueries_even_fresh {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) (a i : ℕ) (h : (S.select s w).length = 2*a)
    (hi : a ≤ i) : Sum.inl (Sum.inl i) ∉ selectorCopyQueries S s g w := by
  intro hm
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  have H := selectorConsumed_before S s w j
  let p := w.take j.val
  change selectorCopyRoot S s g p = _ at hj
  unfold selectorCopyRoot at hj
  by_cases hb : S.keep (S.run s p) = true
  · rw [ite_eq_left hb] at hj
    have hpos := firstRoot_rank_le g (S.select s p).length i (Sum.inl.inj hj)
    change (if S.keep (S.run s p) then _ else _) at H
    rw [ite_eq_left hb,h] at H
    change (S.select s p).length < 2*a at H
    omega
  · rw [ite_eq_right hb] at hj
    cases hj

/-- A discarded root whose address is at least the discarded count
of the prescribed word has not appeared in its footprint. -/
theorem selectorCopyQueries_discard_fresh {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) (i : ℕ)
    (hi : w.length-(S.select s w).length ≤ i) :
    Sum.inr i ∉ selectorCopyQueries S s g w := by
  intro hm
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  have H := selectorConsumed_before S s w j
  let p := w.take j.val
  change selectorCopyRoot S s g p = _ at hj
  unfold selectorCopyRoot at hj
  by_cases hb : S.keep (S.run s p) = true
  · rw [ite_eq_left hb] at hj
    cases hj
  · rw [ite_eq_right hb] at hj
    have h₁ := Sum.inr.inj hj
    change (if S.keep (S.run s p) then _ else _) at H
    rw [ite_eq_right hb,h₁] at H
    omega

end
end Agafonov.Algthermo.Heads
