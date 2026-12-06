module
public import Agafonov.Algthermo.SelectorReturnMarkers
@[expose] public section

/-!
# Rank-aligned blocks with rejoining returns

The unbalanced cycle case of *Selection-based multi-head Kamae–Weiss*
(§3.9.3) has two different physical durations at a common selected
count. From each retained state the same two returns can be embedded
in a block with one fixed output count. Both choices end in the same
retained state, so subsequent blocks do not reveal the choice.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

private theorem selectorRun_eq_foldl {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (w : List (Fin 2)) : S.run s w = w.foldl S.step s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (S.step s a)

private theorem selector_reach_first_keep {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (w : List (Fin 2)) (s : Fin q) (hw : S.keep (S.run s w) = true) :
    ∃ u : List (Fin 2), S.keep (S.run s u) = true ∧ S.select s u = [] := by
  induction w generalizing s with
  | nil => exact ⟨[],hw,rfl⟩
  | cons a w ih =>
    by_cases h : S.keep s = true
    · exact ⟨[],h,rfl⟩
    · obtain ⟨u,hu,hs⟩ := ih (S.step s a) hw
      exact ⟨a::u,hu,by simp [Selector.select,h,hs]⟩

private theorem selectorRankBlock_exists {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (z : Fin q) (hz : z ∈ C) (hkz : S.keep z = true) (k : ℕ)
    (s : Fin q) (hs : s ∈ C) (hks : S.keep s = true) :
    ∃ w : List (Fin 2), (S.select s w).length = k ∧ S.keep (S.run s w) = true := by
  induction k generalizing s with
  | zero => exact ⟨[],rfl,hks⟩
  | succ k ih =>
    have ha := hC.2.1 s hs 0
    obtain ⟨a,ha'⟩ := hC.2.2 (S.step s 0) ha z hz
    have hr : S.run (S.step s 0) a = z := (selectorRun_eq_foldl S _ _).trans ha'
    obtain ⟨u,hu,hsel⟩ := selector_reach_first_keep S a (S.step s 0) (by rwa [hr])
    let t := S.run (S.step s 0) u
    have ht : t ∈ C := selectorClass_run_mem S C hC _ ha _
    obtain ⟨v,hv,hkeep⟩ := ih t ht hu
    refine ⟨(0::u)++v,?_,?_⟩
    · rw [Selector.select_append, List.length_append]
      change (S.select s (0::u)).length + (S.select t v).length = k+1
      simp only [Selector.select,hks,ite_true,hsel,List.length_singleton,hv]
      omega
    · simpa only [Selector.run_append, Selector.run] using hkeep

/-- At a fixed selected count, words ending at a retained state are
prefix-incomparable unless they are equal. -/
theorem selectorRankBlock_no_extension {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (u v w : List (Fin 2)) (hkeep : S.keep (S.run s u) = true)
    (huv : (S.select s u).length = (S.select s v).length) (he : u++w = v) : w = [] := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [← he, Selector.select_append, List.length_append] at huv
    simp only [Selector.select, hkeep, ite_true, List.length_cons] at huv
    omega

/-- A common rank-block size and a common nonzero displacement of
physical duration work from every retained state in the unbalanced
class. The two block words end in the same retained state. -/
theorem selectorRankBlock_rejoining {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (z : Fin q) (hz : z ∈ C) (hkz : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s →
        ((S.select s w).length : ℝ) = δ * (w.length : ℝ)) :
    ∃ K Δ : ℕ, 0 < K ∧ 0 < Δ ∧ ∀ s ∈ C, S.keep s = true →
      ∃ u v : List (Fin 2), (S.select s u).length = K ∧ (S.select s v).length = K ∧
        S.keep (S.run s u) = true ∧ S.run s u = S.run s v ∧ v.length = u.length+Δ := by
  classical
  obtain ⟨a,b,ha,hb,hcnt,hceq,hlen,_,_⟩ := selectorClass_equalCountMarkers S C hC z hz hkz hbad
  have hordered : ∃ a b : List (Fin 2), S.run z a = z ∧ S.run z b = z ∧
      0 < (S.select z a).length ∧ (S.select z a).length = (S.select z b).length ∧
      a.length < b.length := by
    rcases lt_or_gt_of_ne hlen with h | h
    · exact ⟨a,b,ha,hb,hcnt,hceq,h⟩
    · exact ⟨b,a,hb,ha,hceq ▸ hcnt,hceq.symm,h⟩
  obtain ⟨a,b,ha,hb,hcnt,hceq,hlen⟩ := hordered
  let access (s : Fin q) := if hs : s ∈ C then Classical.choose (hC.2.2 s hs z hz) else []
  let c := (S.select z a).length
  let K := C.sup (fun s => (S.select s (access s)).length) + c
  let Δ := b.length-a.length
  refine ⟨K,Δ,by dsimp [K,c]; omega,by dsimp [Δ]; omega, ?_⟩
  intro s hs _
  let r := (S.select s (access s)).length
  have hr : r+c ≤ K :=
    Nat.add_le_add_right (Finset.le_sup (f := fun s => (S.select s (access s)).length) hs) _
  have hacc : S.run s (access s) = z := by
    rw [selectorRun_eq_foldl]
    simpa only [access, dite_eq_left hs] using Classical.choose_spec (hC.2.2 s hs z hz)
  obtain ⟨w,hcount,hkeep⟩ := selectorRankBlock_exists S C hC z hz hkz (K-(r+c)) z hz hkz
  refine ⟨access s ++ (a++w),access s ++ (b++w),?_,?_,?_,?_,?_⟩
  · simp only [Selector.select_append, List.length_append, hacc, ha, hcount]
    change r+(c+(K-(r+c))) = K
    omega
  · simp only [Selector.select_append, List.length_append, hacc, hb, ← hceq, hcount]
    change r+(c+(K-(r+c))) = K
    omega
  · simpa only [Selector.run_append, hacc, ha] using hkeep
  · simp only [Selector.run_append,hacc,ha,hb]
  · simp only [List.length_append,Δ]
    omega

end Agafonov.Algthermo.Heads
