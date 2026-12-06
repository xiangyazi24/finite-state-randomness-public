module
public import Agafonov.Algthermo.Heads.SelectorRankTimes
public import Agafonov.Algthermo.Heads.SelectorMiddleReplay
public import Agafonov.Algthermo.Heads.SelectorCopiedAtoms
@[expose] public section

/-!
# Conditional physical lag bands on the selector-copy tape

The copied-window atom estimate of *Selection-based multi-head
Kamae–Weiss* (§3.9.3) applies at actual retained-clock cutoffs.
Summing it over a finite interval gives the conditional band
estimate used for simultaneous occupation.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The time between the two retained pair ranks is a specified
physical duration. -/
def selectorPairLag {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (a p m : ℕ) : Prop :=
  ∃ n, selectorCopyAtRank S s g x (2*(a+p)) n ∧
    selectorCopyAtRank S s g x (2*(a+2*p)) (n+m)

private theorem selectorPairLag_mem_copiedDuration {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (g : ℕ → ℕ) (a p m : ℕ)
    (hp : 0 < p) (v : List (Fin 2)) (hv : selectorRankStop S s (2*a) v)
    (x : SelectorCopyRoots → Fin 2)
    (hpre : freshQueryWord (selectorCopyRoot S s g) x v.length = v)
    (h : selectorPairLag S s g x a p m) :
    x ∈ selectorCopiedDuration S s g a p m v := by
  obtain ⟨n,hn,hm⟩ := h
  let read := selectorCopyRoot S s g
  let tape := freshQueryTape read x
  let u := freshQueryWord read x n
  have hlen : u.length = n := (congrArg List.length (freshQueryTape_word read x n)).symm.trans
    (prefix_length _ _)
  have hV : selectorCopyAtRank S s g x (2*a) v.length := by
    unfold selectorCopyAtRank
    rwa [hpre]
  obtain ⟨t,ht,hcut⟩ := selectorCopyAtRank_exists_before S s g x (2*a) (2*(a+p)) n (by omega) hn
  have htV := selectorCopyAtRank_unique S s g x (2*a) t v.length hcut hV
  have hj : v.length ≤ n := by omega
  have hprefix : ∃ tail, u = v++tail := by
    have H := prefix_add tape v.length (n-v.length)
    rw [Nat.add_sub_of_le hj,freshQueryTape_word read x n,freshQueryTape_word read x v.length,hpre] at H
    exact ⟨_,H⟩
  refine ⟨u,hn,hprefix,by rw [hlen],?_⟩
  have H := selectorCopyWord_append_boundary S s g x n m
  change freshQueryWord read x (n+m) = u++_ at H
  have hN : (S.select s u).length = 2*(a+p) := hn.1
  have hm' : selectorRankStop S s (2*(a+2*p)) (freshQueryWord read x (n+m)) := hm
  rw [H] at hm'
  unfold selectorRankStop at hm'
  rw [Selector.select_append,List.length_append,hN,Selector.run_append] at hm'
  unfold selectorCausalAtRank
  refine ⟨?_,?_⟩
  · have he := hm'.1
    change 2*(a+p)+(S.select (S.run s u) (selectorCausalWord S (S.run s u)
      (fun i => x (.inl (rankCopyRoot g (2*(a+p)+i))))
      (fun i => x (.inr (n-2*(a+p)+i))) m)).length = 2*(a+2*p) at he
    rw [hlen]
    omega
  · simpa only [hN,hlen] using hm'.2

/-- A conditional lag band has mass controlled by its integer width
times the point bound, uniformly over the earlier stopped word. -/
theorem selectorPairLag_band_le {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ C, ∀ (g : ℕ → ℕ) (a p b w : ℕ), 0 < p →
      ∀ v : List (Fin 2), selectorRankStop S s (2*a) v →
      (∀ i < p, rankCopyRoot g (2*(a+p+i)+1) = .inl (a+i)) →
      fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v ∧
        ∃ m, b ≤ m ∧ m < b+w ∧ selectorPairLag S s g x a p m} ≤
        fairRootLaw SelectorCopyRoots {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v} *
          (q : ℝ≥0∞)*ENNReal.ofReal (B/Real.sqrt (((2*p : ℕ) : ℝ)+1))*(w : ℝ≥0∞) := by
  obtain ⟨B,hB,hpoint⟩ := selectorCopiedDuration_atom S C hC z hz hk hbad
  refine ⟨B,hB,?_⟩
  intro s hs g a p b w hp v hv hcopy
  let E (i : Fin w) := selectorCopiedDuration S s g a p (b+i.val) v
  have hsub : {x | freshQueryWord (selectorCopyRoot S s g) x v.length = v ∧
      ∃ m, b ≤ m ∧ m < b+w ∧ selectorPairLag S s g x a p m} ⊆ ⋃ i, E i := by
    rintro x ⟨hpre,m,hl,hh,hm⟩
    let i : Fin w := ⟨m-b,by omega⟩
    have hi : b+i.val = m := by dsimp [i]; omega
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    unfold E
    rw [hi]
    exact selectorPairLag_mem_copiedDuration S s g a p m hp v hv x hpre hm
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hf (i : Fin w) := hpoint s hs g a p (b+i.val) v hv.1 hcopy
  apply (Finset.sum_le_sum (fun i _ => hf i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ac_rfl

end
end Agafonov.Algthermo.Heads
