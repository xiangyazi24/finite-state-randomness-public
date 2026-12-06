module
public import Agafonov.Algthermo.Heads.SelectorDiscardClock
@[expose] public section

/-!
# Retentions forced by patterns in the discarded stream

In the unbalanced selector construction (§3.9.1), aligned copies
of a common forcing word on the discarded stream force distinct
retentions. This is a deterministic bound for every prescribed
selected stream.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

private theorem selectorRetainCount_card {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (N : ℕ) :
    ((Finset.range N).filter (fun n =>
      S.keep (S.run s (selectorCausalWord S s y z n)) = true)).card =
        (S.select s (selectorCausalWord S s y z N)).length := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.range_add_one,Finset.filter_insert,selectorCausalWord,Selector.select_append,
      List.length_append,← ih]
    cases h : S.keep (S.run s (selectorCausalWord S s y z N))
    · simp [h,Selector.select]
    · simp [h,Selector.select]

/-- A span of the discarded stream equal to a common forcing word
cannot also be a completely discarded physical span. -/
theorem selectorDiscardMatch_forces_retain {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (s : Fin q) (hs : s ∈ C)
    (t : Fin q) (ht : S.keep t = true) (W : List (Fin 2))
    (hW : ∀ s ∈ C, ∃ u v : List (Fin 2), W = u++([0]++v) ∧ S.run s u = t)
    (y z : ℕ → Fin 2) (N : ℕ)
    (hz : prefixList (fun i => z (selectorDiscardCount S s y z N+i)) W.length = W) :
    ∃ i < W.length, S.keep (S.run s (selectorCausalWord S s y z (N+i))) = true := by
  by_contra! hn
  have hdiscard (i : ℕ) (hi : i < W.length) :
      S.keep (S.run s (selectorCausalWord S s y z (N+i))) = false := by
    simpa only [Bool.not_eq_true] using hn i hi
  let u := selectorCausalWord S s y z N
  have hu : S.run s u ∈ C := selectorClass_run_mem S C hC s hs u
  obtain ⟨i,hi,hkeep⟩ := selectorCommonWord_forces_retention S C t ht W hW
    (S.run s u) hu (fun j => z (selectorDiscardCount S s y z N+j)) hz
  have H := hdiscard i hi
  rw [selectorDiscardWord_of_noRetain S s y z N i (fun j hj => hdiscard j (hj.trans hi)),
    Selector.run_append] at H
  exact Bool.false_ne_true (H.symm.trans hkeep)

/-- The number of complete aligned forcing blocks consumed by the
discarded clock is a lower bound for the number of retentions. -/
theorem selectorDiscardMatch_count_le {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (s : Fin q) (hs : s ∈ C)
    (t : Fin q) (ht : S.keep t = true) (W : List (Fin 2))
    (hW : ∀ s ∈ C, ∃ u v : List (Fin 2), W = u++([0]++v) ∧ S.run s u = t)
    (_hL : 0 < W.length) (y z : ℕ → Fin 2) (N : ℕ) :
    ((Finset.range (selectorDiscardCount S s y z N/W.length)).filter
      (fun j => prefixList (fun i => z (j*W.length+i)) W.length = W)).card ≤
        (S.select s (selectorCausalWord S s y z N)).length := by
  let L := W.length
  let D := selectorDiscardCount S s y z
  let K := (Finset.range (D N/L)).filter (fun j => prefixList (fun i => z (j*L+i)) L = W)
  have hcut (j : ℕ) (hj : j ≤ D N) : ∃ n, j ≤ D n := ⟨N,hj⟩
  let τ (j : ℕ) (hj : j ≤ D N) := Nat.find (hcut j hj)
  have hτ (j : ℕ) (hj : j ≤ D N) : D (τ j hj) = j :=
    selectorDiscardCount_find S s y z j (hcut j hj)
  have hτN (j : ℕ) (hj : j ≤ D N) : τ j hj ≤ N := Nat.find_min' _ hj
  have hm (j k : ℕ) (hj : j ≤ D N) (hk : k ≤ D N) (hjk : j ≤ k) :
      τ j hj ≤ τ k hk := Nat.find_min' _ (by rw [hτ k hk]; exact hjk)
  have H (j : K) : ∃ n < N, D n < (j.val+1)*L ∧ j.val*L ≤ D n ∧
      S.keep (S.run s (selectorCausalWord S s y z n)) = true := by
    obtain ⟨hreg,hletter⟩ := Finset.mem_filter.mp j.property
    have hhi : (j.val+1)*L ≤ D N := by
      apply (Nat.mul_le_mul_right L (Nat.succ_le_of_lt (Finset.mem_range.mp hreg))).trans
      exact Nat.div_mul_le_self _ _
    have hlo : j.val*L ≤ D N := (Nat.mul_le_mul_right L (Nat.le_succ _)).trans hhi
    let a := τ (j.val*L) hlo
    let b := τ ((j.val+1)*L) hhi
    have hab : a ≤ b := hm _ _ hlo hhi (Nat.mul_le_mul_right L (Nat.le_succ _))
    have ha : D a = j.val*L := hτ _ hlo
    have hb : D b = (j.val+1)*L := hτ _ hhi
    have hex : ∃ i < b-a, S.keep (S.run s (selectorCausalWord S s y z (a+i))) = true := by
      by_contra! hn
      have hno (i : ℕ) (hi : i < b-a) :
          S.keep (S.run s (selectorCausalWord S s y z (a+i))) = false := by
        simpa only [Bool.not_eq_true] using hn i hi
      have hD := selectorDiscardCount_add_of_noRetain S s y z a (b-a) hno
      change D (a+(b-a)) = D a+(b-a) at hD
      rw [Nat.add_sub_of_le hab,ha,hb,Nat.succ_mul] at hD
      have he : b-a = L := by omega
      obtain ⟨i,hi,hw⟩ := selectorDiscardMatch_forces_retain S C hC s hs t ht W hW y z a
        (by change prefixList (fun i => z (D a+i)) L = W; rw [ha]; exact hletter)
      exact hn i (by rw [he]; exact hi) hw
    obtain ⟨i,hi,hkeep⟩ := hex
    have hib : a+i < b := by omega
    have hilow : D a ≤ D (a+i) := selectorDiscardCount_mono S s y z (Nat.le_add_right _ _)
    have hihi : D (a+i) < (j.val+1)*L := lt_of_not_ge (Nat.find_min (hcut _ hhi) hib)
    refine ⟨a+i,hib.trans_le (hτN _ hhi),hihi,ha ▸ hilow,hkeep⟩
  choose n hn hnhi hnlo hkeep using H
  rw [← selectorRetainCount_card S s y z N]
  change K.card ≤ _
  rw [show K.card = (Finset.univ : Finset K).card by simp]
  apply Finset.card_le_card_of_injOn n
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hn j),hkeep j⟩
  · intro i _ j _ he
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((not_lt_of_ge ((Nat.mul_le_mul_right L h).trans (hnlo j)))
        (he ▸ hnhi i)).elim
    · exact h
    · exact ((not_lt_of_ge ((Nat.mul_le_mul_right L h).trans (hnlo i)))
        (he.symm ▸ hnhi j)).elim

end
end Agafonov.Algthermo.Heads
