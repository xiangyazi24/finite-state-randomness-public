module
public import Agafonov.Algthermo.Heads.SelectorRankTimes
public import Agafonov.Algthermo.Heads.SelectorDiscardSupply
public import Agafonov.Algthermo.Heads.SelectorDiscardWindows
@[expose] public section

/-!
# The physical clock of the retained ranks

The causal selector source of *Selection-based multi-head
Kamae–Weiss* (§3.9.1) has a strictly increasing retained-rank
clock. The linear discarded-stream supply bounds its growth
and the logarithmic window estimate bounds its gaps.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead
open scoped Classical

noncomputable section

/-- Physical time of a retained rank, defined by the first matching
cutoff whenever one exists. -/
def selectorPosition {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (r : ℕ) : ℕ :=
  if h : ∃ n, selectorCopyAtRank S s g x r n then Nat.find h else 0

/-- The position clock realizes every attained retained rank. -/
theorem selectorPosition_spec {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (r : ℕ)
    (h : ∃ n, selectorCopyAtRank S s g x r n) :
    selectorCopyAtRank S s g x r (selectorPosition S s g x r) := by
  rw [selectorPosition,dite_eq_left h]
  exact Nat.find_spec h

/-- The retained-rank clock is strictly increasing when every
rank is attained. -/
theorem selectorPosition_strictMono {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2)
    (h : ∀ r, ∃ n, selectorCopyAtRank S s g x r n) :
    StrictMono (selectorPosition S s g x) := by
  intro i j hij
  obtain ⟨n,hn,hs⟩ := selectorCopyAtRank_exists_before S s g x i j _ hij
    (selectorPosition_spec S s g x j (h j))
  rw [← selectorCopyAtRank_unique S s g x i n _ hs (selectorPosition_spec S s g x i (h i))]
  exact hn

/-- A uniform linear upper bound on time in terms of the count
gives totality and the same linear bound for the position clock. -/
theorem selectorPosition_of_linear_time {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (B : ℕ)
    (hB : ∀ n, n ≤ B*((S.select s (freshQueryWord (selectorCopyRoot S s g) x n)).length+1)) :
    ∀ r, (∃ n, selectorCopyAtRank S s g x r n) ∧ selectorPosition S s g x r ≤ B*(r+1) := by
  intro r
  let N := B*(r+1)+1
  let T := freshQueryTape (selectorCopyRoot S s g) x
  have hN : r < (S.select s (freshQueryWord (selectorCopyRoot S s g) x N)).length := by
    by_contra! h
    have H := Nat.mul_le_mul_left B (Nat.add_le_add_right h 1)
    have H' := (hB N).trans H
    dsimp [N] at H'
    omega
  have ht : r < (S.select s (prefixList T N)).length := by
    simpa only [T,freshQueryTape_word] using hN
  obtain ⟨n,hn,hs⟩ := selectorRankStop_take_exists S s (prefixList T N) r ht
  have hlen : n ≤ N := by rw [prefix_length] at hn; exact hn.le
  have htake : (prefixList T N).take n = prefixList T n := by
    have H := prefix_add T n (N-n)
    rw [Nat.add_sub_of_le hlen] at H
    rw [H,List.take_left' (prefix_length _ _)]
  have hn' : selectorCopyAtRank S s g x r n := by
    rw [htake] at hs
    simpa only [selectorCopyAtRank,T,freshQueryTape_word] using hs
  have h := selectorPosition_spec S s g x r ⟨n,hn'⟩
  refine ⟨⟨n,hn'⟩,?_⟩
  have H := hB (selectorPosition S s g x r)
  rw [show (S.select s (freshQueryWord (selectorCopyRoot S s g) x (selectorPosition S s g x r))).length = r
    from h.1] at H
  exact H

/-- On the fair selector-copy source every rank is attained, and
all physical positions satisfy a linear upper bound. -/
theorem selectorPosition_ae_linear {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (hs : s ∈ C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true) (g : ℕ → ℕ) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∃ B : ℕ,
      ∀ r, (∃ n, selectorCopyAtRank S s g x r n) ∧ selectorPosition S s g x r ≤ B*(r+1) := by
  filter_upwards [selectorDiscard_ae_linear_time (Sum.inr : ℕ → SelectorCopyRoots)
    Sum.inr_injective S C hC z hz hk] with x hx
  obtain ⟨B,hB⟩ := hx
  refine ⟨B,selectorPosition_of_linear_time S s g x B (fun n => ?_)⟩
  rw [selectorCopyWord_eq_causal]
  exact hB s hs _ n

private theorem selectorCopyCount_succ {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (n : ℕ) :
    let u := freshQueryWord (selectorCopyRoot S s g) x n
    (S.select s (freshQueryWord (selectorCopyRoot S s g) x (n+1))).length =
      (S.select s u).length+(S.keep (S.run s u)).toNat := by
  intro u
  rw [freshQueryWord,Selector.select_append,List.length_append]
  change (S.select s u).length+
      (S.select (S.run s u) [x (selectorCopyRoot S s g u)]).length = _
  cases h : S.keep (S.run s u) <;> simp [h,Selector.select]

/-- A later retained position limits the next clock gap even if
the later position is given without its rank. -/
theorem selectorPosition_succ_le_of_retain {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2)
    (htotal : ∀ r, ∃ n, selectorCopyAtRank S s g x r n) (r n : ℕ)
    (hn : selectorPosition S s g x r < n)
    (hk : S.keep (S.run s (freshQueryWord (selectorCopyRoot S s g) x n)) = true) :
    selectorPosition S s g x (r+1) ≤ n := by
  let P := selectorPosition S s g x
  let K (v : ℕ) := (S.select s (freshQueryWord (selectorCopyRoot S s g) x v)).length
  have hmono : Monotone K := by
    apply monotone_nat_of_le_succ
    intro n
    unfold K
    rw [selectorCopyCount_succ]
    exact Nat.le_add_right _ _
  have hP := selectorPosition_spec S s g x r (htotal r)
  have hs : K (P r+1) = r+1 := by
    unfold K
    rw [selectorCopyCount_succ,hP.1,hP.2]
    rfl
  have hn' := hmono (show P r+1 ≤ n from hn)
  rw [hs] at hn'
  have hx : selectorCopyAtRank S s g x (K n) n := ⟨rfl,hk⟩
  have he := selectorCopyAtRank_unique S s g x (K n) _ n
    (selectorPosition_spec S s g x (K n) (htotal (K n))) hx
  exact ((selectorPosition_strictMono S s g x htotal).monotone hn').trans_eq he

/-- The position clock has logarithmically bounded gaps before
each prescribed dyadic physical horizon. -/
theorem selectorPosition_ae_gap {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (hs : s ∈ C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true) (g : ℕ → ℕ) (c : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∀ᶠ j : ℕ in atTop,
      ∀ r, selectorPosition S s g x r+1 ≤ 2^(j+c) →
        selectorPosition S s g x (r+1) ≤ selectorPosition S s g x r+D*(j+1) := by
  obtain ⟨D,hD,hgap⟩ := selectorDiscard_ae_short_gap (Sum.inr : ℕ → SelectorCopyRoots)
    Sum.inr_injective S C hC z hz hk c
  refine ⟨D,hD,?_⟩
  filter_upwards [hgap,selectorPosition_ae_linear S s C hC hs z hz hk g] with x hx hclock
  obtain ⟨B,hB⟩ := hclock
  let P := selectorPosition S s g x
  let y := rankCopyTape g (fun i => x (.inl (.inl i))) (fun i => x (.inl (.inr i)))
  let v (i : ℕ) := x (.inr i)
  filter_upwards [hx] with j hj
  intro r hr
  have hbound : selectorDiscardCount S s y v (P r+1) ≤ 2^(j+c) :=
    (Nat.sub_le _ _).trans hr
  obtain ⟨i,hi,hkeep⟩ := hj s hs y (P r+1) hbound
  have hlt : P r < P r+1+i := by omega
  have H := selectorPosition_succ_le_of_retain S s g x (fun r => (hB r).1) r
    (P r+1+i) hlt (by rwa [selectorCopyWord_eq_causal])
  change P (r+1) ≤ P r+1+i at H
  change P (r+1) ≤ P r+D*(j+1)
  omega

end
end Agafonov.Algthermo.Heads
