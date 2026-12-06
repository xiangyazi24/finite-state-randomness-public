module
public import Agafonov.Algthermo.Heads.FlaggedRootWindows
public import Agafonov.Algthermo.Heads.RankCopyPlateau
@[expose] public section

/-!
# Source ranks of a flag-and-copy block inside one lag phase

In the flag-and-copy construction of *Selection-based multi-head
Kamae–Weiss* (§3.7.2), a block inside a lag phase copies only from
a short interval of earlier selected ranks. This places all potentially
shared roots before the block and identifies the old query cells that
would need to be excluded.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

private theorem rankCopyCount_caught_up (g : ℕ → ℕ) (a i : ℕ)
    (hi : a+g a < i) (hflat : ∀ j, a ≤ j → j < i → g j = g a) :
    rankCopyCount g i = i-g a := by
  have hdecomp : a+(i-a) = i := by omega
  have hd : i-a ≠ 0 := by omega
  have hf (j : ℕ) (hj : j < i-a) : g (a+j) = g a := hflat _ (by omega) (by omega)
  have H := rankCopyCount_plateau g a (i-a) hf
  rw [hdecomp,ite_eq_right hd,max_eq_right ((rankCopyCount_le g a).trans (by omega))] at H
  exact H

private theorem rank_window_bounds (f : ℕ → Fin 2) (N L t : ℕ) (ht : N ≤ t ∧ t < N+L) :
    retained (fun j => f j = 1) N ≤ retained (fun j => f j = 1) t ∧
    retained (fun j => f j = 1) t ≤ retained (fun j => f j = 1) N + L := by
  have h := retainedIntervalBound (fun j => f j = 1) N (t-N)
  rw [Nat.add_sub_of_le ht.1] at h
  exact ⟨h.1,h.2.trans (Nat.add_le_add_left (by omega) _)⟩

/-- In a clean rank block all odd-rank copy addresses are in the short
range starting `2*g(a)+2` ranks before the first leader rank. -/
theorem flaggedCopy_source_rank_interval (g : ℕ → ℕ) (f : ℕ → Fin 2)
    (N L a : ℕ) (hgL : L < g a)
    (hstart : a+g a < retained (fun j => f j = 1) N/2)
    (hflat : ∀ i, a ≤ i → i ≤ retained (fun j => f j = 1) N/2+L → g i = g a)
    (t : ℕ) (ht : N ≤ t ∧ t < N+L) (hodd : retained (fun j => f j = 1) t % 2 = 1) :
    let R := retained (fun j => f j = 1) N
    let r := retained (fun j => f j = 1) t
    let source := 2*rankCopyCount g (r/2)
    R-(2*g a+2) ≤ source ∧ source ≤ R-(2*g a+2)+L+2 ∧ source < R := by
  intro R r source
  have ⟨hr₁,hr₂⟩ := rank_window_bounds f N L t ht
  change R ≤ r at hr₁
  change r ≤ R+L at hr₂
  change a+g a < R/2 at hstart
  change r%2=1 at hodd
  have his : a+g a < r/2 := by omega
  have him : r/2 ≤ R/2+L := by omega
  have H := rankCopyCount_caught_up g a (r/2) his (fun j hj₁ hj₂ => hflat _ hj₁ (hj₂.le.trans him))
  dsimp only [source]
  rw [H]
  omega

/-- The non-contact condition on selected source ranks suffices for
freshness of every leader data root, including fresh odd ranks
and unselected filler cells. -/
theorem flaggedPairRoot_clean_window (g : ℕ → ℕ) (f : ℕ → Fin 2)
    (N L a : ℕ) (old : Set ℕ) (hold : ∀ t ∈ old, t < N)
    (hgL : L < g a) (hstart : a+g a < retained (fun j => f j = 1) N/2)
    (hflat : ∀ i, a ≤ i → i ≤ retained (fun j => f j = 1) N/2+L → g i = g a)
    (hclean : ∀ t ∈ old, f t = 1 →
      let R := retained (fun j => f j = 1) N
      let r := retained (fun j => f j = 1) t
      ¬ (R-(2*g a+2) ≤ r ∧ r ≤ R-(2*g a+2)+L+2)) :
    Set.InjOn (flaggedPairRoot g f) (Set.Ico N (N+L)) ∧
      ∀ u ∈ old, ∀ v ∈ Set.Ico N (N+L), flaggedPairRoot g f u ≠ flaggedPairRoot g f v := by
  apply flaggedPairRoot_separation g f old (Set.Ico N (N+L))
    (fun t ht v hv => (hold t ht).trans_le (Set.mem_Ico.mp hv).1)
  intro v hv _
  dsimp only
  intro hodd _ u hu hflag he
  have ⟨h₁,h₂,h₃⟩ := flaggedCopy_source_rank_interval g f N L a hgL hstart hflat v hv hodd
  rcases hu with hp | hp
  · exact hclean u hp hflag ⟨he.symm ▸ h₁, he.symm ▸ h₂⟩
  · have hR := (rank_window_bounds f N L u hp).1
    exact (not_lt_of_ge hR) (he.symm ▸ h₃)

end Agafonov.Algthermo.Heads
