import Agafonov.Kamae1973.JoiningLift
import Agafonov.Kamae1973.DiagonalConcatenation

/-!
# Theorem 2, first clause: lifting a limit profile to a joining

Kamae (1973), Theorem 2 (§4.2 of the proof plan): if the second marginal of a
joining `ν` is the limit profile of `β` along `S`, then some first coordinate
`α` makes `ν` the limit profile of the pair sequence `(α, β)` along `S`.

The fixed-accuracy lifts of `JoiningLift`, with accuracy `1 / (j + 1)` on
pair words of length at most `j + 1`, are pasted along cut points `M m` in
`S` past their accuracy thresholds; the pair sequence of the pasted first
coordinate is the pasted pair sequence, so the word-count estimate
`diagonal_block_error` applies at the cutoffs of `S`.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- Kamae (1973), Theorem 2, first clause: a joining whose second marginal is
the limit profile of `β` along `S` is the limit profile along `S` of a pair
sequence with second coordinate `β`. -/
theorem joining_lift_along
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (ν : BlockFamily (A × C)) (β : ℕ → C) (S : Set ℕ)
    (hβ : IsLimitProfile β S (secondMarginal ν)) :
    ∃ α : ℕ → A,
      IsLimitProfile (fun i => (α i, β i)) S ν := by
  classical
  obtain ⟨F⟩ : Nonempty (∀ j : ℕ, FixedAccuracyJoiningLift ν β S (j + 1) (1 / ((j : ℝ) + 1))) :=
    ⟨fun j => Classical.choice (exists_fixed_accuracy_joining_lift ν β S hβ (j + 1)
      (1 / ((j : ℝ) + 1)) (Nat.succ_pos j) (by positivity))⟩
  obtain ⟨αs, hαs⟩ : ∃ αs : ℕ → ℕ → A, ∀ j, αs j = (F j).α := ⟨fun j => (F j).α, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ℕ → A × C, γ = fun j i => (αs j i, β i) := ⟨_, rfl⟩
  have hR : ∀ j : ℕ, ∃ R : ℕ, ∀ N ≥ R, N ∈ S → ∀ k ≤ j + 1, ∀ w : Fin k → A × C,
      |empiricalLaw (γ j) N k w - ν.law k w| < 1 / ((j : ℝ) + 1) := by
    intro j
    rw [hγ]
    simp only [hαs j]
    exact eventually_atTop.1 (eventually_inf_principal.1 (F j).pair_accuracy_eventually)
  choose R hR using hR
  obtain ⟨M, hM0, hMs⟩ : ∃ M : ℕ → ℕ, (M 0 ∈ S ∧ R 1 < M 0) ∧
      ∀ m, M (m + 1) ∈ S ∧ (m + 2) * (M m + 1) + R (m + 2) < M (m + 1) :=
    ⟨diagonalCuts hβ.1 (fun m Mm => (m + 2) * (Mm + 1) + R (m + 2)) (R 1),
      diagonalCuts_zero _ _ _, fun m => diagonalCuts_succ _ _ _ m⟩
  have hgrow : ∀ m, (m + 2) * (M m + 1) ≤ M (m + 1) := fun m =>
    (Nat.le_add_right _ _).trans (hMs m).2.le
  have hMS : ∀ m, M m ∈ S := fun m => by
    cases m with
    | zero => exact hM0.1
    | succ m => exact (hMs m).1
  have hMR : ∀ m, R (m + 1) ≤ M m := fun m => by
    cases m with
    | zero => exact hM0.2.le
    | succ m => exact le_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hMs m).2)
  have hMmono : StrictMono M := by
    refine strictMono_nat_of_lt_succ (fun m => ?_)
    have h := Nat.le_mul_of_pos_left (M m + 1) (by omega : 0 < m + 2)
    calc M m < M m + 1 := Nat.lt_succ_self _
      _ ≤ (m + 2) * (M m + 1) := h
      _ ≤ M (m + 1) := hgrow m
  have hMpos : ∀ m, 0 < M m := fun m => by
    cases m with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) hM0.2
    | succ m => exact lt_of_le_of_lt (Nat.zero_le _) (hMs m).2
  have hacc : ∀ m N, M m ≤ N → N ∈ S → ∀ k ≤ m + 2, ∀ u : Fin k → A × C,
      |(wordCount (γ (m + 1)) (List.ofFn u) N : ℝ) - (N : ℝ) * ν.law k u| ≤
        (N : ℝ) / ((m : ℝ) + 2) := by
    intro m N hN hNS k hk u
    have h := hR (m + 1) N ((hMR m).trans hN) hNS k hk u
    have h' := count_error_of_empirical (γ (m + 1)) u N (ν.law k u) _ h
    have heq : (N : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) = (N : ℝ) / ((m : ℝ) + 2) := by
      push_cast
      ring
    rwa [heq] at h'
  have hpair : (fun i => (diagonalPaste hMmono αs i, β i)) = diagonalPaste hMmono γ := by
    funext i
    rw [hγ]
    rfl
  refine ⟨diagonalPaste hMmono αs, hβ.1, fun k u => ?_⟩
  rw [hpair]
  have h0 : Tendsto (fun N : ℕ => empiricalLaw (diagonalPaste hMmono γ) N k u - ν.law k u)
      (atTop ⊓ 𝓟 S) (𝓝 0) := by
    refine tendsto_zero_of_segment_bound hMmono S _ (2 * (k : ℝ) + 5)
      (by positivity) k (fun m N hm h1 h2 hNS => ?_)
    have hNpos : (0 : ℝ) < N := by
      have := hMpos (m + 1)
      exact_mod_cast (show 0 < N by omega)
    have hE := diagonal_block_error ν γ hMmono S hacc hMS hgrow m N k u (by omega)
      hNS h1 h2.le
    have heq : empiricalLaw (diagonalPaste hMmono γ) N k u - ν.law k u =
        ((wordCount (diagonalPaste hMmono γ) (List.ofFn u) N : ℝ) -
          (N : ℝ) * ν.law k u) / (N : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hNpos.ne']
      rfl
    rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    calc _ ≤ (2 * (k : ℝ) + 5) * ((N : ℝ) / ((m : ℝ) + 2)) := hE
      _ = (2 * (k : ℝ) + 5) / ((m : ℝ) + 2) * (N : ℝ) := by ring
  have := h0.add_const (ν.law k u)
  simp only [sub_add_cancel, zero_add] at this
  exact this

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.joining_lift_along
