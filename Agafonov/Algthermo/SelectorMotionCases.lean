import Agafonov.Algthermo.SelectionFiniteDriver
import Agafonov.Algthermo.AdaptiveLagRecurrence
import Agafonov.Algthermo.FiniteRecurrenceSupport

namespace Agafonov.Algthermo

open Filter Multihead

noncomputable section

/-- An actual free-graph state retains the scanned tail symbol as
well as the finite control. -/
def selectorFreeState {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) : Fin q × Fin 2 :=
  ((R.run x n).1, x ((R.run x n).2 0))

/-- Every physical step is an edge in the free graph. When the
tail stops, its symbol is unchanged; when it advances, the second
label is the actual newly reached symbol. -/
theorem selectorFreeState_succ {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) :
    selectorFreeState R x (n + 1) =
      freeSelectorStep R (selectorFreeState R x n)
        (x n, x ((R.run x (n + 1)).2 0)) := by
  let s := R.run x n
  let v : View 2 1 := (fun i => x (s.2 i), x n)
  have hv : v = (fun _ => x (s.2 0), x n) := by
    apply Prod.ext
    · funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [hi]
    · rfl
  let z := R.step s.1 v
  change (z.1, x (s.2 0 + (z.2 0).toNat)) =
    freeSelectorStep R (s.1, x (s.2 0))
      (x n, x (s.2 0 + (z.2 0).toNat))
  unfold freeSelectorStep
  change (z.1, x (s.2 0 + (z.2 0).toNat)) =
    ((R.step s.1 (fun _ => x (s.2 0), x n)).1,
      if (R.step s.1 (fun _ => x (s.2 0), x n)).2 0 then
        x (s.2 0 + (z.2 0).toNat) else x (s.2 0))
  rw [← hv]
  change (z.1, x (s.2 0 + (z.2 0).toNat)) =
    (z.1, if z.2 0 then x (s.2 0 + (z.2 0).toNat) else x (s.2 0))
  cases z.2 0 <;> simp

/-- The finite free graph has only finitely many states. Every
state on the sufficiently late actual run recurs arbitrarily late.
This does not assert graph closure for unused labels. -/
theorem selectorFreeState_eventually_recurrent {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) :
    ∃ N, ∀ n ≥ N, ∀ K, ∃ m ≥ K,
      selectorFreeState R x m = selectorFreeState R x n :=
  eventually_recurrentValue (selectorFreeState R x)

/-- Separate the eventual stationary and constant-gap cases from
the regime in which both clocks diverge. The pinned trailer-speed
theorem gives a positive lower speed for the trailer in the latter
case; a uniform lower gap speed is a distinct further requirement. -/
theorem selectorMotion_cases {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (hx : DimensionNormal 2 x) :
    (∃ N j : ℕ, ∀ n ≥ N, (R.run x n).2 0 = j) ∨
    (∃ N d : ℕ, ∀ n ≥ N, (R.run x n).2 0 = n - d) ∨
    ((∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ (R.run x n).2 0) ∧
      (∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ n - (R.run x n).2 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ ((R.run x n).2 0 : ℝ)) := by
  let G := finiteSelectionDriver (b := 2) (by decide) R
  have hp (n : ℕ) : G.position x n 0 = (R.run x n).2 0 := by
    change (G.run x n).2 0 = _
    rw [finiteSelectionDriver_run]
  by_cases htail : ∃ B : ℕ, ∀ n, G.position x n 0 ≤ B
  · obtain ⟨N, hN⟩ := boundedTrailer_eventually_constant G x htail
    refine Or.inl ⟨N, G.position x N 0, ?_⟩
    intro n hn
    exact (hp n).symm.trans (hN n hn)
  · by_cases hgap : ∃ B : ℕ, ∀ n, trailerGap G x n ≤ B
    · obtain ⟨N, d, hN⟩ := boundedTrailerGap_eventually_position G x hgap
      refine Or.inr (Or.inl ⟨N, d, ?_⟩)
      intro n hn
      exact (hp n).symm.trans (hN n hn)
    · have htail' := unboundedMonotoneClock (trailerPosition_monotone G x) htail
      have hgap' := unboundedMonotoneClock (trailerGap_monotone G x) hgap
      have hnormal := dimensionNormal_isNormal (by decide : 2 ≤ (2 : ℕ)) x hx
      have hun : ∀ K, ∃ n, K ≤ G.position x n 0 := by
        intro K
        obtain ⟨N, hN⟩ := htail' K
        exact ⟨N, hN N le_rfl⟩
      obtain ⟨δ, hδ, hspeed⟩ :=
        trailerSpeed (by decide : 2 ≤ (2 : ℕ)) x hnormal q G hun
      refine Or.inr (Or.inr ⟨?_, ?_, δ, hδ, ?_⟩)
      · intro K
        obtain ⟨N, hN⟩ := htail' K
        refine ⟨N, ?_⟩
        intro n hn
        rw [← hp n]
        exact hN n hn
      · intro K
        obtain ⟨N, hN⟩ := hgap' K
        refine ⟨N, ?_⟩
        intro n hn
        rw [← hp n]
        exact hN n hn
      · filter_upwards [hspeed] with n hn
        rw [← hp n]
        exact hn

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectorFreeState_succ
#print axioms Agafonov.Algthermo.selectorFreeState_eventually_recurrent
#print axioms Agafonov.Algthermo.selectorMotion_cases
