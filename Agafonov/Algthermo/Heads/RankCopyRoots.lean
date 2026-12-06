module
public import Agafonov.Algthermo.SelectorRankCopies
@[expose] public section

/-!
# Root collisions in ordered copy streams

The finite-window arguments of *Selection-based multi-head Kamae–Weiss*
(§§3.7.2, 3.9.2) need to identify exactly which earlier positions can
share a random bit with a current query. The two kinds of roots are the
even-rank letters and the exceptional odd-rank letters.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- The address of the root used by a rank-copy letter. -/
def rankCopyRoot (g : ℕ → ℕ) (n : ℕ) : Sum ℕ ℕ :=
  if n%2=0 then Sum.inl (n/2)
  else if rankCopyCount g (n/2+1)=rankCopyCount g (n/2) then Sum.inr (n/2)
  else Sum.inl (rankCopyCount g (n/2))

/-- The selected letter is the bit at its assigned root. -/
theorem rankCopyTape_at_root (g : ℕ → ℕ) (E O : ℕ → Fin 2) (n : ℕ) :
    rankCopyTape g E O n = Sum.elim E O (rankCopyRoot g n) := by
  unfold rankCopyTape rankCopyRoot
  split
  · rfl
  · split <;> rfl

private theorem copyCount_mono (g : ℕ → ℕ) : Monotone (rankCopyCount g) := by
  apply monotone_nat_of_le_succ
  intro i
  exact le_max_left _ _

/-- Distinct ranks can share a root only when the earlier rank is the
even source and the later rank is an ordinary copy of that source. -/
theorem rankCopyRoot_collision (g : ℕ → ℕ) (u v : ℕ) (huv : u < v)
    (h : rankCopyRoot g u = rankCopyRoot g v) :
    v%2 = 1 ∧ rankCopyCount g (v/2+1) ≠ rankCopyCount g (v/2) ∧
      u = 2*rankCopyCount g (v/2) := by
  have hm := copyCount_mono g
  have hle₁ := rankCopyCount_le g (u/2)
  have hle₂ := rankCopyCount_le g (v/2)
  by_cases hu : u%2=0
  · by_cases hv : v%2=0
    · simp only [rankCopyRoot, ite_eq_left hu, ite_eq_left hv, Sum.inl.injEq] at h
      omega
    · by_cases hv' : rankCopyCount g (v/2+1)=rankCopyCount g (v/2)
      · simp [rankCopyRoot, hu, hv, hv'] at h
      · simp only [rankCopyRoot, ite_eq_left hu, ite_eq_right hv, ite_eq_right hv', Sum.inl.injEq] at h
        exact ⟨by omega,hv',by omega⟩
  · by_cases hv : v%2=0
    · by_cases hu' : rankCopyCount g (u/2+1)=rankCopyCount g (u/2)
      · simp [rankCopyRoot, hu, hv, hu'] at h
      · simp only [rankCopyRoot, ite_eq_right hu, ite_eq_left hv, ite_eq_right hu', Sum.inl.injEq] at h
        omega
    · have hd : u/2+1 ≤ v/2 := by omega
      by_cases hu' : rankCopyCount g (u/2+1)=rankCopyCount g (u/2) <;>
        by_cases hv' : rankCopyCount g (v/2+1)=rankCopyCount g (v/2)
      · simp only [rankCopyRoot, ite_eq_right hu, ite_eq_right hv, ite_eq_left hu', ite_eq_left hv', Sum.inr.injEq] at h
        omega
      · simp [rankCopyRoot, hu, hv, hu', hv'] at h
      · simp [rankCopyRoot, hu, hv, hu', hv'] at h
      · simp only [rankCopyRoot, ite_eq_right hu, ite_eq_right hv, ite_eq_right hu', ite_eq_right hv', Sum.inl.injEq] at h
        have h₁ := hm hd
        have h₂ := hm (show u/2 ≤ u/2+1 by omega)
        omega

/-- A leader window whose copied source rank is outside the queried
ranks has distinct roots, and no earlier queried rank shares its roots. -/
theorem rankCopyRoot_leader_separation (g : ℕ → ℕ) (old leader : Set ℕ)
    (hold : ∀ u ∈ old, ∀ v ∈ leader, u < v)
    (hsource : ∀ v ∈ leader, v%2=1 →
      rankCopyCount g (v/2+1) ≠ rankCopyCount g (v/2) →
      2*rankCopyCount g (v/2) ∉ old ∪ leader) :
    Set.InjOn (rankCopyRoot g) leader ∧
      ∀ u ∈ old, ∀ v ∈ leader, rankCopyRoot g u ≠ rankCopyRoot g v := by
  have hne (u v : ℕ) (hu : u ∈ old ∪ leader) (hv : v ∈ leader) (hlt : u < v) :
      rankCopyRoot g u ≠ rankCopyRoot g v := by
    intro h
    obtain ⟨hv',hc,he⟩ := rankCopyRoot_collision g u v hlt h
    exact hsource v hv hv' hc (he ▸ hu)
  refine ⟨?_, fun u hu v hv => hne u v (Or.inl hu) hv (hold u hu v hv)⟩
  intro u hu v hv he
  rcases lt_trichotomy u v with h | h | h
  · exact (hne u v (Or.inr hu) hv h he).elim
  · exact h
  · exact (hne v u (Or.inr hv) hu h he.symm).elim

end Agafonov.Algthermo.Heads
