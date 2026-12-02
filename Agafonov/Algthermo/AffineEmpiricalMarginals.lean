import Agafonov.Algthermo.AffinePhaseExtraction
import Agafonov.Algthermo.OrderedTrackMarginals
import Mathlib.Data.Fintype.EquivFin

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Marginalizing one observed track commutes with finite empirical
counting, including the zero-cutoff convention. -/
theorem frequency_init_track {r k : ℕ}
    (y : ℕ → Fin (r + 1) → Fin k) (u : Fin r → Fin k) (N : ℕ) :
    frequency (fun t => Fin.init (y t) = u) N =
      ∑ a : Fin k, frequency (fun t => y t = Fin.snoc u a) N := by
  classical
  have E : affineEventCount (fun t => Fin.init (y t) = u) N =
      ∑ a : Fin k, affineEventCount (fun t => y t = Fin.snoc u a) N := by
    unfold affineEventCount
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : Fin.init (y t) = u
    · rw [if_pos h]
      have hword : y t = Fin.snoc u (y t (Fin.last r)) := by
        rw [← h, Fin.snoc_init_self]
      rw [Finset.sum_eq_single (y t (Fin.last r))]
      · rw [if_pos hword]
      · intro a _ ha
        have hne : y t ≠ Fin.snoc u a := by
          intro he
          apply ha
          have he' := congrFun he (Fin.last r)
          simpa using he'.symm
        rw [if_neg hne]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hne : y t ≠ Fin.snoc u a := by
        intro he
        apply h
        simpa using congrArg (fun w : Fin (r + 1) → Fin k => Fin.init w) he
      rw [if_neg hne]
  simp only [frequency_eq_affineEventCount, E, Nat.cast_sum, Finset.sum_div]

/-- A coordinatewise limiting law remains the limiting law after the
fastest track has been deleted. -/
theorem dropLastTrack_frequency_limit {r k : ℕ}
    (y : ℕ → Fin (r + 1) → Fin k) (f : ℕ → ℕ)
    (p : (Fin (r + 1) → Fin k) → ℝ)
    (hp : ∀ w, Tendsto (fun n => frequency (fun t => y t = w) (f n))
      atTop (𝓝 (p w))) :
    ∀ u, Tendsto (fun n => frequency (fun t => Fin.init (y t) = u) (f n))
      atTop (𝓝 (dropLastTrack p u)) := by
  intro u
  unfold dropLastTrack
  have H := tendsto_finsetSum (Finset.univ : Finset (Fin k))
    (fun a _ => hp (Fin.snoc u a))
  apply H.congr
  intro n
  exact (frequency_init_track y u (f n)).symm

/-- A chain of last-track deletions has an order-preserving inclusion
of precisely the initial coordinates, with the same empirical law. -/
theorem orderedTrack_frequency_limit {k r s : ℕ}
    {p : (Fin r → Fin k) → ℝ} {q : (Fin s → Fin k) → ℝ}
    (H : OrderedTrackMarginal k p q) :
    ∀ (y : ℕ → Fin r → Fin k) (f : ℕ → ℕ),
      (∀ w, Tendsto (fun n => frequency (fun t => y t = w) (f n))
        atTop (𝓝 (p w))) →
      ∃ e : Fin s → Fin r, (∀ i, (e i).val = i.val) ∧
        ∀ w, Tendsto (fun n => frequency (fun t => y t ∘ e = w) (f n))
          atTop (𝓝 (q w)) := by
  induction H with
  | same _ =>
      intro y f hp
      refine ⟨id, fun _ => rfl, ?_⟩
      intro w
      simpa only [Function.comp_id] using hp w
  | drop _ ih =>
      intro y f hp
      obtain ⟨e, he, hl⟩ := ih (fun t => Fin.init (y t)) f
        (dropLastTrack_frequency_limit y f _ hp)
      refine ⟨fun i => (e i).castSucc, he, ?_⟩
      intro w
      exact hl w

/-- The rational predictor for an ordered-track defect uses the
actual context law rather than a hypothesized uniform context. -/
theorem orderedTrack_rational_predictor {j k : ℕ} (hk : 2 ≤ k)
    (q : (Fin (j + 1) → Fin k) → ℝ)
    (hq : ∀ w, 0 ≤ q w) (hmass : (∑ w, q w) = 1)
    (hdef : ∃ u : Fin j → Fin k, ∃ a : Fin k,
      (k : ℝ) * q (Fin.snoc u a) ≠ dropLastTrack q u) :
    ∃ Q : (Fin j → Fin k) → Fin k → ℚ,
      (∀ u a, 0 < Q u a) ∧ (∀ u, ∑ a, Q u a = 1) ∧
      0 < ∑ u, ∑ a, q (Fin.snoc u a) * Real.log ((k : ℝ) * (Q u a : ℝ)) := by
  classical
  let e := Fintype.equivFin (Fin j → Fin k)
  let P : Fin (Fintype.card (Fin j → Fin k)) → Fin k → ℝ :=
    fun i a => q (Fin.snoc (e.symm i) a)
  have hs : (∑ i, ∑ a, P i a) = 1 := by
    calc
      _ = ∑ u : Fin j → Fin k, ∑ a : Fin k, q (Fin.snoc u a) :=
        e.symm.sum_comp (fun u => ∑ a : Fin k, q (Fin.snoc u a))
      _ = ∑ u, dropLastTrack q u := rfl
      _ = ∑ w, q w := dropLastTrack_sum q
      _ = 1 := hmass
  have hd : ∃ i, ∃ a : Fin k, (k : ℝ) * P i a ≠ ∑ v, P i v := by
    obtain ⟨u, a, hu⟩ := hdef
    refine ⟨e u, a, ?_⟩
    simpa only [P, Equiv.symm_apply_apply, dropLastTrack] using hu
  obtain ⟨Q, hpos, hsum, hgain⟩ := conditionalPrediction
    (Fintype.card (Fin j → Fin k)) k hk P (fun i a => hq _) hs hd
  refine ⟨fun u a => Q (e u) a, fun u a => hpos (e u) a,
    fun u => hsum (e u), ?_⟩
  have E := e.sum_comp (fun i => ∑ a : Fin k,
    P i a * Real.log ((k : ℝ) * (Q i a : ℝ)))
  have E' : (∑ u : Fin j → Fin k, ∑ a : Fin k,
      q (Fin.snoc u a) * Real.log ((k : ℝ) * (Q (e u) a : ℝ))) =
      ∑ i, ∑ a : Fin k, P i a * Real.log ((k : ℝ) * (Q i a : ℝ)) := by
    simpa only [P, Equiv.symm_apply_apply] using E
  rw [E']
  exact hgain

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.frequency_init_track
#print axioms Agafonov.Algthermo.dropLastTrack_frequency_limit
#print axioms Agafonov.Algthermo.orderedTrack_frequency_limit
#print axioms Agafonov.Algthermo.orderedTrack_rational_predictor
