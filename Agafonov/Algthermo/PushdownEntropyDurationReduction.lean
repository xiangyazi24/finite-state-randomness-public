module
public import Agafonov.Algthermo.PushdownEmpiricalSurprisal
public import Agafonov.Algthermo.PushdownEntropyOverhead
public import Agafonov.Algthermo.PushdownSilentClock
@[expose] public section

/-! The finite-word estimate follows from an explicitly priced segment
description and a bound on the total length of its replay intervals. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators

/-- Required supply of segment descriptions, stated only through their
aggregate entropy price, their number, and their total duration. -/
def SliceDescriptorBudget : Prop :=
  ∀ G : PushdownGambler, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ (k N : ℕ) (w : Word), 2 ≤ k → 1 ≤ N → w.length = N*k →
      0 < G.wordMass w →
      ∃ ds : List ℕ, ds.length ≤ 2*N ∧
        (∑ i : Fin ds.length, ds.get i) ≤ snapshotClock G w w.length + 2*N ∧
        segmentEntropy G w k N ≤ logBits (1/G.wordMass w) / (N : ℝ) +
          (a + b * logBits ((k : ℝ)+1)) +
          (2 / (N : ℝ)) * (∑ i : Fin ds.length, logBits ((ds.get i : ℝ)+1))

/-- Linear physical time and the duration prior absorb all replay lengths
into the logarithmic term in the frozen finite-word assertion. -/
theorem finiteWordEntropy_of_sliceDescriptorBudget
    (h : SliceDescriptorBudget) : finiteWordEntropyStatement := by
  intro G
  obtain ⟨c, hclock⟩ := linearTime G
  obtain ⟨a, b, ha, hb, hbudget⟩ := h G
  let z : ℝ := max 0 (logBits (G.states : ℝ))
  have hz : 0 ≤ z := le_max_left _ _
  obtain ⟨hc, habs⟩ := logarithmic_overhead_absorb
    (z+a) b 4 (c : ℝ) (add_nonneg hz ha) hb (by norm_num) (by positivity)
  refine ⟨z+a+2*b+4*(1+logBits (3+(c : ℝ))), hc, ?_⟩
  intro k N w hk hN hw hm
  obtain ⟨ds, hdsc, hds, hs⟩ := hbudget k N w hk hN hw hm
  have hfull := hclock w (defined_of_wordMass_pos G w hm)
  have hfull' : snapshotClock G w w.length ≤ c*(N*k+1) := by simpa only [hw] using hfull
  have htotal : (∑ i : Fin ds.length, ds.get i) ≤ c*(N*k+1)+2*N :=
    hds.trans (Nat.add_le_add_right hfull' _)
  have hdsc' : (Finset.univ : Finset (Fin ds.length)).card ≤ 2*N := by simpa using hdsc
  have hlog := interval_log_sum_bound (Finset.univ : Finset (Fin ds.length))
    ds.get c k N hN (by omega) hdsc' htotal
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have htar := pushdown_empiricalEntropy_le_segmentEntropy G k N w hN hw hm
  have hz' : logBits (G.states : ℝ) ≤ z := le_max_right _ _
  have hg := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (2 / (N : ℝ)) by positivity)
  have hc' := habs k hk
  have hcancel :
      (2 / (N : ℝ)) * (2 * (N : ℝ) * logBits (3+(c : ℝ)*(k : ℝ))) =
        4 * logBits (3+(c : ℝ)*(k : ℝ)) := by
    field_simp
    ring
  rw [hcancel] at hg
  let A := logBits (1/G.wordMass w)
  let Lk := logBits ((k : ℝ)+1)
  let Lc := logBits (3+(c : ℝ)*(k : ℝ))
  calc
    alignedEntropy w k N ≤
        A / (N : ℝ) + logBits (G.states : ℝ) + segmentEntropy G w k N := htar
    _ ≤ A / (N : ℝ) + z + (A / (N : ℝ) + (a+b*Lk) + 4*Lc) :=
      add_le_add (add_le_add le_rfl hz') (hs.trans (add_le_add le_rfl hg))
    _ = (2 / (N : ℝ))*A + (z+a+b*Lk+4*Lc) := by ring
    _ ≤ _ := add_le_add le_rfl hc'

end Agafonov.Algthermo.Storage
