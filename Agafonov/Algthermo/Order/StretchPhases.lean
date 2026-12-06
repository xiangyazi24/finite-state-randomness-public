module
public import Agafonov.Algthermo.Order.StretchIntervalAverages
@[expose] public section

/-!
# The active phases of finite multiplicative stretches

In item 7, Theorem 4 every nonempty active set determines a single
interval. Its upper endpoint is determined by the largest active
divisor and its lower endpoint by the smallest inactive divisor.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The stretches whose full blocks end at or before the current cutoff. -/
def fullActiveStretches (D : Finset ℕ) (N t : ℕ) : Finset ℕ :=
  D.filter (fun a => a*(t+1) ≤ N)

/-- When all stretches are active, the phase is an initial interval. -/
theorem fullActiveStretches_all_iff {D : Finset ℕ} (hD : D.Nonempty) (hd : ∀ a ∈ D, 0 < a)
    (N t : ℕ) : fullActiveStretches D N t = D ↔ t < N / D.max' hD := by
  let M := D.max' hD
  have hM := D.max'_mem hD
  have hMp := hd M hM
  change fullActiveStretches D N t = D ↔ t < N / M
  constructor
  · intro H
    have H' : M ∈ fullActiveStretches D N t := H.symm ▸ hM
    have h := (Finset.mem_filter.mp H').2
    have h' := (Nat.le_div_iff_mul_le hMp).mpr (by simpa only [mul_comm] using h : (t+1)*M ≤ N)
    exact Nat.lt_of_succ_le h'
  · intro H
    apply Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    intro a ha
    have h := (Nat.le_div_iff_mul_le hMp).mp (Nat.succ_le_of_lt H)
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    exact (Nat.mul_le_mul_right (t+1) (D.le_max' _ ha)).trans (by simpa only [mul_comm] using h)

/-- A phase with both active and inactive stretches is an interval
between their extreme stretch cutoffs. -/
theorem fullActiveStretches_phase_iff {D V : Finset ℕ} (hVD : V ⊆ D)
    (hV : V.Nonempty) (hrest : (D\V).Nonempty) (hd : ∀ a ∈ D, 0 < a) (N t : ℕ) :
    fullActiveStretches D N t = V ↔ N / (D\V).min' hrest ≤ t ∧ t < N / V.max' hV := by
  let a := V.max' hV
  let b := (D\V).min' hrest
  have ha := V.max'_mem hV
  obtain ⟨hbD, hbV⟩ := Finset.mem_sdiff.mp ((D\V).min'_mem hrest)
  have hap := hd a (hVD ha)
  have hbp := hd b hbD
  change fullActiveStretches D N t = V ↔ N / b ≤ t ∧ t < N / a
  constructor
  · intro H
    have ha' : a ∈ fullActiveStretches D N t := H.symm ▸ ha
    have hb' : b ∉ fullActiveStretches D N t := by rw [H]; exact hbV
    have hlt : t < N/a := by
      apply Nat.lt_of_succ_le
      apply (Nat.le_div_iff_mul_le hap).mpr
      simpa only [mul_comm] using (Finset.mem_filter.mp ha').2
    have hle : N/b ≤ t := by
      by_contra! H'
      apply hb'
      refine Finset.mem_filter.mpr ⟨hbD, ?_⟩
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le hbp).mp (Nat.succ_le_of_lt H')
    exact ⟨hle, hlt⟩
  · rintro ⟨hlo, hhi⟩
    apply Finset.Subset.antisymm
    · intro c hc
      obtain ⟨hcD, hcActive⟩ := Finset.mem_filter.mp hc
      by_contra H
      have hcb : b ≤ c := Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hcD, H⟩)
      have hbActive : b*(t+1) ≤ N := (Nat.mul_le_mul_right _ hcb).trans hcActive
      have H' := (Nat.le_div_iff_mul_le hbp).mpr (by simpa only [mul_comm] using hbActive : (t+1)*b ≤ N)
      exact (not_lt_of_ge hlo) (Nat.lt_of_succ_le H')
    · intro c hc
      have hca : c ≤ a := V.le_max' _ hc
      have H := (Nat.le_div_iff_mul_le hap).mp (Nat.succ_le_of_lt hhi)
      exact Finset.mem_filter.mpr ⟨hVD hc,
        (Nat.mul_le_mul_right _ hca).trans (by simpa only [mul_comm] using H)⟩

/-- Each possible active phase has a constant limiting weight. A tape
with a limiting frequency has that frequency times the phase weight
when observed within the phase. -/
theorem fullActiveStretches_event_limit {D V : Finset ℕ} (hOne : 1 ∈ D)
    (hVD : V ⊆ D) (hd : ∀ a ∈ D, 0 < a) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ (P : ℕ → Prop) (p : ℝ), Tendsto (frequency P) atTop (𝓝 p) →
      Tendsto (fun N : ℕ => frequency (fun t => fullActiveStretches D N t = V ∧ P t) N)
        atTop (𝓝 (w*p)) := by
  classical
  have hD : D.Nonempty := ⟨1, hOne⟩
  have phase_frequency (P : ℕ → Prop) (N : ℕ) :
      frequency (fun t => fullActiveStretches D N t = V ∧ P t) N =
        (((Finset.range N).filter (fun t => fullActiveStretches D N t = V ∧ P t)).card : ℝ) / N := by
    unfold frequency
    apply congrArg (fun C : Finset ℕ => (C.card : ℝ) / (N : ℝ))
    ext t
    simp only [Finset.mem_filter]
  by_cases hV : V.Nonempty
  · by_cases hEq : V = D
    · subst V
      let a := D.max' hD
      have ha := hd a (D.max'_mem hD)
      have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      refine ⟨1/(a : ℝ), div_nonneg zero_le_one haR, fun P p hp => ?_⟩
      have H (N : ℕ) : (Finset.range N).filter (fun t => fullActiveStretches D N t = D ∧ P t) =
          (Finset.range (N/a)).filter P := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, fullActiveStretches_all_iff hD hd]
        exact ⟨fun H => H.2, fun H => ⟨H.1.trans_le (Nat.div_le_self _ _), H⟩⟩
      have Hlim := stretch_count_tendsto ha hp
      rw [show p / (a : ℝ) = (1 / (a : ℝ)) * p by ring] at Hlim
      apply Hlim.congr
      intro N
      rw [phase_frequency P N, H N]
    · have hrest : (D\V).Nonempty := by
        by_contra h
        apply hEq
        apply Finset.Subset.antisymm hVD
        intro a ha
        by_contra hva
        exact h ⟨a, Finset.mem_sdiff.mpr ⟨ha, hva⟩⟩
      let a := V.max' hV
      let b := (D\V).min' hrest
      have ha := hd a (hVD (V.max'_mem hV))
      have hb := hd b (Finset.mem_sdiff.mp ((D\V).min'_mem hrest)).1
      have H (P : ℕ → Prop) (N : ℕ) :
          (Finset.range N).filter (fun t => fullActiveStretches D N t = V ∧ P t) =
            (Finset.Ico (N/b) (N/a)).filter P := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          fullActiveStretches_phase_iff hVD hV hrest hd]
        exact ⟨fun H => H.2, fun H => ⟨H.1.2.trans_le (Nat.div_le_self _ _), H⟩⟩
      by_cases hab : a ≤ b
      · have haR : (0 : ℝ) < a := by exact_mod_cast ha
        have hbR : (0 : ℝ) < b := by exact_mod_cast hb
        refine ⟨1/(a : ℝ)-1/(b : ℝ), sub_nonneg.mpr (by gcongr), fun P p hp => ?_⟩
        have Hlim := stretch_interval_count_tendsto ha hab hp
        have hh : p/(a : ℝ)-p/(b : ℝ) = (1/(a : ℝ)-1/(b : ℝ))*p := by ring
        rw [hh] at Hlim
        apply Hlim.congr
        intro N
        rw [phase_frequency P N, H P N]
      · refine ⟨0, le_refl _, fun P p hp => ?_⟩
        have HH (N : ℕ) : Finset.Ico (N/b) (N/a) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro t ht
          have hc : N/a ≤ N/b := Nat.div_le_div_left (le_of_not_ge hab) hb
          have h := Finset.mem_Ico.mp ht
          omega
        simp only [zero_mul]
        apply tendsto_const_nhds.congr
        intro N
        simp [phase_frequency P N, H P N, HH N]
  · have hV' : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    refine ⟨0, le_refl _, fun P p hp => ?_⟩
    simp only [zero_mul]
    apply tendsto_const_nhds.congr
    intro N
    have H : (Finset.range N).filter (fun t => fullActiveStretches D N t = V ∧ P t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htN, hA, _⟩ := Finset.mem_filter.mp ht
      have hh : 1 ∈ fullActiveStretches D N t := by
        exact Finset.mem_filter.mpr ⟨hOne, by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp htN)⟩
      rw [hA, hV'] at hh
      simp at hh
    simp [phase_frequency P N, H]

end

end Agafonov.Algthermo.Order
