module
public import Agafonov.Algthermo.Order.StretchEmpiricalLaws
public import Agafonov.Algthermo.Order.StretchConditionalLaws
public import Agafonov.Algthermo.Order.StretchPhases
@[expose] public section

/-!
# Phase marginals of stretched samples

Item 7, Theorem 4 uses cutoff-dependent phases while the source
observation is fixed. Their limiting joint law factors at the source
marginal, and activity of a single dilation has mass one over its stretch.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A stretch phase is a subset of the divisor family. -/
def StretchPhase (D : Finset ℕ) := (D.powerset : Type)

/-- The active subset at a given sample position is a stretch phase. -/
def stretchPhaseAt (D : Finset ℕ) (N t : ℕ) : StretchPhase D :=
  ⟨fullActiveStretches D N t, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

/-- The family of stretch phases is finite. -/
instance stretchPhase_fintype (D : Finset ℕ) : Fintype (StretchPhase D) := by
  unfold StretchPhase
  infer_instance

/-- Sum over a finite sample law with a score that indicates an event. -/
theorem stretch_empiricalLaw_event {D : Type*} [Fintype D]
    {y : ℕ → ℕ → D} {n : ℕ → ℕ} {p : D → ℝ}
    (hp : ∀ z, Tendsto (fun k => stretchEmpiricalLaw y (n k) z) atTop (𝓝 (p z)))
    (E : D → Prop) :
    Tendsto (fun k => frequency (fun t => E (y (n k) t)) (n k)) atTop
      (𝓝 (∑ z, if E z then p z else 0)) := by
  have H := stretch_empiricalLaw_score hp (fun z => if E z then (1 : ℝ) else 0)
  have H' (z : D) : p z * (if E z then (1 : ℝ) else 0) = if E z then p z else 0 := by
    by_cases h : E z <;> simp [h]
  simp_rw [H'] at H
  apply H.congr
  intro k
  exact (event_frequency_eq_sum _ _).symm

private theorem stretchPhaseAt_eq_iff {D : Finset ℕ} (N t : ℕ) (a : StretchPhase D) :
    fullActiveStretches D N t = a.val ↔ stretchPhaseAt D N t = a := by
  let a' : (D.powerset : Type) := a
  let b' : (D.powerset : Type) := stretchPhaseAt D N t
  change b'.val = a'.val ↔ b' = a'
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

private theorem stretch_phase_event_sum {P U : Type*} [Fintype P] [Fintype U]
    (p : P × U → ℝ) (E : P → Prop) :
    (∑ z : P × U, if E z.1 then p z else 0) =
      ∑ a : P, if E a then stretchPhaseMass p a else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ z : U, if E a then p (a, z) else 0) = _
  by_cases ha : E a <;> simp [ha, stretchPhaseMass]

/-- The limiting mass of a phase and a source word is the product
of their two limiting masses. -/
theorem stretch_phase_source_factor {D : Finset ℕ} (hOne : 1 ∈ D) (hd : ∀ a ∈ D, 0 < a)
    {X Y : Type*} [Fintype X] [Fintype Y]
    (x : ℕ → X) (r : ℕ → ℕ → Y) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {p : StretchPhase D × (X × Y) → ℝ}
    (hp : ∀ z, Tendsto
      (fun k => stretchEmpiricalLaw (fun N t => (stretchPhaseAt D N t, (x t, r N t))) (n k) z)
      atTop (𝓝 (p z)))
    (w : X → ℝ) (hw : ∀ u, Tendsto (frequency fun t => x t = u) atTop (𝓝 (w u)))
    (a : StretchPhase D) (u : X) :
    (∑ v, p (a,(u,v))) = stretchPhaseMass p a * w u := by
  obtain ⟨q, _, hq⟩ := fullActiveStretches_event_limit hOne
    (Finset.mem_powerset.mp a.property) hd
  have H₁ := stretch_empiricalLaw_event hp (fun z => z.1 = a ∧ z.2.1 = u)
  have H₂ := (hq (fun t => x t = u) (w u) (hw u)).comp hn
  have HU := tendsto_nhds_unique H₁ (H₂.congr (fun k => by
    change frequency (fun t => fullActiveStretches D (n k) t = a.val ∧ x t = u) (n k) =
      frequency (fun t => stretchPhaseAt D (n k) t = a ∧ x t = u) (n k)
    apply congrArg (fun E : ℕ → Prop => frequency E (n k))
    funext t
    exact propext (and_congr (stretchPhaseAt_eq_iff (n k) t a) Iff.rfl)))
  have H₃ := stretch_empiricalLaw_event hp (fun z => z.1 = a)
  have hall : Tendsto (frequency (fun _ : ℕ => True)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [frequency, hne]
  have H₄ := (hq (fun _ => True) 1 hall).comp hn
  have HP := tendsto_nhds_unique H₃ (H₄.congr (fun k => by
    change frequency (fun t => fullActiveStretches D (n k) t = a.val ∧ True) (n k) =
      frequency (fun t => stretchPhaseAt D (n k) t = a) (n k)
    apply congrArg (fun E : ℕ → Prop => frequency E (n k))
    funext t
    have he := stretchPhaseAt_eq_iff (n k) t a
    exact propext ⟨fun h => he.mp h.1, fun h => ⟨he.mpr h, trivial⟩⟩))
  have hsource_sum :
      (∑ z : StretchPhase D × (X × Y),
        @ite ℝ (z.1 = a ∧ z.2.1 = u) (Classical.propDecidable _) (p z) 0) =
        ∑ v : Y, p (a, (u, v)) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a' : StretchPhase D, if a' = a then ∑ v : Y, p (a, (u, v)) else 0 := by
        apply Finset.sum_congr rfl
        intro a' _
        change (∑ z : X × Y,
          @ite ℝ (a' = a ∧ z.1 = u) (Classical.propDecidable _) (p (a', z)) 0) = _
        by_cases ha : a' = a
        · subst a'
          rw [ite_eq_left rfl, Fintype.sum_prod_type]
          calc
            _ = ∑ u' : X, if u' = u then ∑ v : Y, p (a, (u, v)) else 0 := by
              apply Finset.sum_congr rfl
              intro u' _
              change (∑ v : Y, @ite ℝ (a = a ∧ u' = u) (Classical.propDecidable _)
                (p (a, (u', v))) 0) = _
              by_cases hu : u' = u
              · subst u'
                simp
              · simp [hu]
            _ = _ := by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u)]
        · simp [ha]
      _ = _ := by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
  rw [hsource_sum] at HU
  rw [stretch_phase_event_sum p (fun j => j = a), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ a), mul_one] at HP
  exact HU.trans (congrArg (· * w u) HP.symm)

/-- One positive stretch of size a is active on a fraction 1/a of
the joint sample law. -/
theorem stretch_phase_active_mass {D : Finset ℕ} {X : Type*} [Fintype X]
    (r : ℕ → ℕ → X) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {p : StretchPhase D × X → ℝ}
    (hp : ∀ z, Tendsto (fun k => stretchEmpiricalLaw
      (fun N t => (stretchPhaseAt D N t, r N t)) (n k) z) atTop (𝓝 (p z)))
    {a : ℕ} (ha : a ∈ D) (hap : 0 < a) :
    (∑ j, if a ∈ j.val then stretchPhaseMass p j else 0) = 1/(a : ℝ) := by
  have H := stretch_empiricalLaw_event hp (fun z => a ∈ z.1.val)
  have hcount (N : ℕ) :
      frequency (fun t => a ∈ (stretchPhaseAt D N t).val) N = (↑(N/a) : ℝ)/N := by
    change frequency (fun t => a ∈ fullActiveStretches D N t) N = _
    unfold frequency
    calc
      _ = ((Finset.range (N / a)).card : ℝ) / (N : ℝ) := by
        apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ))
        ext t
        simp only [fullActiveStretches, Finset.mem_filter, Finset.mem_range, ha, true_and]
        have H' : a * (t + 1) ≤ N ↔ t < N / a := by
          rw [mul_comm, ← Nat.le_div_iff_mul_le hap]
          omega
        exact ⟨fun ht => H'.mp ht.2, fun ht => ⟨ht.trans_le (Nat.div_le_self _ _), H'.mpr ht⟩⟩
      _ = _ := by rw [Finset.card_range]
  have H' := (stretch_div_ratio_tendsto hap).comp hn
  have hh := tendsto_nhds_unique H (H'.congr (fun k => (hcount (n k)).symm))
  rw [stretch_phase_event_sum p (fun j => a ∈ j.val)] at hh
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : a ∈ j.val <;> simp [hj]

end

end Agafonov.Algthermo.Order
