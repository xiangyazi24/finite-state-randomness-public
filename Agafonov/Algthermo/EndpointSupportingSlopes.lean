import Agafonov.Algthermo.EquilibriumApproximation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

/-- A global supporting slope is bounded below by every left secant. -/
theorem supportingSlope_leftSecant (P : ℝ → ℝ) (β e c : ℝ)
    (hc : c < β) (he : ∀ t, P β + (t - β) * e ≤ P t) :
    slope P c β ≤ e := by
  rw [slope_def_field]
  apply (div_le_iff₀ (sub_pos.mpr hc)).2
  calc
    P β - P c ≤ P β - (P β + (c - β) * e) :=
      sub_le_sub_left (he c) _
    _ = e * (β - c) := by ring

/-- A global supporting slope is bounded above by every right secant. -/
theorem supportingSlope_rightSecant (P : ℝ → ℝ) (β e t : ℝ)
    (ht : β < t) (he : ∀ z, P β + (z - β) * e ≤ P z) :
    e ≤ slope P β t := by
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr ht)).2
  calc
    e * (t - β) = (t - β) * e := mul_comm _ _
    _ = (P β + (t - β) * e) - P β := by ring
    _ ≤ P t - P β := sub_le_sub_right (he t) _

/-- Every supporting slope at a point to the right of the endpoint
dominates the endpoint right derivative. -/
theorem supportingSlope_endpoint_le (P : ℝ → ℝ) (c r β e : ℝ)
    (hP : ConvexOn ℝ Set.univ P)
    (hd : HasDerivWithinAt P r (Set.Ici c) c) (hβ : c < β)
    (he : ∀ t, P β + (t - β) * e ≤ P t) :
    r ≤ e := by
  exact (hP.le_slope_of_hasDerivWithinAt_Ioi (Set.mem_univ c)
    (Set.mem_univ β) hβ hd.Ioi_of_Ici).trans
    (supportingSlope_leftSecant P β e c hβ he)

/-- The affine entropy spectrum to the right of a positive endpoint
is bounded above by the entropy from its right derivative. -/
theorem supportingEntropy_endpoint_le (P : ℝ → ℝ) (c r β e : ℝ)
    (hP : ConvexOn ℝ Set.univ P)
    (hd : HasDerivWithinAt P r (Set.Ici c) c)
    (hc : 0 < c) (hβ : c < β)
    (he : ∀ t, P β + (t - β) * e ≤ P t) :
    P β - β * e ≤ P c - c * r := by
  have hr := supportingSlope_endpoint_le P c r β e hP hd hβ he
  calc
    P β - β * e = (P β + (c - β) * e) - c * e := by ring
    _ ≤ P c - c * e := sub_le_sub_right (he c) _
    _ ≤ P c - c * r := sub_le_sub_left (mul_le_mul_of_nonneg_left hr hc.le) _

private theorem endpoint_secants_tendsto (P : ℝ → ℝ) (c r : ℝ)
    (hd : HasDerivWithinAt P r (Set.Ici c) c) :
    Tendsto (slope P c) (nhdsWithin c (Set.Ioi c)) (𝓝 r) :=
  (hasDerivWithinAt_iff_tendsto_slope' (show c ∉ Set.Ioi c by simp)).1
    hd.Ioi_of_Ici

private theorem continuous_of_convex_univ (P : ℝ → ℝ)
    (hP : ConvexOn ℝ Set.univ P) : Continuous P :=
  continuousOn_univ.mp (hP.continuousOn isOpen_univ)

/-- The upper bound on supporting slopes is uniform over all possible
choices of supporting slope at the varying temperature. -/
theorem supportingSlope_endpoint_eventually_lt (P : ℝ → ℝ) (c r R : ℝ)
    (hP : ConvexOn ℝ Set.univ P)
    (hd : HasDerivWithinAt P r (Set.Ici c) c) (hR : r < R) :
    ∀ᶠ β in nhdsWithin c (Set.Ioi c),
      ∀ e, (∀ t, P β + (t - β) * e ≤ P t) → e < R := by
  have hs := endpoint_secants_tendsto P c r hd
  have hm : ∀ᶠ t in nhdsWithin c (Set.Ioi c), t ∈ Set.Ioi c :=
    self_mem_nhdsWithin
  obtain ⟨t, ht, htR⟩ := (hm.and ((tendsto_order.1 hs).2 R hR)).exists
  have hct : c < t := ht
  have hcont := continuous_of_convex_univ P hP
  have hn : ContinuousAt (fun z : ℝ => P t - P z) c :=
    continuousAt_const.sub hcont.continuousAt
  have hd' : ContinuousAt (fun z : ℝ => t - z) c :=
    continuousAt_const.sub continuousAt_id
  have htne : t - c ≠ 0 := (sub_pos.mpr hct).ne'
  have hsecAt : ContinuousAt (fun z : ℝ => slope P z t) c := by
    simpa only [slope_def_field] using hn.div₀ hd' htne
  have hsec : Tendsto (fun z : ℝ => slope P z t) (nhdsWithin c (Set.Ioi c))
      (𝓝 (slope P c t)) :=
    hsecAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ β in nhdsWithin c (Set.Ioi c), β < t :=
    nhdsWithin_le_nhds (Iio_mem_nhds hct)
  filter_upwards [hlt, (tendsto_order.1 hsec).2 R htR] with β hβ hsβ
  intro e he
  exact (supportingSlope_rightSecant P β e t hβ he).trans_lt hsβ

/-- All supporting slopes chosen along a right approach to the endpoint
converge to its right derivative. -/
theorem supportingSlope_endpoint_tendsto {ι : Type} {F : Filter ι}
    (P : ℝ → ℝ) (c r : ℝ) (β e : ι → ℝ)
    (hP : ConvexOn ℝ Set.univ P)
    (hd : HasDerivWithinAt P r (Set.Ici c) c)
    (hβ : Tendsto β F (nhdsWithin c (Set.Ioi c)))
    (he : ∀ i t, P (β i) + (t - β i) * e i ≤ P t) :
    Tendsto e F (𝓝 r) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    have hm : ∀ᶠ z in nhdsWithin c (Set.Ioi c), z ∈ Set.Ioi c :=
      self_mem_nhdsWithin
    filter_upwards [hβ.eventually hm] with i hi
    exact hl.trans_le (supportingSlope_endpoint_le P c r (β i) (e i)
      hP hd hi (he i))
  · intro R hR
    filter_upwards [hβ.eventually (supportingSlope_endpoint_eventually_lt P c r R
      hP hd hR)] with i hi
    exact hi (e i) (he i)

/-- A uniform lower bound on normalized supporting entropies near the
endpoint follows by fixing one right secant. -/
theorem supportingEntropy_endpoint_eventually_gt (P : ℝ → ℝ) (c r L z : ℝ)
    (hP : ConvexOn ℝ Set.univ P)
    (hd : HasDerivWithinAt P r (Set.Ici c) c)
    (hc : 0 < c) (hL : 0 < L) (hz : z < (P c - c * r) / L) :
    ∀ᶠ β in nhdsWithin c (Set.Ioi c),
      ∀ e, (∀ t, P β + (t - β) * e ≤ P t) →
        z < (P β - β * e) / L := by
  have hlim : Tendsto (fun t => (P c - c * slope P c t) / L)
      (nhdsWithin c (Set.Ioi c)) (𝓝 ((P c - c * r) / L)) :=
    (tendsto_const_nhds.sub ((endpoint_secants_tendsto P c r hd).const_mul c)).div_const L
  have hm : ∀ᶠ t in nhdsWithin c (Set.Ioi c), t ∈ Set.Ioi c :=
    self_mem_nhdsWithin
  obtain ⟨t, ht, htz⟩ := (hm.and ((tendsto_order.1 hlim).1 z hz)).exists
  have hct : c < t := ht
  have hcont := continuous_of_convex_univ P hP
  have hn : ContinuousAt (fun v : ℝ => P t - P v) c :=
    continuousAt_const.sub hcont.continuousAt
  have hden : ContinuousAt (fun v : ℝ => t - v) c :=
    continuousAt_const.sub continuousAt_id
  have hsec : ContinuousAt (fun v => slope P v t) c := by
    simpa only [slope_def_field] using hn.div₀ hden (sub_pos.mpr hct).ne'
  have hfun : ContinuousAt (fun v => (P v - v * slope P v t) / L) c :=
    (hcont.continuousAt.sub (continuousAt_id.mul hsec)).div_const L
  have hlt : ∀ᶠ β in nhdsWithin c (Set.Ioi c), β < t :=
    nhdsWithin_le_nhds (Iio_mem_nhds hct)
  have hfunlim : Tendsto (fun v => (P v - v * slope P v t) / L)
      (nhdsWithin c (Set.Ioi c)) (𝓝 ((P c - c * slope P c t) / L)) :=
    hfun.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hm, hlt, (tendsto_order.1 hfunlim).1 z htz] with β hβ hb htβ
  intro e he
  have hβpos : 0 < β := hc.trans hβ
  have hupper := supportingSlope_rightSecant P β e t hb he
  exact htβ.trans_le (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hupper hβpos.le) _) hL.le)

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.supportingSlope_leftSecant
#print axioms Agafonov.Algthermo.supportingSlope_rightSecant
#print axioms Agafonov.Algthermo.supportingSlope_endpoint_le
#print axioms Agafonov.Algthermo.supportingEntropy_endpoint_le
#print axioms Agafonov.Algthermo.supportingSlope_endpoint_eventually_lt
#print axioms Agafonov.Algthermo.supportingSlope_endpoint_tendsto
#print axioms Agafonov.Algthermo.supportingEntropy_endpoint_eventually_gt
