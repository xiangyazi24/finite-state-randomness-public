module
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
@[expose] public section

/-!
# Uniform negative drift under planting

This gives the perturbation of the rates in the proof of Theorem C.

A small planting probability decreases each active channel to first
order. A channel whose baseline drift is already negative keeps a
negative drift throughout a common neighborhood of zero.
-/

namespace Agafonov.Algthermo.Energy

open Filter Topology
open scoped Classical

/-- Finitely many nonpositive drifts, with strict planting decrease
where the drift vanishes, have a common linear margin after planting. -/
theorem eventual_plantingDrift_negative {I : Type*} [Fintype I] [Nonempty I]
    (a z : I → ℝ) (ha : ∀ i, a i ≤ 0)
    (hz : ∀ i, a i = 0 → z i < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ η in 𝓝 (0 : ℝ), 0 ≤ η → ∀ i,
        (1 - η) * a i + η * z i ≤ -δ * η := by
  let e (i : I) := if a i = 0 then -z i else 1
  have he (i : I) : 0 < e i := by
    unfold e
    split_ifs with h
    · exact neg_pos.mpr (hz i h)
    · exact zero_lt_one
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset I) e Finset.univ_nonempty
  let δ := e j
  have hδ : 0 < δ := he j
  have hδe (i : I) : δ ≤ e i := hj i (Finset.mem_univ i)
  refine ⟨δ, hδ, ?_⟩
  have heach (i : I) : ∀ᶠ η in 𝓝 (0 : ℝ), 0 ≤ η →
      (1 - η) * a i + η * z i ≤ -δ * η := by
    by_cases haz : a i = 0
    · apply Eventually.of_forall
      intro η hη
      have hcoef : δ ≤ -z i := by simpa only [e, ite_eq_left haz] using hδe i
      have hmul := mul_le_mul_of_nonneg_right (le_neg_of_le_neg hcoef) hη
      rw [haz, mul_zero, zero_add, mul_comm η]
      exact hmul
    · have hai : a i < 0 := lt_of_le_of_ne (ha i) haz
      let f (η : ℝ) := (1 - η) * a i + η * z i + δ * η
      have hcont : Continuous f := by fun_prop
      have hf : Tendsto f (𝓝 0) (𝓝 (a i)) := by
        simpa only [f, sub_zero, one_mul, zero_mul, add_zero, mul_zero] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto
      filter_upwards [hf.eventually (eventually_lt_nhds hai)] with η hη
      intro _
      dsimp only [f] at hη
      linarith only [hη]
  filter_upwards [Filter.eventually_all.mpr heach] with η hη
  exact fun hn i => hη i hn

end Agafonov.Algthermo.Energy
